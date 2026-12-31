/*写了获胜判断和三三禁手，其他大部分禁手参考了gpt6.1sol，以及进行了gpt代码优化*/
#include "rules.h"

static const int rule_directions[4][2] = {
    {0, 1}, {1, 0}, {1, 1}, {1, -1}
};

typedef struct {
    int stones[5];
    int stone_count;
    int empty_row;
    int empty_col;
} RuleShape;

static RuleResult rule_check_black(Board *board, int row, int col);

/* 从落子沿一个方向数同色棋子。 */
static int rule_count_side(const Board *board, int row, int col,int dr, int dc, int player)
{
    int count = 0;

    row += dr;
    col += dc;
    while (board_get(board, row, col) == player) {
        ++count;
        row += dr;
        col += dc;
    }
    return count;
}

/* 一条线的连子数 = 本手的一个子 + 两个方向的同色棋子。 */
static int rule_line_length(const Board *board, int row, int col,
                            int dr, int dc, int player)
{
    int before = rule_count_side(board, row, col, -dr, -dc, player);
    int after = rule_count_side(board, row, col, dr, dc, player);

    return before + 1 + after;
}

/* 读取连续的四格或五格：必须只有一个空格，其他都是黑子。*/
static int rule_read_window(const Board *board, int row, int col,int dr, int dc, int length, RuleShape *shape)
{
    int i, value;
    int empty_count = 0;

    shape->stone_count = 0;
    for (i = 0; i < length; ++i) {
        value = board_get(board, row, col);
        if (value == BLACK) {
            shape->stones[shape->stone_count] = row * BOARD_SIZE + col;
            ++shape->stone_count;
        } else if (value == EMPTY) {
            shape->empty_row = row;
            shape->empty_col = col;
            ++empty_count;
        } else {
            return 0;
        }
        row += dr;
        col += dc;
    }
    return empty_count == 1;
}

static int rule_same_shape(const RuleShape *left, const RuleShape *right)
{
    int i;

    if (left->stone_count != right->stone_count) {
        return 0;
    }
    for (i = 0; i < left->stone_count; ++i) {
        if (left->stones[i] != right->stones[i]) {
            return 0;
        }
    }
    return 1;
}

static int rule_shape_exists(const RuleShape shapes[], int count,const RuleShape *shape)
{
    int i;

    for (i = 0; i < count; ++i) {
        if (rule_same_shape(&shapes[i], shape)) {
            return 1;
        }
    }
    return 0;
}

static int rule_has_outer_black(const Board *board, int row, int col,int dr, int dc)
{
    if (board_get(board, row - dr, col - dc) == BLACK) {
        return 1;
    }
    return board_get(board, row + 5 * dr, col + 5 * dc) == BLACK;
}

static int rule_count_fours(const Board *board, int row, int col, int dr, int dc)
{
    RuleShape shapes[5];
    RuleShape shape = {0};
    int offset, start_row, start_col;
    int count = 0;

    for (offset = -4; offset <= 0; ++offset) {
        start_row = row + offset * dr;
        start_col = col + offset * dc;
        if (!rule_read_window(board, start_row, start_col, dr, dc, 5, &shape)) {
            continue;
        }
        if (rule_has_outer_black(board, start_row, start_col, dr, dc)) {
            continue;
        }
        if (rule_shape_exists(shapes, count, &shape)) {
            continue;
        }
        shapes[count] = shape;
        ++count;
    }
    return count;
}

static int rule_has_open_ends(const Board *board, int row, int col,
                              int dr, int dc)
{
    if (board_get(board, row - dr, col - dc) != EMPTY) {
        return 0;
    }
    if (board_get(board, row + 4 * dr, col + 4 * dc) != EMPTY) {
        return 0;
    }
    if (board_get(board, row - 2 * dr, col - 2 * dc) == BLACK) {
        return 0;
    }
    return board_get(board, row + 5 * dr, col + 5 * dc) != BLACK;
}

static int rule_extension_is_legal(Board *board, const RuleShape *shape)
{
    RuleResult result;
    int row = shape->empty_row;
    int col = shape->empty_col;

    board->cells[row][col] = BLACK;
    result = rule_check_black(board, row, col);
    board->cells[row][col] = EMPTY;

    return result == RULE_CONTINUE || result == RULE_BLACK_WIN;
}


static int rule_count_threes(Board *board, int row, int col, int dr, int dc)
{
    RuleShape shapes[4];
    RuleShape shape = {0};
    int offset, start_row, start_col;
    int count = 0;

    for (offset = -3; offset <= 0; ++offset) {
        start_row = row + offset * dr;
        start_col = col + offset * dc;
        if (!rule_has_open_ends(board, start_row, start_col, dr, dc)) {
            continue;
        }
        if (!rule_read_window(board, start_row, start_col, dr, dc, 4, &shape)) {
            continue;
        }
        if (rule_shape_exists(shapes, count, &shape)) {
            continue;
        }
        if (!rule_extension_is_legal(board, &shape)) {
            continue;
        }
        shapes[count] = shape;
        ++count;
    }
    return count;
}

static RuleResult rule_check_black_lines(const Board *board, int row, int col)
{
    int d, length;
    int has_overline = 0;

    for (d = 0; d < 4; ++d) {
        length = rule_line_length(board, row, col,
                                  rule_directions[d][0], rule_directions[d][1], BLACK);
        if (length == 5) {
            return RULE_BLACK_WIN;
        }
        if (length > 5) {
            has_overline = 1;
        }
    }
    if (has_overline) {
        return RULE_OVERLINE;
    }
    return RULE_CONTINUE;
}


static RuleResult rule_check_black(Board *board, int row, int col)
{
    RuleResult result = rule_check_black_lines(board, row, col);
    int d, dr, dc;
    int fours = 0;
    int threes = 0;

    if (result != RULE_CONTINUE) {
        return result;
    }
    for (d = 0; d < 4; ++d) {
        dr = rule_directions[d][0];
        dc = rule_directions[d][1];
        fours += rule_count_fours(board, row, col, dr, dc);
        if (fours >= 2) {
            return RULE_DOUBLE_FOUR;
        }
    }
    for (d = 0; d < 4; ++d) {
        dr = rule_directions[d][0];
        dc = rule_directions[d][1];
        threes += rule_count_threes(board, row, col, dr, dc);
        if (threes >= 2) {
            return RULE_DOUBLE_THREE;
        }
    }
    return RULE_CONTINUE;
}

static RuleResult rule_check_white(const Board *board, int row, int col)
{
    int d, length;

    for (d = 0; d < 4; ++d) {
        length = rule_line_length(board, row, col,
                                  rule_directions[d][0], rule_directions[d][1], WHITE);
        if (length >= 5) {
            return RULE_WHITE_WIN;
        }
    }
    return RULE_CONTINUE;
}

RuleResult rule_judge(Board *board, int row, int col)
{
    RuleResult result;
    int player = board_get(board, row, col);

    if (player == BLACK) {
        result = rule_check_black(board, row, col);
    } else if (player == WHITE) {
        result = rule_check_white(board, row, col);
    } else {
        return RULE_CONTINUE;
    }
    if (result != RULE_CONTINUE) {
        return result;
    }
    if (board->move_count == BOARD_SIZE * BOARD_SIZE) {
        return RULE_DRAW;
    }
    return RULE_CONTINUE;
}
