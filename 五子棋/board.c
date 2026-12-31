/* 棋盘程序：只负责棋盘数据、落子和显示，不判断胜负。大部分由本人编写，gpt6.1sol进行优化 */
#include <stdio.h>
#include "board.h"

/* 清空棋盘，开始一局新游戏。 */
void board_init(Board *board)
{
    int row, col;

    for (row = 0; row < BOARD_SIZE; row++) {
        for (col = 0; col < BOARD_SIZE; col++) {
            board->cells[row][col] = EMPTY;
        }
    }
    board->move_count = 0;
    board->last_row = -1;
    board->last_col = -1;
}
/* 棋盘外当作墙，避免裁判访问越界。gpt优化 */
int board_get(const Board *board, int row, int col)
{
    if (!board_inside(row, col)) {
        return WALL;
    }
    return board->cells[row][col];
}


/* 将下标分成首端、中间、末端，分别用 0、1、2 表示。 gpt优化*/
static int board_border_part(int index)
{
    if (index == 0) {
        return 0;
    }
    if (index == BOARD_SIZE - 1) {
        return 2;
    }
    return 1;
}

/* 下标是否在棋盘内。 gpt优化*/
int board_inside(int row, int col)
{
    return row >= 0 && row < BOARD_SIZE && col >= 0 && col < BOARD_SIZE;
}


/* 只在棋盘内的空点落子；成功返回 1，失败返回 0。gpt优化 */
int board_place(Board *board, int row, int col, int player)
{
    if (board_get(board, row, col) != EMPTY) {
        return 0;
    }
    if (player != BLACK && player != WHITE) {
        return 0;
    }
    board->cells[row][col] = player;
    board->move_count++;
    board->last_row = row;
    board->last_col = col;
    return 1;
}

/* 给一个交叉点选择显示符号，最后落子使用三角形。 */
static const char *board_symbol(const Board *board, int row, int col)
{
    const char *grid[3][3] = {
        {"└", "┴", "┘"},
        {"├", "┼", "┤"},
        {"┌", "┬", "┐"}
    };
    int is_last = row == board->last_row && col == board->last_col;

    if (board->cells[row][col] == BLACK) {
        if (is_last) {
            return "▲";
        }
        return "●";
    }
    if (board->cells[row][col] == WHITE) {
        if (is_last) {
            return "△";
        }
        return "○";
    }
    return grid[board_border_part(row)][board_border_part(col)];
}

/* 从第 15 行向下显示，列号 A～O 放在棋盘下方。 */
void board_print(const Board *board)
{
    int row, col;

    putchar('\n');
    for (row = BOARD_SIZE - 1; row >= 0; row--) {
        printf("%2d ", row + 1);
        for (col = 0; col < BOARD_SIZE; col++) {
            printf("%s ", board_symbol(board, row, col));
        }
        putchar('\n');
    }
    printf("   ");
    for (col = 0; col < BOARD_SIZE; col++) {
        printf("%c ", 'A' + col);
    }
    puts("\n● 黑棋  ○ 白棋  ▲ 黑棋最后一手  △ 白棋最后一手");
}
