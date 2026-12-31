#ifndef BOARD_H
#define BOARD_H

#define BOARD_SIZE 15
#define EMPTY 0
#define BLACK 1
#define WHITE 2
#define WALL 3

/* 数组第 0 行对应坐标 1，第 0 列对应 A。 */
typedef struct {
    int cells[BOARD_SIZE][BOARD_SIZE];
    int move_count;
    int last_row;
    int last_col;
} Board;

void board_init(Board *board);
int board_inside(int row, int col);
int board_get(const Board *board, int row, int col);
int board_place(Board *board, int row, int col, int player);
void board_print(const Board *board);

#endif
