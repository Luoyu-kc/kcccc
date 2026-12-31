#ifndef GOMOKU_AI_H
#define GOMOKU_AI_H

#include "rules.h"

/* 实际经过的秒数。deadline 与此计时器使用同一时间基准。 */
double game_seconds(void);
/* 返回 1 时 row、col 为可下的空点。搜索结束后恢复棋盘。 */
int ai_choose(Board *board, int player, int *row, int *col, double deadline);

#endif
