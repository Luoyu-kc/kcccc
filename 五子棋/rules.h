#ifndef RULES_H
#define RULES_H

#include "board.h"

/* 裁判结果：前三项是继续、黑胜、白胜，中间三项是黑棋禁手。 */
typedef enum {
    RULE_CONTINUE,
    RULE_BLACK_WIN,
    RULE_WHITE_WIN,
    RULE_OVERLINE,
    RULE_DOUBLE_FOUR,
    RULE_DOUBLE_THREE,
    RULE_DRAW
} RuleResult;

/* 先落子，再调用；row、col 是刚落下的棋子位置。 */
RuleResult rule_judge(Board *board, int row, int col);

#endif
