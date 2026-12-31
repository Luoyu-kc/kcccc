/* 五子棋 AI。先读 ai_choose 了解一手棋的流程，再看迭代加深和博弈树搜索。
 * 只在内部试走和撤回，实际落子与最终胜负由主程序和裁判负责。 */

#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "ai.h"
#include "rules.h"

#define AI_CELLS (BOARD_SIZE * BOARD_SIZE)
#define AI_MARK_WORDS ((AI_CELLS + 63) / 64)
#define AI_MATE 10000000
#define AI_INFINITY 20000000
#define AI_FIRST_DEPTH 2
#define AI_DEPTH_STEP 2
#define AI_MAX_DEPTH 18
#define AI_ROOT_WIDTH 20
#define AI_WIDE 16
#define AI_NARROW 8

typedef struct {
    int row, col;
    int priority;     /* 只决定尝试顺序 */
    int known_legal;  /* 线形已能排除黑棋禁手时使用 */
    int wins, blocks; /* 可以直接连五，或占住对手的直接胜点 */
    int setup_rank;   /* 优先验证具有铺垫价值的进攻点 */
} AiMove;

typedef struct {
    double deadline;
    int stopped;
    unsigned run;
    int started_depth;
    int completed_depth;
    unsigned char checked[AI_CELLS]; /* 0 未复核，1 未查出败着，2 已证败 */
    int root_score;                  /* 完整一层的最佳分数 */
    int adjustment[AI_CELLS];        /* 只在根节点使用，初始全为零 */
} AiSearch;

/* 当前搜索位置的缓存，通过试走和撤销在原地更新。 */
typedef struct {
    uint16_t code[4 * AI_CELLS];
    unsigned char wins[3][AI_CELLS];
    int distinct[3];
    /* 三子线段里两个空格互为后续成五点。相同空点组合可能出现多次。 */
    unsigned char pairs[3][AI_CELLS][AI_CELLS];
    unsigned char partners[3][AI_CELLS];
    unsigned char partner_xor[3][AI_CELLS];
    int forks[3];
    uint64_t win_points[3][AI_MARK_WORDS];
    uint64_t attack_points[3][AI_MARK_WORDS];
    unsigned patterns[AI_CELLS][4];
    unsigned char neighbours[AI_CELLS];
    uint64_t hash;
    uint16_t contact[3][AI_CELLS]; /* 每个空点同时连接的二、三 */
    int line_score;                /* 按棋子位置和两端空位查表，黑分减白分 */
    int score;                     /* 全局黑棋价值减白棋价值 */
} AiPosition;

static unsigned ai_run;

/* 01  选点入口
 * 先成五或堵五，再查逼禁、开局和连续进攻。没有确定的胜着时，筛出防点交给主搜索。 */

static void ai_prepare_windows(void);
static void ai_prepare_cache(void);
static void ai_prepare_axes(void);
static void ai_init_position(AiPosition *pos, const Board *board);
static int ai_candidates(const Board *board, const AiPosition *pos, int player, AiMove moves[],
                         int tried, AiSearch *search);
static int ai_compare(const void *a, const void *b);
static int ai_first_legal(Board *board, int player, const AiMove moves[], int count, int *row,
                          int *col);
static int ai_ban_attack(Board *board, const AiPosition *pos);
static int ai_escape_ban(Board *board, AiPosition *pos, AiMove moves[], int count);
static int ai_opening(Board *board, int player, int *row, int *col);
static int ai_find_attack(Board *board, AiPosition *pos, int player, AiMove all[], int n, double start,
                          double budget);
static void ai_rank_choices(Board *board, AiPosition *pos, int player, int stones, AiMove moves[],
                            int count);
static int ai_safe_moves(Board *board, AiPosition *pos, int player, const AiMove all[], int total,
                         AiMove root[], double end, double allowance);
static int ai_fallback(Board *board, int player, int *row, int *col);
static AiMove ai_iterate(Board *board, AiPosition *pos, int player, AiMove root[], int count,
                         AiSearch *search);

int ai_choose(Board *board, int player, int *row, int *col, double deadline)
{
    AiSearch search = {.deadline = deadline, .run = ++ai_run};
    AiPosition pos;
    AiMove all[AI_CELLS], root[AI_ROOT_WIDTH];
    if (board->move_count == 0) {
        *row = *col = BOARD_SIZE / 2;
        return 1;
    }

    ai_prepare_windows();
    ai_prepare_cache();
    ai_prepare_axes();
    double start = game_seconds(), budget = deadline - start;
    ai_init_position(&pos, board);
    int n = ai_candidates(board, &pos, player, all, -1, NULL);
    qsort(all, (size_t)n, sizeof *all, ai_compare);

    int urgent = 0;
    while (urgent < n && (all[urgent].wins || all[urgent].blocks)) ++urgent;
    if (ai_first_legal(board, player, all, urgent, row, col)) return 1;

    int ban = ai_ban_attack(board, &pos);
    if (ban >= 0 && player == WHITE) {
        *row = ban / BOARD_SIZE;
        *col = ban % BOARD_SIZE;
        return 1;
    }
    if (ban >= 0)
        n = ai_escape_ban(board, &pos, all, n);
    else if (ai_opening(board, player, row, col))
        return 1;

    int win = ai_find_attack(board, &pos, player, all, n, start, budget);
    if (win >= 0) {
        *row = win / BOARD_SIZE;
        *col = win % BOARD_SIZE;
        return 1;
    }

    ai_rank_choices(board, &pos, player, board->move_count, all, n < 32 ? n : 32);
    int count = ai_safe_moves(board, &pos, player, all, n, root, start + budget * 0.58, budget * 0.03);
    if (count == 0) {
        if (ai_first_legal(board, player, all, n, row, col)) return 1;
        return ai_fallback(board, player, row, col);
    }
    AiMove chosen = ai_iterate(board, &pos, player, root, count, &search);
    *row = chosen.row;
    *col = chosen.col;
    return 1;
}

/* 02  迭代加深
 * 按 2、4、6 层逐步搜到 18 层。每层完成后才更新首选，超时沿用上一层，跳过已经证败的点。 */

static int ai_expired(AiSearch *search);
static int ai_checked_layer(Board *board, AiPosition *pos, int player, AiMove root[], int count,
                            int depth, AiSearch *search, int *choice);
static void ai_defence_advice(Board *board, AiPosition *pos, int player, int stones,
                              const AiMove moves[], int count, AiSearch *search);
static int ai_search_layer(Board *board, AiPosition *pos, int player, const AiMove root[], int count,
                           int depth, AiSearch *search, int *choice);
static void ai_recheck_move(Board *board, AiPosition *pos, int player, AiMove move, AiSearch *search);
static void ai_put(Board *board, AiMove move, int player);
static void ai_flip_position(AiPosition *pos, AiMove move, int color, int add);
static int ai_negamax(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                      int beta, AiSearch *search);
static void ai_undo(Board *board, AiMove move);

static AiMove ai_iterate(Board *board, AiPosition *pos, int player, AiMove root[], int count,
                         AiSearch *search)
{
    AiMove chosen = root[0];
    int advised = 0;
    for (int depth = AI_FIRST_DEPTH; depth <= AI_MAX_DEPTH; depth += AI_DEPTH_STEP) {
        if (ai_expired(search)) break;
        search->started_depth = depth;
        int choice;
        if (!ai_checked_layer(board, pos, player, root, count, depth, search, &choice)) break;
        search->completed_depth = depth;
        chosen = root[choice];

        root[choice] = root[0];
        root[0] = chosen;

        if (!advised && depth >= 4 && depth < AI_MAX_DEPTH && search->root_score <= 0 &&
            search->root_score > -AI_MATE / 2) {
            ai_defence_advice(board, pos, player, board->move_count, root, count, search);
            advised = 1;
        }
    }

    if (search->checked[chosen.row * BOARD_SIZE + chosen.col] == 2) {
        for (int i = 1; i < count; ++i) {
            if (search->checked[root[i].row * BOARD_SIZE + root[i].col] == 2) continue;
            root[0] = root[i];
            root[i] = chosen;
            return root[0];
        }
    }
    return chosen;
}

static int ai_checked_layer(Board *board, AiPosition *pos, int player, AiMove root[], int count,
                            int depth, AiSearch *search, int *choice)
{
    int saved = search->root_score;
    while (ai_search_layer(board, pos, player, root, count, depth, search, choice)) {
        if (depth < 4 || count == 1 || board->move_count < 8 || abs(search->root_score) >= AI_MATE / 2)
            return 1;
        AiMove move = root[*choice];
        ai_recheck_move(board, pos, player, move, search);
        if (search->checked[move.row * BOARD_SIZE + move.col] != 2) return 1;
    }
    search->root_score = saved;
    return 0;
}

static int ai_search_layer(Board *board, AiPosition *pos, int player, const AiMove root[], int count,
                           int depth, AiSearch *search, int *choice)
{
    int best = -AI_INFINITY, best_index = 0;
    for (int i = 0; i < count; ++i) {
        if (ai_expired(search)) return 0;
        AiMove move = root[i];
        if (search->checked[move.row * BOARD_SIZE + move.col] == 2) continue;
        ai_put(board, move, player);
        ai_flip_position(pos, move, player, 1);
        int score;

        int bonus = search->adjustment[move.row * BOARD_SIZE + move.col];
        int needed = best;
        if (abs(best) < AI_MATE / 2) needed -= bonus;
        if (best == -AI_INFINITY || depth <= AI_FIRST_DEPTH) {
            score = -ai_negamax(board, pos, 3 - player, depth - 1, 1, -AI_INFINITY, -needed, search);
        } else {
            score = -ai_negamax(board, pos, 3 - player, depth - 1, 1, -needed - 1, -needed, search);
            if (!search->stopped && score > needed)
                score =
                    -ai_negamax(board, pos, 3 - player, depth - 1, 1, -AI_INFINITY, -needed, search);
        }
        ai_flip_position(pos, move, player, -1);
        ai_undo(board, move);
        if (ai_expired(search)) return 0;
        if (abs(score) < AI_MATE / 2) score += bonus;
        if (score > best) {
            best = score;
            best_index = i;
        }
    }
    if (best == -AI_INFINITY) return 0;
    search->root_score = best;
    *choice = best_index;
    return 1;
}

static int ai_expired(AiSearch *search)
{
    if (!search->stopped && game_seconds() >= search->deadline) search->stopped = 1;
    return search->stopped;
}

/* 03  博弈树搜索（Negamax 与 Alpha-Beta 剪枝）
 * 轮流从当前行棋方看分数。先处理成五和强制堵点，其余落点逐个比较，分数达到 beta 就剪枝。 */

#define AI_TT_SIZE (1u << 17)
enum { AI_EXACT, AI_LOWER, AI_UPPER };
typedef struct {
    uint64_t hash;
    unsigned run;
    int value, depth, flag, move;
} AiEntry;
static AiEntry ai_transposition[AI_TT_SIZE];

static int ai_block_five(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                         int beta, int estimate, AiSearch *search);
static int ai_find_legal_fork(Board *board, const AiPosition *pos, int color);
static int ai_short_forcing_win(Board *board, AiPosition *pos, int player, AiSearch *search);
static int ai_lookup(const Board *board, const AiPosition *pos, const AiEntry *entry, unsigned run,
                     int depth, int alpha, int beta, int *previous_move, int *value);
static AiMove ai_square(int id);
static int ai_reply_list(Board *board, AiPosition *pos, int player, AiMove moves[], int tried,
                         AiSearch *search);
static AiMove ai_take_best(AiMove moves[], int i, int n);
static int ai_allowed(Board *board, AiMove move, int player);
static void ai_flip_child(AiPosition *pos, AiMove move, int color, int add, int parent_depth);
static int ai_search_child(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                           int beta, AiSearch *search, int used, int priority);
static void ai_store_entry(AiEntry *entry, uint64_t key, unsigned run, int value, int depth, int flag,
                           int move);
static int ai_only_win(const AiPosition *pos, int color);

static int ai_negamax(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                      int beta, AiSearch *search)
{
    AiMove moves[AI_CELLS];
    int i = 0, n = -1, used = 0, best = -AI_INFINITY;
    if (board->move_count == AI_CELLS) return 0;

    int evaluation = (pos->score + pos->line_score * 3) / 4;
    int estimate = player == BLACK ? evaluation : -evaluation;

    estimate += 661;
    if (ai_expired(search)) return estimate;

    if (pos->distinct[player]) return AI_MATE - ply;
    if (pos->distinct[3 - player] > 1) return -AI_MATE + ply + 1;
    if (pos->distinct[3 - player])
        return ai_block_five(board, pos, player, depth, ply, alpha, beta, estimate, search);

    if (ai_find_legal_fork(board, pos, player) >= 0) return AI_MATE - ply - 2;

    if (ply <= 4 && depth > 0 && board->move_count >= 9 &&
        ai_short_forcing_win(board, pos, player, search))
        return AI_MATE - ply - 7;

    int extended =
        depth == 0 && ply == search->started_depth && ai_find_legal_fork(board, pos, 3 - player) >= 0;
    if (extended) depth = 2;
    if (depth <= 0) {
        int penalty = 653;
        int value = ai_find_legal_fork(board, pos, 3 - player) >= 0 ? estimate - penalty : estimate;
        if (board->move_count >= 9 && value < beta && ai_short_forcing_win(board, pos, player, search))
            return AI_MATE - ply - 7;
        return value;
    }

    uint64_t key = pos->hash;
    AiEntry *entry = &ai_transposition[key & (AI_TT_SIZE - 1)];
    int previous_move = -1, best_move = -1, original_alpha = alpha;
    int stored;
    if (ai_lookup(board, pos, entry, search->run, depth, alpha, beta, &previous_move, &stored))
        return stored;

    int tried = -1;

    int width = beta - alpha > 1 ? AI_WIDE : AI_NARROW;
    while (used < width) {
        if (search->stopped) break;
        AiMove move;

        if (previous_move >= 0 && tried < 0) {
            tried = previous_move;
            move = ai_square(previous_move);
        } else {
            if (n < 0) n = ai_reply_list(board, pos, player, moves, tried, search);
            if (i >= n) break;
            move = ai_take_best(moves, i++, n);
        }
        ai_put(board, move, player);
        if (!ai_allowed(board, move, player)) {
            ai_undo(board, move);
            continue;
        }
        ++used;
        if (move.wins) {
            ai_undo(board, move);
            return AI_MATE - ply;
        }
        ai_flip_child(pos, move, player, 1, depth);
        int value =
            ai_search_child(board, pos, player, depth, ply, alpha, beta, search, used, move.priority);
        ai_flip_child(pos, move, player, -1, depth);
        ai_undo(board, move);
        if (search->stopped) break;
        if (value > best) {
            best = value;
            best_move = move.row * BOARD_SIZE + move.col;
        }
        if (value > alpha) alpha = value;
        if (alpha >= beta) break;
    }
    if (used == 0 || search->stopped) return estimate;
    int flag = best >= beta ? AI_LOWER : (best <= original_alpha ? AI_UPPER : AI_EXACT);
    if (!extended) ai_store_entry(entry, key, search->run, best, depth, flag, best_move);
    return best;
}

static int ai_block_five(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                         int beta, int estimate, AiSearch *search)
{
    AiMove reply = ai_square(ai_only_win(pos, 3 - player));
    int value = -AI_MATE + ply + 1;
    ai_put(board, reply, player);
    if (ai_allowed(board, reply, player)) {
        value = estimate;
        if (depth > -7) {
            ai_flip_child(pos, reply, player, 1, depth);
            value = -ai_negamax(board, pos, 3 - player, depth - 1, ply + 1, -beta, -alpha, search);
            ai_flip_child(pos, reply, player, -1, depth);
        }
    }
    ai_undo(board, reply);
    return value;
}

/* 04  主变搜索与后着缩减
 * 先完整搜索首选，再用窄窗口试探后续落点。靠后的普通走法可少算两层，有改善时恢复深度重搜。 */

static int ai_recheck_fork(const Board *board, int player, int fork);
static int ai_cover_moves(const Board *board, const AiPosition *pos, int player, int fork,
                          AiMove moves[], int tried);
static int ai_next_mark(const uint64_t marks[], int start);
static int ai_piece(const Board *b, int id);
static AiMove ai_rate_move(const AiPosition *pos, int row, int col, int player);

static int ai_search_child(Board *board, AiPosition *pos, int player, int depth, int ply, int alpha,
                           int beta, AiSearch *search, int used, int priority)
{
    int other = 3 - player;
    if (used == 1 || depth < 3)
        return -ai_negamax(board, pos, other, depth - 1, ply + 1, -beta, -alpha, search);

    int protected_moves = beta - alpha > 1 ? 5 : 2;
    int cut = depth >= 4 && used > protected_moves && !pos->distinct[player] && !pos->forks[player] &&
              priority < 5000;
    int trial_depth = cut ? depth - 3 : depth - 1;
    int value = -ai_negamax(board, pos, other, trial_depth, ply + 1, -alpha - 1, -alpha, search);
    if (cut && !search->stopped && value > alpha)
        value = -ai_negamax(board, pos, other, depth - 1, ply + 1, -alpha - 1, -alpha, search);
    if (!search->stopped && value > alpha && value < beta)
        value = -ai_negamax(board, pos, other, depth - 1, ply + 1, -beta, -alpha, search);
    return value;
}

static int ai_reply_list(Board *board, AiPosition *pos, int player, AiMove moves[], int tried,
                         AiSearch *search)
{
    int fork = ai_find_legal_fork(board, pos, 3 - player);
    if (fork >= 0 && !ai_recheck_fork(board, 3 - player, fork))
        return ai_cover_moves(board, pos, player, fork, moves, tried);
    return ai_candidates(board, pos, player, moves, tried, search);
}

static AiMove ai_take_best(AiMove moves[], int i, int n)
{
    int first = i;
    for (int j = i + 1; j < n; ++j)
        if (ai_compare(&moves[j], &moves[first]) < 0) first = j;
    AiMove chosen = moves[first];
    moves[first] = moves[i];
    return chosen;
}

static int ai_cover_moves(const Board *board, const AiPosition *pos, int player, int fork,
                          AiMove moves[], int tried)
{
    int count = 0;

    uint64_t marks[AI_MARK_WORDS];
    for (int i = 0; i < AI_MARK_WORDS; ++i)
        marks[i] = pos->attack_points[BLACK][i] | pos->attack_points[WHITE][i];
    for (int id = ai_next_mark(marks, 0); id < AI_CELLS; id = ai_next_mark(marks, id + 1)) {
        if (id == tried || ai_piece(board, id) != EMPTY) continue;
        if (id == fork || pos->pairs[3 - player][fork][id] || pos->partners[player][id])
            moves[count++] = ai_rate_move(pos, id / BOARD_SIZE, id % BOARD_SIZE, player);
    }
    return count;
}

/* 05  置换表
 * 相同盘面优先尝试上次的好点。只有本次搜索、深度足够且分数界限适用时，才直接复用分数。 */

static int ai_lookup(const Board *board, const AiPosition *pos, const AiEntry *entry, unsigned run,
                     int depth, int alpha, int beta, int *previous_move, int *value)
{
    if (!entry->run || entry->hash != pos->hash) return 0;
    int id = entry->move;
    if (id >= 0 && ai_piece(board, id) == EMPTY && pos->neighbours[id]) *previous_move = id;

    if (entry->run != run || entry->depth < depth) return 0;
    *value = entry->value;
    if (entry->flag == AI_LOWER) return *value >= beta;
    if (entry->flag == AI_UPPER) return *value <= alpha;
    return entry->flag == AI_EXACT;
}

static void ai_store_entry(AiEntry *entry, uint64_t key, unsigned run, int value, int depth, int flag,
                           int move)
{
    if (entry->run == run && entry->hash == key && entry->depth > depth) return;
    *entry = (AiEntry){key, run, value, depth, flag, move};
}

/* 06  进攻顺序与连续冲四（VCF）
 * 先查 7 轮冲四，短搜访问的局面足够多时再查到 12 轮。每次冲四都验证对手的堵点或反击。 */

#define AI_SHORT_PROOF_SIZE (1u << 15)
typedef struct {
    uint64_t hash;
    unsigned run;
    int found;
} AiShortProof;
static AiShortProof ai_short_proofs[AI_SHORT_PROOF_SIZE];

static int ai_root_vcf(Board *board, AiPosition *pos, int player, double end);
static int ai_find_ban_plan(Board *board, AiPosition *pos, double end);
static int ai_find_setup(Board *board, AiPosition *pos, int attacker, AiMove moves[], int count,
                         double end);
static int ai_find_quiet_vcf(Board *board, AiPosition *pos, int attacker, const AiMove moves[],
                             int count, double end);
static int ai_change_direction(Board *board, AiPosition *pos, int player, int checks, int skip_setup,
                               double end);
static int ai_find_chain(Board *board, AiPosition *pos, int player, double end);
static int ai_forcing_win(Board *b, AiPosition *pos, int attacker, int attacks, int *nodes, double end);
static int ai_continue_four(Board *board, AiPosition *pos, int attacker, AiMove move, int attacks,
                            int *nodes, double end);
static int ai_only_partner(const AiPosition *pos, int color, int attack);
static void ai_flip_windows(AiPosition *pos, AiMove move, int color, int add, int score);

static int ai_find_attack(Board *board, AiPosition *pos, int player, AiMove all[], int n, double start,
                          double budget)
{
    int win = ai_root_vcf(board, pos, player, start + budget * 0.18);
    if (win < 0 && player == WHITE) win = ai_find_ban_plan(board, pos, start + budget * 0.21);
    if (win < 0) win = ai_find_setup(board, pos, player, all, n, start + budget * 0.23);
    if (win < 0) win = ai_find_quiet_vcf(board, pos, player, all, n, start + budget * 0.32);
    if (win < 0) win = ai_change_direction(board, pos, player, 2, 1, start + budget * 0.37);
    if (win < 0 && board->move_count >= 8)
        win = ai_find_chain(board, pos, player, start + budget * 0.42);
    return win;
}

static int ai_root_vcf(Board *board, AiPosition *pos, int player, double end)
{
    const int short_limit = 1800, short_rounds = 7;
    int nodes = short_limit;
    int id = ai_forcing_win(board, pos, player, short_rounds, &nodes, end);
    if (id >= 0 || nodes < 0 || short_limit - nodes < short_rounds) return id;
    nodes = 6500;
    return ai_forcing_win(board, pos, player, 12, &nodes, end);
}

static int ai_forcing_win(Board *b, AiPosition *pos, int attacker, int attacks, int *nodes, double end)
{
    if (*nodes <= 0) return -1;
    if (game_seconds() >= end) {
        *nodes = -1;
        return -1;
    }
    --*nodes;
    int defender = 3 - attacker;
    if (pos->distinct[attacker]) return ai_only_win(pos, attacker);
    if (!attacks || pos->distinct[defender] > 1) return -1;
    int forced = pos->distinct[defender] ? ai_only_win(pos, defender) : -1;
    const uint64_t *candidates = pos->attack_points[attacker];
    int first = forced >= 0 ? forced : ai_next_mark(candidates, 0);
    int last = forced >= 0 ? forced + 1 : AI_CELLS;

    for (int two = 1; two >= 0; --two) {
        for (int id = first; id < last; id = ai_next_mark(candidates, id + 1)) {
            int count = pos->partners[attacker][id];
            if (!count || (count >= 2) != two) continue;
            if (*nodes <= 0) return -1;
            AiMove move = ai_square(id);
            ai_put(b, move, attacker);
            int won = ai_allowed(b, move, attacker) &&
                      (two || ai_continue_four(b, pos, attacker, move, attacks, nodes, end));
            ai_undo(b, move);
            if (won) return id;
        }
    }
    return -1;
}

static int ai_continue_four(Board *board, AiPosition *pos, int attacker, AiMove move, int attacks,
                            int *nodes, double end)
{
    int defender = 3 - attacker;
    int id = move.row * BOARD_SIZE + move.col;
    AiMove reply = ai_square(ai_only_partner(pos, attacker, id));
    ai_put(board, reply, defender);
    int won = !ai_allowed(board, reply, defender);
    if (!won && attacks > 1) {
        ai_flip_windows(pos, move, attacker, 1, 0);
        ai_flip_windows(pos, reply, defender, 1, 0);
        won = ai_forcing_win(board, pos, attacker, attacks - 1, nodes, end) >= 0;
        ai_flip_windows(pos, reply, defender, -1, 0);
        ai_flip_windows(pos, move, attacker, -1, 0);
    }
    ai_undo(board, reply);
    return won;
}

static int ai_short_forcing_win(Board *board, AiPosition *pos, int player, AiSearch *search)
{
    const uint64_t *attacks = pos->attack_points[player];
    int first = ai_next_mark(attacks, 0);
    if (first >= AI_CELLS) return 0;
    AiShortProof *entry = &ai_short_proofs[pos->hash & (AI_SHORT_PROOF_SIZE - 1)];
    if (entry->run && entry->run == search->run && entry->hash == pos->hash) return entry->found;
    int nodes = 55;
    int found = ai_forcing_win(board, pos, player, 4, &nodes, search->deadline) >= 0;
    if (nodes < 0) search->stopped = 1;
    if (!ai_expired(search)) *entry = (AiShortProof){pos->hash, search->run, found};
    return found;
}

/* 07  防守筛选与复核
 * 逐一试走，排查对方的连续冲四、铺垫和转攻。首选若被证实会输，就排除它并重搜本层。 */

typedef struct {
    double end;
    int left;
} AiProof;
enum { AI_UNPROVEN, AI_SWITCH, AI_SETUP, AI_FOURS };

static int ai_defence_risk(Board *board, AiPosition *pos, int other, double end, double limit);
static int ai_setup_after_move(Board *board, AiPosition *pos, int player, double end);
static int ai_attack_chain(Board *board, AiPosition *pos, int player, int rounds, AiProof *proof);

static int ai_safe_moves(Board *board, AiPosition *pos, int player, const AiMove all[], int total,
                         AiMove root[], double end, double allowance)
{
    int best = AI_FOURS, count = 0;
    for (int i = 0; i < total; ++i) {
        double now = game_seconds();
        if (now >= end) break;
        AiMove move = all[i];
        ai_put(board, move, player);
        if (!ai_allowed(board, move, player)) {
            ai_undo(board, move);
            continue;
        }
        double limit = now + allowance;
        if (limit > end) limit = end;
        ai_flip_position(pos, move, player, 1);
        int risk = ai_defence_risk(board, pos, 3 - player, end, limit);
        ai_flip_position(pos, move, player, -1);
        ai_undo(board, move);

        if (risk > best) continue;
        if (risk < best) {
            best = risk;
            count = 0;
        }
        if (count < AI_ROOT_WIDTH) root[count++] = move;
        if (best == AI_UNPROVEN && count == AI_ROOT_WIDTH) break;
    }
    return count;
}

static int ai_defence_risk(Board *board, AiPosition *pos, int other, double end, double limit)
{
    if (ai_root_vcf(board, pos, other, end) >= 0) return AI_FOURS;
    if (board->move_count < 8) return AI_UNPROVEN;
    if (ai_setup_after_move(board, pos, other, limit) >= 0) return AI_SETUP;
    if (ai_change_direction(board, pos, other, 2, 1, limit) >= 0) return AI_SWITCH;
    AiProof proof = {limit, 105};
    if (ai_attack_chain(board, pos, other, 4, &proof) >= 0) return AI_SWITCH;

    if (proof.left <= 0 && game_seconds() < limit) {
        proof.left = 1400;
        if (ai_attack_chain(board, pos, other, 6, &proof) >= 0) return AI_SWITCH;
    }
    return AI_UNPROVEN;
}

static void ai_recheck_move(Board *board, AiPosition *pos, int player, AiMove move, AiSearch *search)
{
    int id = move.row * BOARD_SIZE + move.col;
    if (search->checked[id]) return;
    double now = game_seconds();
    AiProof proof = {now + (search->deadline - now) * 0.08, 12500};
    ai_put(board, move, player);
    ai_flip_position(pos, move, player, 1);
    int lost = ai_attack_chain(board, pos, 3 - player, 8, &proof) >= 0;

    if (!lost && game_seconds() < proof.end)
        lost = ai_change_direction(board, pos, 3 - player, 2, 1, proof.end) >= 0;

    if (!lost && !pos->distinct[player] && game_seconds() < proof.end) {
        AiMove next[AI_CELLS];
        AiSearch probe = {.deadline = proof.end};
        int count = ai_candidates(board, pos, 3 - player, next, -1, &probe);
        lost = ai_find_quiet_vcf(board, pos, 3 - player, next, count, proof.end) >= 0;
    }
    ai_flip_position(pos, move, player, -1);
    ai_undo(board, move);
    search->checked[id] = lost ? 2 : 1;
}

/* 08  逼禁与解围
 * 白棋先试冲四，再让裁判检查黑棋的唯一堵点。黑棋防守时也尝试反冲和改变禁手棋形。 */

typedef struct {
    int cells[5], before, after;
} AiWindow;
static AiWindow ai_windows[4 * AI_CELLS];
static int ai_window_count;

typedef struct {
    int window, bit;
} AiWindowLink;
static AiWindowLink ai_links[AI_CELLS][28];
static unsigned char ai_link_count[AI_CELLS];
typedef struct {
    unsigned char color, amount, count, holes[3];
} AiContact;
static AiContact ai_contact[1 << 14];

static int ai_forbidden_block(Board *board, int attack, int block);
static int ai_simple_black(const Board *board, AiMove move);
static int ai_ban_targets(const Board *board, const AiPosition *pos, unsigned char targets[]);
static int ai_ban_replies(Board *board, AiPosition *pos, int attack, int rounds, AiProof *proof);
static int ai_after_reply(Board *board, AiPosition *pos, int player, int id, int rounds,
                          AiProof *proof);

static int ai_ban_attack(Board *board, const AiPosition *pos)
{
    if (pos->distinct[WHITE] || pos->distinct[BLACK] > 1) return -1;
    int forced = ai_only_win(pos, BLACK);
    const uint64_t *marks = pos->attack_points[WHITE];
    for (int id = ai_next_mark(marks, 0); id < AI_CELLS; id = ai_next_mark(marks, id + 1)) {
        if (forced >= 0 && forced != id) continue;
        int block = ai_only_partner(pos, WHITE, id);
        if (block >= 0 && ai_forbidden_block(board, id, block)) return id;
    }
    return -1;
}

static int ai_forbidden_block(Board *board, int attack, int block)
{
    AiMove white = ai_square(attack);
    AiMove black = ai_square(block);
    ai_put(board, white, WHITE);
    ai_put(board, black, BLACK);
    RuleResult result = RULE_CONTINUE;
    if (!ai_simple_black(board, black)) result = rule_judge(board, black.row, black.col);
    ai_undo(board, black);
    ai_undo(board, white);
    if (result == RULE_OVERLINE || result == RULE_DOUBLE_FOUR || result == RULE_DOUBLE_THREE)
        return result;
    return 0;
}

static int ai_escape_ban(Board *board, AiPosition *pos, AiMove moves[], int count)
{
    AiMove safe[AI_CELLS];
    int n = 0;
    for (int id = 0; id < AI_CELLS; ++id) {
        if (ai_piece(board, id) != EMPTY) continue;
        AiMove m = ai_square(id);
        ai_put(board, m, BLACK);
        int saved = 0;
        if (ai_allowed(board, m, BLACK)) {
            ai_flip_windows(pos, m, BLACK, 1, 0);
            saved = ai_ban_attack(board, pos) < 0;
            ai_flip_windows(pos, m, BLACK, -1, 0);
        }
        ai_undo(board, m);
        if (saved) safe[n++] = ai_rate_move(pos, m.row, m.col, BLACK);
    }
    if (!n) return count;
    memcpy(moves, safe, (size_t)n * sizeof *moves);
    qsort(moves, (size_t)n, sizeof *moves, ai_compare);
    return n;
}

static int ai_find_ban_plan(Board *board, AiPosition *pos, double end)
{
    if (board->move_count < 9 || game_seconds() >= end) return -1;
    unsigned char targets[AI_CELLS] = {0};
    if (!ai_ban_targets(board, pos, targets)) return -1;
    AiProof proof = {end, 4500};
    for (int id = 0; id < AI_CELLS; ++id) {
        if (!targets[id]) continue;
        if (proof.left <= 0 || game_seconds() >= end) break;
        AiMove move = ai_square(id);
        ai_put(board, move, WHITE);
        ai_flip_position(pos, move, WHITE, 1);
        int attack = pos->distinct[BLACK] ? -1 : ai_ban_attack(board, pos);
        int won = attack >= 0 && ai_ban_replies(board, pos, attack, 5, &proof);
        ai_flip_position(pos, move, WHITE, -1);
        ai_undo(board, move);
        if (won) return id;
    }
    return -1;
}

static int ai_ban_replies(Board *board, AiPosition *pos, int attack, int rounds, AiProof *proof)
{
    int block = ai_only_partner(pos, WHITE, attack);
    for (int urgent = 1; urgent >= 0; --urgent) {
        for (int id = 0; id < AI_CELLS; ++id) {
            if (ai_piece(board, id) != EMPTY) continue;
            int danger = id == attack || id == block || pos->partners[BLACK][id];
            if (danger != urgent) continue;
            if (proof->left <= 0 || game_seconds() >= proof->end) return 0;
            if (!danger) {
                AiMove reply = ai_square(id);
                ai_put(board, reply, BLACK);
                int remains = ai_forbidden_block(board, attack, block);
                ai_undo(board, reply);
                if (remains) continue;
            }
            if (!ai_after_reply(board, pos, WHITE, id, rounds, proof)) return 0;
        }
    }
    return 1;
}

static int ai_ban_targets(const Board *board, const AiPosition *pos, unsigned char targets[])
{
    int count = 0;
    for (int id = 0; id < AI_CELLS; ++id) {
        if (!(pos->contact[WHITE][id] & 31) || ai_simple_black(board, ai_square(id))) continue;
        for (int i = 0; i < ai_link_count[id]; ++i) {
            AiWindowLink link = ai_links[id][i];
            if (link.bit >= 10) continue;
            const AiContact *line = &ai_contact[pos->code[link.window]];
            if (line->color != WHITE || line->count != 3) continue;
            for (int k = 0; k < 3; ++k) {
                int at = ai_windows[link.window].cells[line->holes[k]];
                if (at == id || targets[at]) continue;
                targets[at] = 1;
                ++count;
            }
        }
    }
    return count;
}

/* 09  连续攻杀
 * 交替尝试活三和冲四，对每个有效防点继续验证。节点或时间用尽时，只表示暂时没找到赢法。 */

typedef struct {
    uint64_t hash;
    int count, rounds;
} AiChainPlan;
#define AI_CHAIN_SIZE (1u << 14)
typedef struct {
    uint64_t key;
    unsigned run;
    int player, rounds;
} AiChainEntry;
static AiChainEntry ai_chain_cache[AI_CHAIN_SIZE];
static uint64_t ai_zobrist[3][AI_CELLS];

static int ai_remaining_rounds(const Board *board, const AiPosition *pos, int player, AiChainPlan plan);
static int ai_test_replies(Board *board, AiPosition *pos, int player, int rounds, AiProof *proof);
static int ai_setup_reply(Board *board, AiPosition *pos, int attacker, int id, int *nodes, double end);

static int ai_find_chain(Board *board, AiPosition *pos, int player, double end)
{
    static AiChainPlan plan[3];
    int remaining = ai_remaining_rounds(board, pos, player, plan[player]);
    plan[player].rounds = 0;

    const int rounds[] = {4, 6, 8, remaining};
    const int allowance[] = {2100, 4000, 9500, 10500};
    AiProof proof = {end, 0};
    for (int i = 0; i < 4; ++i) {
        if (rounds[i] <= 0 || game_seconds() >= end) break;
        proof.left += allowance[i];
        int id = ai_attack_chain(board, pos, player, rounds[i], &proof);
        if (id < 0) continue;
        plan[player].hash = pos->hash ^ ai_zobrist[player][id];
        plan[player].count = board->move_count + 1;
        plan[player].rounds = rounds[i] - 1;
        return id;
    }
    return -1;
}

static int ai_attack_chain(Board *board, AiPosition *pos, int player, int rounds, AiProof *proof)
{
    if (proof->left <= 0 || game_seconds() >= proof->end) return -1;
    if (pos->distinct[player]) return ai_only_win(pos, player);
    if (pos->distinct[3 - player] >= 2) return -1;
    AiChainEntry *item = &ai_chain_cache[pos->hash & (AI_CHAIN_SIZE - 1)];
    if (item->key == pos->hash && item->player == player && item->run == ai_run &&
        item->rounds >= rounds)
        return -1;

    int checks = proof->left < 54 ? proof->left : 54;
    int nodes = checks;
    int win = ai_forcing_win(board, pos, player, 5, &nodes, proof->end);
    proof->left -= checks - nodes;
    if (win >= 0 || rounds == 0 || proof->left <= 0) return win;

    AiMove choices[AI_CELLS];
    int forced = ai_only_win(pos, 3 - player), n = 0;
    unsigned char targets[AI_CELLS] = {0};
    if (player == WHITE && forced < 0 && rounds >= 3) ai_ban_targets(board, pos, targets);
    for (int id = 0; id < AI_CELLS; ++id) {
        if (forced >= 0 && forced != id) continue;

        if (forced < 0 && !pos->contact[player][id]) continue;
        if (!pos->neighbours[id] || ai_piece(board, id) != EMPTY) continue;
        AiMove move = ai_rate_move(pos, id / BOARD_SIZE, id % BOARD_SIZE, player);
        if (targets[id]) move.priority += 1150;
        if (forced >= 0 || move.setup_rank >= 1000 || pos->partners[player][id] || targets[id])
            choices[n++] = move;
    }
    qsort(choices, (size_t)n, sizeof *choices, ai_compare);
    for (int i = 0; i < n && i < 10; ++i) {
        if (proof->left <= 0 || game_seconds() >= proof->end) return -1;
        --proof->left;
        AiMove move = choices[i];
        ai_put(board, move, player);
        int won = 0;
        if (ai_allowed(board, move, player)) {
            ai_flip_position(pos, move, player, 1);
            won = ai_test_replies(board, pos, player, rounds, proof);
            ai_flip_position(pos, move, player, -1);
        }
        ai_undo(board, move);
        if (won) return move.row * BOARD_SIZE + move.col;
    }
    if (proof->left > 0 && game_seconds() < proof->end)
        *item = (AiChainEntry){pos->hash, ai_run, player, rounds};
    return -1;
}

static int ai_test_replies(Board *board, AiPosition *pos, int player, int rounds, AiProof *proof)
{
    int other = 3 - player;
    if (pos->distinct[other]) return 0;
    if (pos->distinct[player] >= 2) return 1;
    if (pos->distinct[player])
        return ai_after_reply(board, pos, player, ai_only_win(pos, player), rounds, proof);

    int fork = ai_find_legal_fork(board, pos, player);
    if (fork < 0) {
        if (player != WHITE) return 0;
        int attack = ai_ban_attack(board, pos);
        return attack >= 0 && ai_ban_replies(board, pos, attack, rounds, proof);
    }

    for (int counter = 1; counter >= 0; --counter) {
        const uint64_t *marks = pos->attack_points[counter ? other : player];
        for (int id = ai_next_mark(marks, 0); id < AI_CELLS; id = ai_next_mark(marks, id + 1)) {
            if (!counter) {
                if (pos->partners[other][id]) continue;
                if (id != fork && !pos->pairs[player][fork][id]) continue;
            }
            if (proof->left <= 0 || game_seconds() >= proof->end) return 0;
            if (!ai_after_reply(board, pos, player, id, rounds, proof)) return 0;
        }
    }

    if (ai_recheck_fork(board, player, fork)) {
        for (int id = 0; id < AI_CELLS; ++id) {
            if (ai_piece(board, id) != EMPTY) continue;
            if (id == fork || pos->pairs[player][fork][id] || pos->partners[other][id]) continue;
            if (game_seconds() >= proof->end) return 0;
            if (!ai_setup_reply(board, pos, player, id, &proof->left, proof->end)) return 0;
        }
    }
    return 1;
}

static int ai_after_reply(Board *board, AiPosition *pos, int player, int id, int rounds, AiProof *proof)
{
    int opponent = 3 - player;
    AiMove reply = ai_square(id);
    ai_put(board, reply, opponent);
    int won = !ai_allowed(board, reply, opponent);
    if (!won) {
        ai_flip_position(pos, reply, opponent, 1);
        won = ai_attack_chain(board, pos, player, rounds - 1, proof) >= 0;
        ai_flip_position(pos, reply, opponent, -1);
    }
    ai_undo(board, reply);
    return won;
}

static int ai_remaining_rounds(const Board *board, const AiPosition *pos, int player, AiChainPlan plan)
{
    if (plan.rounds <= 0 || board->move_count != plan.count + 1) return 0;
    if (!board_inside(board->last_row, board->last_col)) return 0;
    int id = board->last_row * BOARD_SIZE + board->last_col;
    if (ai_piece(board, id) != 3 - player) return 0;
    if ((pos->hash ^ ai_zobrist[3 - player][id]) != plan.hash) return 0;
    return plan.rounds;
}

/* 10  铺垫与转攻
 * 先试不直接冲四的铺垫手，或冲四逼应后换方向。只有逐一排除有效防守后才采用这条路线。 */

static int ai_compare_setups(const void *a, const void *b);
static int ai_prove_setup(Board *board, AiPosition *pos, int attacker, AiMove move, double end);
static int ai_prove_quiet_vcf(Board *board, AiPosition *pos, int attacker, AiMove move, double end);
static int ai_check_following_setup(Board *board, AiPosition *pos, int attacker, int id, double end,
                                    int *attempts);
static int ai_fork_stops_counter(Board *board, const AiPosition *pos, int attacker);

static int ai_change_direction(Board *board, AiPosition *pos, int player, int checks, int skip_setup,
                               double end)
{
    int other = 3 - player;
    if (game_seconds() >= end || pos->distinct[other] > 1) return -1;
    if (!skip_setup) {
        int setup = ai_setup_after_move(board, pos, player, end);
        if (setup >= 0) return setup;
    }
    if (checks == 0) return -1;
    const uint64_t *marks = pos->attack_points[player];
    int forced = ai_only_win(pos, other);
    for (int id = ai_next_mark(marks, 0); id < AI_CELLS; id = ai_next_mark(marks, id + 1)) {
        if (game_seconds() >= end) return -1;
        if (forced >= 0 && forced != id) continue;
        if (pos->partners[player][id] != 1) continue;
        AiMove move = ai_square(id);
        AiMove reply = ai_square(ai_only_partner(pos, player, id));
        ai_put(board, move, player);
        if (!ai_allowed(board, move, player)) {
            ai_undo(board, move);
            continue;
        }
        ai_flip_position(pos, move, player, 1);
        ai_put(board, reply, other);
        int won = !ai_allowed(board, reply, other);
        if (!won) {
            ai_flip_position(pos, reply, other, 1);
            won = ai_change_direction(board, pos, player, checks - 1, 0, end) >= 0;
            ai_flip_position(pos, reply, other, -1);
        }
        ai_undo(board, reply);
        ai_flip_position(pos, move, player, -1);
        ai_undo(board, move);
        if (won) return id;
    }
    return -1;
}

static int ai_setup_after_move(Board *board, AiPosition *pos, int player, double end)
{
    if (pos->distinct[3 - player] || game_seconds() >= end) return -1;
    AiSearch probe = {.deadline = end};
    AiMove moves[AI_CELLS];
    int count = ai_candidates(board, pos, player, moves, -1, &probe);

    if (player == WHITE && !pos->distinct[BLACK]) {
        int plan = ai_find_ban_plan(board, pos, end);
        if (plan >= 0) return plan;
    }
    int point = ai_find_setup(board, pos, player, moves, count, end);
    if (point >= 0) return point;
    return ai_find_quiet_vcf(board, pos, player, moves, count, end);
}

static int ai_find_setup(Board *board, AiPosition *pos, int attacker, AiMove moves[], int count,
                         double end)
{
    if (board->move_count < 7 || pos->distinct[3 - attacker] || game_seconds() >= end) return -1;
    AiMove ordered[AI_CELLS];
    memcpy(ordered, moves, (size_t)count * sizeof *moves);
    qsort(ordered, (size_t)count, sizeof *ordered, ai_compare_setups);
    for (int i = 0; i < count && i < 30; ++i) {
        AiMove move = ordered[i];
        if (move.setup_rank < 140 || game_seconds() >= end) break;
        if (ai_prove_setup(board, pos, attacker, move, end)) return move.row * BOARD_SIZE + move.col;
    }
    return -1;
}

static int ai_prove_setup(Board *board, AiPosition *pos, int attacker, AiMove move, double end)
{
    ai_put(board, move, attacker);
    if (!ai_allowed(board, move, attacker)) {
        ai_undo(board, move);
        return 0;
    }
    ai_flip_windows(pos, move, attacker, 1, 0);
    int defender = 3 - attacker, fork = -1, nodes = 480;
    if (!pos->distinct[attacker] && !pos->distinct[defender])
        fork = ai_find_legal_fork(board, pos, attacker);
    int proved = fork >= 0;
    int check_all = proved && ai_recheck_fork(board, attacker, fork);
    for (int urgent = 1; urgent >= 0 && proved; --urgent) {
        for (int id = 0; id < AI_CELLS; ++id) {
            if (ai_piece(board, id) != EMPTY) continue;
            int danger = id == fork || pos->pairs[attacker][fork][id] || pos->partners[defender][id];

            if (danger != urgent || (!check_all && !danger)) continue;
            if (game_seconds() >= end || !ai_setup_reply(board, pos, attacker, id, &nodes, end)) {
                proved = 0;
                break;
            }
        }
    }
    ai_flip_windows(pos, move, attacker, -1, 0);
    ai_undo(board, move);
    return proved;
}

static int ai_compare_setups(const void *a, const void *b)
{
    const AiMove *first = a, *second = b;
    if (first->setup_rank != second->setup_rank) return second->setup_rank - first->setup_rank;
    return ai_compare(a, b);
}

static int ai_find_quiet_vcf(Board *board, AiPosition *pos, int attacker, const AiMove moves[],
                             int count, double end)
{
    if (board->move_count < 9 || pos->distinct[3 - attacker] || game_seconds() >= end) return -1;
    AiMove ordered[AI_CELLS];
    memcpy(ordered, moves, (size_t)count * sizeof *moves);
    qsort(ordered, (size_t)count, sizeof *ordered, ai_compare_setups);
    for (int i = 0; i < count && i < 10; ++i) {
        AiMove move = ordered[i];
        if (move.setup_rank < 950 || game_seconds() >= end) break;
        if (ai_prove_quiet_vcf(board, pos, attacker, move, end))
            return move.row * BOARD_SIZE + move.col;
    }
    return -1;
}

static int ai_prove_quiet_vcf(Board *board, AiPosition *pos, int attacker, AiMove move, double end)
{
    ai_put(board, move, attacker);
    if (!ai_allowed(board, move, attacker)) {
        ai_undo(board, move);
        return 0;
    }
    ai_flip_position(pos, move, attacker, 1);
    int defender = 3 - attacker, nodes = 3000, threat = -1, attempts = 10;
    if (!pos->distinct[attacker] && !pos->distinct[defender] && board->move_count < AI_CELLS)
        threat = ai_forcing_win(board, pos, attacker, 5, &nodes, end);
    int proved = threat >= 0;

    for (int urgent = 1; urgent >= 0 && proved; --urgent) {
        for (int id = 0; id < AI_CELLS; ++id) {
            if (ai_piece(board, id) != EMPTY) continue;
            int danger =
                id == threat || pos->pairs[attacker][threat][id] || pos->partners[defender][id];
            if (danger != urgent) continue;
            if (nodes <= 0 || game_seconds() >= end) {
                proved = 0;
                break;
            }
            if (ai_setup_reply(board, pos, attacker, id, &nodes, end)) continue;
            if (ai_check_following_setup(board, pos, attacker, id, end, &attempts)) continue;
            proved = 0;
            break;
        }
    }
    ai_flip_position(pos, move, attacker, -1);
    ai_undo(board, move);
    return proved;
}

static int ai_check_following_setup(Board *board, AiPosition *pos, int attacker, int id, double end,
                                    int *attempts)
{
    if (*attempts <= 0 || game_seconds() >= end) return 0;
    --*attempts;
    int defender = 3 - attacker;
    AiMove reply = ai_square(id);
    ai_put(board, reply, defender);
    int survives = 1;
    if (ai_allowed(board, reply, defender)) {
        ai_flip_position(pos, reply, defender, 1);
        AiMove moves[AI_CELLS];
        double reply_end = game_seconds() + 0.008;
        if (reply_end > end) reply_end = end;
        AiSearch proof = {.deadline = reply_end};
        int count = ai_candidates(board, pos, attacker, moves, -1, &proof);
        survives = ai_find_setup(board, pos, attacker, moves, count, reply_end) >= 0;
        ai_flip_position(pos, reply, defender, -1);
    }
    ai_undo(board, reply);
    return survives;
}

static int ai_setup_reply(Board *board, AiPosition *pos, int attacker, int id, int *nodes, double end)
{
    int defender = 3 - attacker;
    AiMove reply = ai_square(id);
    ai_put(board, reply, defender);
    int survives = 1;
    if (ai_allowed(board, reply, defender)) {
        ai_flip_windows(pos, reply, defender, 1, 0);
        survives = pos->distinct[attacker] > 0;
        if (!survives && !pos->distinct[defender])
            survives = ai_find_legal_fork(board, pos, attacker) >= 0;
        if (!survives && pos->distinct[defender] == 1)
            survives = ai_fork_stops_counter(board, pos, attacker);
        if (!survives && pos->distinct[defender] < 2 && *nodes > 0 && game_seconds() < end)
            survives = ai_forcing_win(board, pos, attacker, 4, nodes, end) >= 0;
        ai_flip_windows(pos, reply, defender, -1, 0);
    }
    ai_undo(board, reply);
    return survives;
}

static int ai_fork_stops_counter(Board *board, const AiPosition *pos, int attacker)
{
    int id = ai_only_win(pos, 3 - attacker);
    if (pos->partners[attacker][id] < 2) return 0;
    AiMove move = ai_square(id);
    ai_put(board, move, attacker);
    int legal = ai_allowed(board, move, attacker);
    ai_undo(board, move);
    return legal;
}

/* 11  胜点判断
 * 记录每个冲四点能通向哪些成五点。若能留下两个不同胜点，还要检查黑棋落子本身是否合法。 */

typedef struct {
    int score[3];
    unsigned char winning[3], next_wins[3], open_three[3], ready;
    unsigned char black_fours, black_threes;
    int16_t coached[2];
    unsigned char strength[3];
    int16_t bonus[3];
} AiAxisRating;

#define AI_AXIS_OVERLINE 2
static AiAxisRating ai_axis_ratings[1u << 20];
static unsigned char ai_axis_cells[AI_CELLS][4][10];
static int ai_axes_ready;

static AiAxisRating *ai_read_axis(const Board *board, int id, int d);

static int ai_find_legal_fork(Board *board, const AiPosition *pos, int color)
{
    if (!pos->forks[color]) return -1;
    const uint64_t *attacks = pos->attack_points[color];
    for (int id = ai_next_mark(attacks, 0); id < AI_CELLS; id = ai_next_mark(attacks, id + 1)) {
        if (pos->partners[color][id] < 2) continue;
        if (color == WHITE) return id;
        AiMove move = ai_square(id);
        ai_put(board, move, color);
        int legal = ai_allowed(board, move, color);
        ai_undo(board, move);
        if (legal) return id;
    }
    return -1;
}

static int ai_recheck_fork(const Board *board, int player, int fork)
{
    if (player == WHITE) return 0;
    int threes = 0;
    for (int d = 0; d < 4; ++d) threes += ai_read_axis(board, fork, d)->black_threes;
    return threes >= 2;
}

static int ai_only_win(const AiPosition *pos, int color)
{
    int id = ai_next_mark(pos->win_points[color], 0);
    return id < AI_CELLS ? id : -1;
}

static int ai_only_partner(const AiPosition *pos, int color, int attack)
{
    return pos->partners[color][attack] == 1 ? pos->partner_xor[color][attack] : -1;
}

static int ai_next_mark(const uint64_t marks[], int start)
{
    int word = start / 64;
    if (word >= AI_MARK_WORDS) return AI_CELLS;
    uint64_t remaining = marks[word] & (UINT64_MAX << (start % 64));
    while (!remaining && ++word < AI_MARK_WORDS) remaining = marks[word];
    return remaining ? 64 * word + __builtin_ctzll(remaining) : AI_CELLS;
}

/* 12  候选排序与防守建议
 * 用对练学到的分数调整尝试顺序。局势不利时，再给普通走法有限的分数修正，不改已判定的胜负。 */

static int ai_move_hint(Board *board, AiPosition *pos, int player, int stones, AiMove move);
static void ai_move_features(AiPosition *pos, AiMove move, int player, int stones, int x[56]);
static int ai_move_order(const int x[56]);
static int ai_ban_bonus(Board *board, AiPosition *pos, AiMove move);

static void ai_rank_choices(Board *board, AiPosition *pos, int player, int stones, AiMove moves[],
                            int count)
{
    int value[AI_CELLS];
    for (int i = 0; i < count; ++i) {
        AiMove m = moves[i];
        int score = ai_move_hint(board, pos, player, stones, m);
        int j = i;
        while (j > 0 && value[j - 1] < score) {
            moves[j] = moves[j - 1];
            value[j] = value[j - 1];
            --j;
        }
        moves[j] = m;
        value[j] = score;
    }
}

static void ai_defence_advice(Board *board, AiPosition *pos, int player, int stones,
                              const AiMove moves[], int count, AiSearch *search)
{
    int value[AI_CELLS], best = -AI_INFINITY;
    for (int i = 0; i < count; ++i) {
        value[i] = ai_move_hint(board, pos, player, stones, moves[i]);
        if (value[i] > best) best = value[i];
    }
    for (int i = 0; i < count; ++i) {
        int id = moves[i].row * BOARD_SIZE + moves[i].col;
        int bonus = (value[i] - best) * 180 / 256;
        if (bonus < -480) bonus = -480;
        search->adjustment[id] = bonus;
    }
}

static int ai_move_hint(Board *board, AiPosition *pos, int player, int stones, AiMove move)
{
    int features[56] = {0};
    ai_move_features(pos, move, player, stones, features);
    int value = ai_move_order(features);
    if (player == WHITE) value += ai_ban_bonus(board, pos, move) / 2;
    return value;
}

static int ai_ban_bonus(Board *board, AiPosition *pos, AiMove move)
{
    if (board->move_count < 9 || pos->partners[WHITE][move.row * BOARD_SIZE + move.col]) return 0;
    int kind = 0;
    ai_put(board, move, WHITE);
    ai_flip_position(pos, move, WHITE, 1);
    if (!pos->forks[WHITE] && !pos->distinct[BLACK]) {
        int id = ai_ban_attack(board, pos);
        if (id >= 0) kind = ai_forbidden_block(board, id, ai_only_partner(pos, WHITE, id));
    }
    ai_flip_position(pos, move, WHITE, -1);
    ai_undo(board, move);
    if (kind == RULE_OVERLINE) return 270;
    if (kind == RULE_DOUBLE_FOUR) return 577;
    if (kind == RULE_DOUBLE_THREE) return 467;
    return 0;
}

/* 13  落点评分
 * 优先检查成五、堵五和双胜点，再比较四个方向的连子、活三和反击。相同线形可以复用评分。 */

typedef struct {
    int best, next, total;
} AiPlan;
typedef struct {
    unsigned axes[4];
    AiMove move;
    int valid;
} AiRating;
static AiRating ai_ratings[2][AI_CELLS][32];

static AiMove ai_calculate_move(const AiPosition *pos, int row, int col, int player);
static void ai_rate_axis(AiAxisRating *rating, unsigned code);
static void ai_extend_plan(AiPlan *plan, int grade, int opponent);
static int ai_plan_score(AiPlan own, AiPlan other);

static int ai_candidates(const Board *board, const AiPosition *pos, int player, AiMove moves[],
                         int tried, AiSearch *search)
{
    int r, c, n = 0;
    if (search && ai_expired(search)) return 0;
    for (r = 0; r < BOARD_SIZE; ++r) {
        for (c = 0; c < BOARD_SIZE; ++c) {
            int id = r * BOARD_SIZE + c;
            if (id == tried || board->cells[r][c] != EMPTY || !pos->neighbours[id]) continue;
            moves[n++] = ai_rate_move(pos, r, c, player);
        }
    }
    return n;
}

static int ai_compare(const void *a, const void *b)
{
    const AiMove *left = a, *right = b;
    if (left->priority != right->priority) return right->priority - left->priority;
    if (left->row != right->row) return left->row - right->row;
    return left->col - right->col;
}

static AiMove ai_rate_move(const AiPosition *pos, int row, int col, int player)
{
    int id = row * BOARD_SIZE + col;
    const unsigned *p = pos->patterns[id];
    unsigned hash = p[0] * 31u + p[1] * 191u + p[2] * 859u + p[3] * 3347u;
    int slot = (int)((hash * 2654435761u) >> 27);
    AiRating *item = &ai_ratings[player - 1][id][slot];
    if (!item->valid || memcmp(item->axes, p, sizeof item->axes)) {
        memcpy(item->axes, p, sizeof item->axes);
        item->move = ai_calculate_move(pos, row, col, player);
        item->valid = 1;
    }
    return item->move;
}

static AiMove ai_calculate_move(const AiPosition *pos, int row, int col, int player)
{
    int score[3] = {0}, winning[3] = {0}, next_wins[3] = {0}, threes[3] = {0}, d;
    int id = row * BOARD_SIZE + col;
    int centre = BOARD_SIZE / 2;
    int overline = 0, black_fours = 0, black_threes = 0;
    int learned = 0;
    AiPlan own = {0}, other = {0};
    AiMove move = {0};
    for (d = 0; d < 4; ++d) {
        unsigned code = pos->patterns[id][d];
        AiAxisRating *rating = &ai_axis_ratings[code];
        if (!rating->ready) ai_rate_axis(rating, code);
        overline |= rating->ready & AI_AXIS_OVERLINE;
        black_fours += rating->black_fours;
        black_threes += rating->black_threes;
        learned += rating->coached[player - 1];
        own.total += rating->bonus[player];
        ai_extend_plan(&own, rating->strength[player], 0);
        ai_extend_plan(&other, rating->strength[3 - player], 1);
        for (int color = BLACK; color <= WHITE; ++color) {
            score[color] += rating->score[color];
            winning[color] |= rating->winning[color];
            next_wins[color] += rating->next_wins[color];
            threes[color] += rating->open_three[color];
        }
    }
    move.row = row;
    move.col = col;
    move.wins = winning[player];
    move.blocks = winning[3 - player];
    int gain = score[player] + BOARD_SIZE - abs(row - centre) - abs(col - centre);
    move.priority = 2 * gain + score[3 - player];

    if (!next_wins[player] && !next_wins[3 - player] && !move.wins && !move.blocks) {
        int bonus = learned / 2;
        if (bonus > 380) bonus = 380;
        if (bonus < -380) bonus = -380;
        move.priority += bonus;
    }

    move.known_legal =
        player == BLACK && (winning[BLACK] || (!overline && black_fours < 2 && black_threes < 2));

    if (next_wins[player]) move.priority += 6000;
    if (next_wins[player] >= 2) move.priority += 180000;
    if (next_wins[3 - player] >= 2) move.priority += 140000;

    move.priority += 650 * threes[player] + 750 * threes[3 - player];
    if (threes[player] >= 2 || (next_wins[player] && threes[player])) move.priority += 5500;
    if (threes[3 - player] >= 2 || (next_wins[3 - player] && threes[3 - player])) move.priority += 6500;

    if (move.priority < 100000) move.priority = move.priority / 10 + ai_plan_score(own, other);
    if (move.blocks) move.priority += AI_MATE;
    if (move.wins) move.priority += AI_INFINITY;
    move.setup_rank = 1000 * threes[player] + score[player];
    return move;
}

static void ai_extend_plan(AiPlan *plan, int grade, int opponent)
{
    static const int16_t points[2][10] = {{-328, -248, -240, -163, -230, -213, -142, 397, 289, 877},
                                          {-257, -176, -226, -131, -131, 44, 110, 49, 66, 652}};
    plan->total += points[opponent][grade];
    if (grade > plan->best) {
        plan->next = plan->best;
        plan->best = grade;
    } else if (grade > plan->next)
        plan->next = grade;
}

static int ai_plan_score(AiPlan own, AiPlan other)
{
    static const int16_t attack[10][10] = {{-273, 0, 0, 0, 0, 0, 0, 0, 0, 0},
                                           {-126, -111, 0, 0, 0, 0, 0, 0, 0, 0},
                                           {-159, -94, -52, 0, 0, 0, 0, 0, 0, 0},
                                           {-106, -86, -52, 27, 0, 0, 0, 0, 0, 0},
                                           {34, 29, 22, 78, 148, 0, 0, 0, 0, 0},
                                           {-31, 30, 22, 42, 96, 99, 0, 0, 0, 0},
                                           {3, -13, 3, 9, 5, -5, 0, 0, 0, 0},
                                           {-107, -36, 96, 134, 144, -32, -5, -48, 0, 0},
                                           {89, 106, 201, 177, 152, 3, -13, -270, -275, 0},
                                           {-120, -95, -67, -16, -40, 48, -16, 289, 159, 0}};
    static const int16_t guard[10][10] = {{-33, 0, 0, 0, 0, 0, 0, 0, 0, 0},
                                          {1, -74, 0, 0, 0, 0, 0, 0, 0, 0},
                                          {-23, -65, -54, 0, 0, 0, 0, 0, 0, 0},
                                          {-51, -98, -72, -120, 0, 0, 0, 0, 0, 0},
                                          {42, -70, -44, -106, -109, 0, 0, 0, 0, 0},
                                          {42, 1, -9, 32, -46, 1, 0, 0, 0, 0},
                                          {34, 7, -3, -11, -15, 20, 0, 0, 0, 0},
                                          {24, -13, 43, 18, 17, 67, 6, -13, 0, 0},
                                          {111, 78, 105, 108, 136, 95, -4, -122, -200, 0},
                                          {38, 85, 148, 133, 163, 17, -8, 99, -40, -268}};
    static const int16_t both[10][10] = {{-278, -256, -270, -312, -102, -44, 11, 114, 326, 539},
                                         {-290, -187, -141, -210, -140, -58, -1, 90, 303, 398},
                                         {-234, -101, -156, -181, -130, -17, -1, 71, 191, 254},
                                         {-149, -119, -85, -145, -51, 2, 5, 35, 155, 135},
                                         {76, 19, 10, 21, 64, 1, 6, 78, 81, -45},
                                         {118, 73, 28, 12, -32, 16, 19, 38, -20, 5},
                                         {0, 2, -4, 12, 8, 2, 0, 2, 9, -29},
                                         {198, 172, 126, 143, 16, 46, 2, -96, -203, -256},
                                         {240, 175, 154, 208, 89, 44, 5, -62, -231, -452},
                                         {287, 151, 196, 111, -10, 29, -14, -121, -305, -183}};
    return own.total + other.total + both[own.best][other.best] + attack[own.best][own.next] +
           guard[other.best][other.next];
}

/* 14  试走、判禁与超时备用手
 * 试走只修改棋子和步数，返回前原样撤回。有禁手可能的黑棋交给正式裁判复核。 */

static int ai_first_legal(Board *board, int player, const AiMove moves[], int count, int *row, int *col)
{
    for (int i = 0; i < count; ++i) {
        AiMove move = moves[i];
        ai_put(board, move, player);
        int legal = ai_allowed(board, move, player);
        ai_undo(board, move);
        if (!legal) continue;
        *row = move.row;
        *col = move.col;
        return 1;
    }
    return 0;
}

static int ai_fallback(Board *board, int player, int *row, int *col)
{
    for (int id = 0; id < AI_CELLS; ++id) {
        if (ai_piece(board, id) != EMPTY) continue;
        AiMove move = ai_square(id);
        if (ai_first_legal(board, player, &move, 1, row, col)) return 1;
    }
    return 0;
}

static int ai_allowed(Board *board, AiMove move, int player)
{
    RuleResult result;
    if (player == WHITE || move.known_legal || ai_simple_black(board, move)) return 1;
    result = rule_judge(board, move.row, move.col);
    return result != RULE_OVERLINE && result != RULE_DOUBLE_FOUR && result != RULE_DOUBLE_THREE;
}

static int ai_simple_black(const Board *board, AiMove move)
{
    int id = move.row * BOARD_SIZE + move.col;
    int threes = 0, fours = 0;
    if (!ai_axes_ready) return 0;
    for (int d = 0; d < 4; ++d) {
        AiAxisRating *axis = ai_read_axis(board, id, d);
        if (axis->ready & AI_AXIS_OVERLINE) return 0;
        threes += axis->black_threes;
        fours += axis->black_fours;
        if (threes >= 2 || fours >= 2) return 0;
    }
    return 1;
}

static AiAxisRating *ai_read_axis(const Board *board, int id, int d)
{
    unsigned code = 0;
    for (int k = 0; k < 10; ++k) {
        int at = ai_axis_cells[id][d][k];
        int value = at == AI_CELLS ? WALL : board->cells[at / BOARD_SIZE][at % BOARD_SIZE];
        code = (code << 2) | (unsigned)value;
    }
    AiAxisRating *axis = &ai_axis_ratings[code];
    if (!axis->ready) ai_rate_axis(axis, code);
    return axis;
}

static void ai_put(Board *board, AiMove move, int player)
{
    board->cells[move.row][move.col] = player;
    ++board->move_count;
}

static void ai_undo(Board *board, AiMove move)
{
    board->cells[move.row][move.col] = EMPTY;
    --board->move_count;
}

static AiMove ai_square(int id)
{
    AiMove m = {0};
    m.row = id / BOARD_SIZE;
    m.col = id % BOARD_SIZE;
    return m;
}

static int ai_piece(const Board *b, int id)
{
    return id < 0 ? WALL : b->cells[id / BOARD_SIZE][id % BOARD_SIZE];
}

static int ai_index(int r, int c)
{
    return board_inside(r, c) ? r * BOARD_SIZE + c : -1;
}

/* 15  增量更新
 * 落子和撤销时只更新相关的五格线段、邻近空点和盘面编号。单查冲四时可以省去普通棋形评分。 */

typedef struct {
    unsigned char color, hole, other;
    int score, defence;
} AiWinPattern;
static AiWinPattern ai_win_pattern[1 << 14];
#define AI_CONTACT_SIZE (21 * 32)
static int16_t ai_joint_score[3][AI_CONTACT_SIZE];

static void ai_update_neighbours(AiPosition *pos, int row, int col, int change);
static void ai_change_win(AiPosition *pos, int window, int code, int change);
static void ai_update_contacts(AiPosition *pos, int window, int code, int sign);
static void ai_change_axes(AiPosition *pos, AiMove move, int color, int add);
static void ai_change_partner(AiPosition *pos, int color, int a, int b, int change);

static void ai_init_position(AiPosition *pos, const Board *board)
{
    memset(pos, 0, sizeof *pos);
    for (int id = 0; id < AI_CELLS; ++id) {
        int piece = ai_piece(board, id);
        pos->hash ^= ai_zobrist[piece][id];
        if (piece != EMPTY) {
            int row = id / BOARD_SIZE, col = id % BOARD_SIZE, center = BOARD_SIZE / 2;
            ai_update_neighbours(pos, row, col, 1);
            int value = BOARD_SIZE - abs(row - center) - abs(col - center);
            pos->score += piece == BLACK ? value : -value;
        }
        for (int d = 0; d < 4; ++d) {
            unsigned code = 0;
            for (int k = 0; k < 10; ++k) {
                int cell = ai_axis_cells[id][d][k];
                int value = cell == AI_CELLS ? WALL : ai_piece(board, cell);
                code = (code << 2) | (unsigned)value;
            }
            pos->patterns[id][d] = code;
        }
    }
    for (int i = 0; i < ai_window_count; ++i) {
        const AiWindow *w = &ai_windows[i];
        int code = ai_piece(board, w->before) << 10;
        code |= ai_piece(board, w->after) << 12;
        for (int k = 0; k < 5; ++k) code |= ai_piece(board, w->cells[k]) << (2 * k);
        pos->code[i] = (uint16_t)code;
        ai_change_win(pos, i, code, 1);
        if (ai_contact[code].color) ai_update_contacts(pos, i, code, 1);
        pos->score += ai_win_pattern[code].score;
        pos->line_score += ai_win_pattern[code].defence;
    }
}

static void ai_flip_position(AiPosition *pos, AiMove move, int color, int add)
{
    ai_flip_windows(pos, move, color, add, 1);
    pos->hash ^= ai_zobrist[color][move.row * BOARD_SIZE + move.col];
    ai_change_axes(pos, move, color, add);
}

static void ai_flip_child(AiPosition *pos, AiMove move, int color, int add, int parent_depth)
{
    int forks = pos->forks[color];
    ai_flip_windows(pos, move, color, add, 1);
    pos->hash ^= ai_zobrist[color][move.row * BOARD_SIZE + move.col];
    if (add > 0) forks = pos->forks[color];
    if (parent_depth > 1 || (parent_depth == 1 && forks)) ai_change_axes(pos, move, color, add);
}

static void ai_flip_windows(AiPosition *pos, AiMove move, int color, int add, int score)
{
    int id = move.row * BOARD_SIZE + move.col;
    int center = BOARD_SIZE / 2;
    int value = BOARD_SIZE - abs(move.row - center) - abs(move.col - center);
    if (score) pos->score += add * (color == BLACK ? value : -value);
    for (int i = 0; i < ai_link_count[id]; ++i) {
        AiWindowLink link = ai_links[id][i];
        int before = pos->code[link.window];
        int after = before ^ (color << link.bit);
        if (ai_win_pattern[before].color) ai_change_win(pos, link.window, before, -1);
        if (ai_win_pattern[after].color) ai_change_win(pos, link.window, after, 1);
        if (score) {
            if (ai_contact[before].color) ai_update_contacts(pos, link.window, before, -1);
            if (ai_contact[after].color) ai_update_contacts(pos, link.window, after, 1);
            pos->score += ai_win_pattern[after].score - ai_win_pattern[before].score;
            pos->line_score += ai_win_pattern[after].defence - ai_win_pattern[before].defence;
        }
        pos->code[link.window] = (uint16_t)after;
    }
}

static void ai_change_axes(AiPosition *pos, AiMove move, int color, int add)
{
    int id = move.row * BOARD_SIZE + move.col;
    ai_update_neighbours(pos, move.row, move.col, add);
    for (int d = 0; d < 4; ++d) {
        for (int k = 0; k < 10; ++k) {
            int other = ai_axis_cells[id][d][k];
            if (other != AI_CELLS) pos->patterns[other][d] ^= (unsigned)color << (2 * k);
        }
    }
}

static void ai_update_neighbours(AiPosition *pos, int row, int col, int change)
{
    int r, c;
    for (r = row - 2; r <= row + 2; ++r) {
        if (r < 0 || r >= BOARD_SIZE) continue;
        for (c = col - 2; c <= col + 2; ++c) {
            if (c >= 0 && c < BOARD_SIZE) pos->neighbours[r * BOARD_SIZE + c] += change;
        }
    }
}

static void ai_change_win(AiPosition *pos, int window, int code, int change)
{
    AiWinPattern pattern = ai_win_pattern[code];
    if (!pattern.color) return;
    int color = pattern.color, id = ai_windows[window].cells[pattern.hole];
    if (pattern.other < 5) {
        int other = ai_windows[window].cells[pattern.other];
        ai_change_partner(pos, color, id, other, change);
        ai_change_partner(pos, color, other, id, change);
        return;
    }
    unsigned char *count = &pos->wins[color][id];
    if (!*count) {
        ++pos->distinct[color];
        pos->win_points[color][id / 64] |= UINT64_C(1) << (id % 64);
    }
    *count = (unsigned char)(*count + change);
    if (!*count) {
        --pos->distinct[color];
        pos->win_points[color][id / 64] &= ~(UINT64_C(1) << (id % 64));
    }
}

static void ai_change_partner(AiPosition *pos, int color, int a, int b, int change)
{
    unsigned char *count = &pos->pairs[color][a][b];
    unsigned char *partners = &pos->partners[color][a];
    if (change > 0) {
        if ((*count)++ != 0) return;
        pos->partner_xor[color][a] ^= (unsigned char)b;
        ++*partners;
        if (*partners == 1) pos->attack_points[color][a / 64] |= UINT64_C(1) << (a % 64);
        if (*partners == 2) ++pos->forks[color];
    } else {
        if (--*count != 0) return;
        pos->partner_xor[color][a] ^= (unsigned char)b;
        --*partners;
        if (*partners == 0) pos->attack_points[color][a / 64] &= ~(UINT64_C(1) << (a % 64));
        if (*partners == 1) --pos->forks[color];
    }
}

static void ai_update_contacts(AiPosition *pos, int window, int code, int sign)
{
    const AiContact *line = &ai_contact[code];
    int color = line->color;
    for (int j = 0; j < line->count; ++j) {
        int id = ai_windows[window].cells[line->holes[j]];
        int before = pos->contact[color][id];
        int after = before + sign * line->amount;
        pos->contact[color][id] = (uint16_t)after;
        pos->line_score += ai_joint_score[color][after] - ai_joint_score[color][before];
    }
}

/* 16  棋形评分表
 * 预先为五格线段和两端的棋子编码。查表时区分黑棋恰好五连和长连，并分别计算攻守分。 */

static const int ai_weight[6] = {0, 2, 14, 105, 1800, 20000};
static int16_t ai_coached_score[1 << 14];

static int ai_three_windows(const int line[], int color);
static int ai_learned_gain(int code, int shift, int player);
static void ai_priority_window(AiAxisRating *rating, int code, int color, int offset);

static void ai_rate_axis(AiAxisRating *rating, unsigned code)
{
    int line[11], i, first, colour;
    int count[4] = {0};
    int ways[3][5] = {{0}};
    unsigned seen[3] = {0};
    rating->ready = 1;
    line[5] = EMPTY;
    for (i = 10; i >= 0; --i) {
        if (i == 5) continue;
        line[i] = code & 3;
        code >>= 2;
    }

    for (colour = BLACK; colour <= WHITE; ++colour) {
        int length = 1;
        for (i = 4; i >= 0 && line[i] == colour; --i) ++length;
        for (i = 6; i <= 10 && line[i] == colour; ++i) ++length;
        if (length == 5 || (length > 5 && colour == WHITE)) rating->winning[colour] = 1;
        int threes = ai_three_windows(line, colour);
        rating->open_three[colour] = threes > 0;
        if (colour == BLACK) {
            if (length > 5) rating->ready |= AI_AXIS_OVERLINE;
            rating->black_threes = (unsigned char)threes;
        }
    }
    for (i = 1; i <= 5; ++i) ++count[line[i]];
    for (first = 1; first <= 5; ++first) {
        if (!count[WALL]) {
            int local = line[first - 1] << 10 | line[first + 5] << 12;
            for (int j = 0; j < 5; ++j) local |= line[first + j] << (2 * j);
            for (colour = BLACK; colour <= WHITE; ++colour) {
                rating->coached[colour - 1] += ai_learned_gain(local, 2 * (5 - first), colour);
                int own = count[colour], enemy = count[3 - colour];
                if (enemy == 0)
                    rating->score[colour] += ai_weight[own + 1] - ai_weight[own];
                else if (own == 0)
                    rating->score[colour] += ai_weight[enemy];
                if (!enemy && own >= 1 && own <= 3 &&
                    (colour == WHITE || (line[first - 1] != BLACK && line[first + 5] != BLACK))) {
                    ++ways[colour][own];
                    ai_priority_window(rating, local, colour, 5 - first);
                }
                if (enemy || own != 3) continue;
                if (colour == BLACK && (line[first - 1] == BLACK || line[first + 5] == BLACK)) continue;
                if (colour == BLACK) ++rating->black_fours;
                for (int j = first; j < first + 5; ++j) {
                    if (j == 5 || line[j] != EMPTY || (seen[colour] & (1u << j))) continue;
                    seen[colour] |= 1u << j;
                    ++rating->next_wins[colour];
                }
            }
        }
        --count[line[first]];
        ++count[line[first + 5]];
    }

    for (colour = BLACK; colour <= WHITE; ++colour) {
        int type = ways[colour][1];
        if (ways[colour][2]) type = ways[colour][2] == 1 ? 5 : 6;
        if (rating->open_three[colour]) type = ways[colour][2] >= 3 ? 8 : 7;
        if (rating->next_wins[colour]) type = 9;
        rating->strength[colour] = (unsigned char)type;
    }
}

static void ai_priority_window(AiAxisRating *rating, int code, int color, int offset)
{
    static const int16_t connect[4][32] = {
        {0, 0,   0,   -48, 0,   -23, -2, 331, 0,   -44, 17,  361, -2,  92,  77,  246,
         0, -45, -44, 98,  -23, -23, 92, 123, -48, 98,  361, 51,  331, 123, 246, 0},
        {0, 0,  0, 121, 0,   125, 2,   274, 0,   106, -8,  137, -107, 155, 143, 0,
         0, 59, 1, 216, -28, 168, 296, 149, -86, 262, 355, -77, 307,  -95, 105, 0},
        {0, 0,  0,   -86, 0,   -28, -107, 307, 0,   1,   -8,  355, 2,   296, 143, 105,
         0, 59, 106, 262, 125, 168, 155,  -95, 121, 216, 137, -77, 274, 149, 0,   0},
        {0, 0,   0,  151, 0,   169, -59, 287, 0,   59,  -191, 119,  -59, 18, -30, -63,
         0, -42, 59, 278, 169, 175, 18,  49,  151, 278, 119,  -240, 287, 49, -63, 0}};
    static const int16_t block[4][32] = {
        {0, 0,   0,    -97, 0,    -108, -30, -180, 0,   -107, -63,  -135, -30,  -59,  118,  -127,
         0, -27, -107, -45, -108, -7,   -59, -179, -97, -45,  -135, 0,    -180, -179, -127, 0},
        {0, 0, 0,   20,  0,   -25, -32,  174,  0,   15,  16,  68, -63,  104,  0,  524,
         0, 3, -17, -43, -60, -81, -102, -105, -72, -45, -81, 45, -107, -135, 43, 0},
        {0, 0, 0,  -72, 0,   -60, -63, -107, 0,  -17, 16, -81, -32, -102, 0,   43,
         0, 3, 15, -45, -25, -81, 104, -135, 20, -43, 68, 45,  174, -105, 524, 0},
        {0, 0,  0,  85, 0,  37,  -46, 258, 0,  58, -51, 97,  -46, 146, -43, 631,
         0, 28, 58, -5, 37, -96, 146, 176, 85, -5, 97,  318, 258, 176, 631, 0}};
    int mask = 1 << offset;
    for (int k = 0; k < 5; ++k)
        if (((code >> (k * 2)) & 3) == color) mask |= 1 << k;
    int ends = (((code >> 10) & 3) == EMPTY) + 2 * (((code >> 12) & 3) == EMPTY);
    rating->bonus[color] += connect[ends][mask];
    rating->bonus[3 - color] += block[ends][mask];
}

static int ai_three_windows(const int line[], int color)
{
    int windows = 0;
    for (int start = 2; start <= 5; ++start) {
        if (line[start - 1] || line[start + 4]) continue;
        if (color == BLACK && (line[start - 2] == BLACK || line[start + 5] == BLACK)) continue;
        int stones = 1, holes = 0;
        for (int k = start; k < start + 4; ++k) {
            if (k == 5) continue;
            if (line[k] == color) ++stones;
            if (line[k] == EMPTY) ++holes;
        }
        if (stones == 3 && holes == 1) ++windows;
    }
    return windows;
}

static int ai_order_points(int code, int stones)
{
    if (stones == 1) return 8;
    int first = 0, last = 4;
    while (!(code & (3 << (2 * first)))) ++first;
    while (!(code & (3 << (2 * last)))) --last;
    int span = last - first + 1;
    int open = (first > 0 || ((code >> 10) & 3) == EMPTY) && (last < 4 || ((code >> 12) & 3) == EMPTY);
    if (stones == 2) {
        if (!open || span > 3) return 27;
        if (span == 2) return 70;
        return 50;
    }
    if (stones == 3) {
        if (open && span <= 4) return 303;
        return 101;
    }
    if (open && span == 4) return 2800;
    return 1300;
}

static int ai_learned_gain(int code, int shift, int player)
{
    int after = code | (player << shift);
    int delta = ai_coached_score[after] - ai_coached_score[code];
    return player == BLACK ? delta : -delta;
}

static int ai_line_points(int code, int color)
{
    static const int16_t black_strength[4][32] = {
        {0,  -3, -20, 81,  -81, 88,  111, 198, -20, 90,  241, 367, 111, 211, 368, 0,
         -3, -5, 90,  262, 88,  201, 211, 0,   81,  262, 367, 0,   198, 0,   0,   0},
        {0,  8,   -16, 8,   -46, 222, 92,  312, -20, 138, 15,  279, 105, 263, 299, 0,
         -5, 147, 88,  366, 89,  292, 404, 0,   108, 394, 366, 0,   290, 0,   0,   0},
        {0, -5,  -20, 108, -46, 89,  105, 290, -16, 88,  15,  366, 92,  404, 299, 0,
         8, 147, 138, 394, 222, 292, 263, 0,   8,   366, 279, 0,   312, 0,   0,   0},
        {0,  40, -4, 28,  -26, 147, 73,  263, -4, 52,  -159, 223, 73,  250, 379, 0,
         40, 86, 52, 258, 147, 11,  250, 0,   28, 258, 223,  0,   263, 0,   0,   0},
    };
    static const int16_t white_strength[4][32] = {
        {0,  27, 29, 120, 6,   190, 277, 235, 29,  61,  209, 407, 277, 286, 635, 0,
         27, 46, 61, 314, 190, 447, 286, 0,   120, 314, 407, 0,   235, 0,   0,   0},
        {0,  -8, -9,  78,  -17, 99,  152, 293, 11, 49,  105, 244, 66,  341, 274, 0,
         25, 51, 112, 126, 99,  211, 266, 0,   67, 423, 411, 0,   345, 0,   0,   0},
        {0,  25, 11, 67,  -17, 99,  66,  345, -9, 112, 105, 411, 152, 266, 274, 0,
         -8, 51, 49, 423, 99,  211, 341, 0,   78, 126, 244, 0,   293, 0,   0,   0},
        {0,  17, -4,  53,   8,  79,   65, 218, -4, 112,  63,  115, 65,  20, 275, 0,
         17, 92, 112, -296, 79, -458, 20, 0,   53, -296, 115, 0,   218, 0,  0,   0},
    };
    int mask = 0;
    for (int k = 0; k < 5; ++k)
        if (((code >> (k * 2)) & 3) == color) mask |= 1 << k;
    int ends = (((code >> 10) & 3) == EMPTY) + 2 * (((code >> 12) & 3) == EMPTY);
    return (color == BLACK ? black_strength : white_strength)[ends][mask];
}

/* 17  初始化
 * 建立四个方向的格子索引、五格线段、相邻关系和局面哈希表。重复调用会跳过已做好的工作。 */

static const int ai_axes[4][2] = {{0, 1}, {1, 0}, {1, 1}, {1, -1}};
static int ai_cache_ready;

static void ai_link_window(int id, int window, int bit);
static void ai_prepare_contacts(void);
static uint64_t ai_random_key(uint64_t *state);

static void ai_prepare_windows(void)
{
    if (ai_window_count) return;
    for (int r = 0; r < BOARD_SIZE; ++r)
        for (int c = 0; c < BOARD_SIZE; ++c)
            for (int d = 0; d < 4; ++d) {
                int dr = ai_axes[d][0], dc = ai_axes[d][1];
                if (ai_index(r + 4 * dr, c + 4 * dc) < 0) continue;
                int index = ai_window_count++;
                AiWindow *w = &ai_windows[index];
                for (int k = 0; k < 5; ++k) {
                    w->cells[k] = ai_index(r + k * dr, c + k * dc);
                    ai_link_window(w->cells[k], index, 2 * k);
                }
                w->before = ai_index(r - dr, c - dc);
                w->after = ai_index(r + 5 * dr, c + 5 * dc);
                ai_link_window(w->before, index, 10);
                ai_link_window(w->after, index, 12);
            }
}

static void ai_link_window(int id, int window, int bit)
{
    if (id < 0) return;
    ai_links[id][ai_link_count[id]++] = (AiWindowLink){window, bit};
}

static void ai_prepare_axes(void)
{
    if (ai_axes_ready) return;
    ai_axes_ready = 1;
    for (int id = 0; id < AI_CELLS; ++id) {
        int row = id / BOARD_SIZE, col = id % BOARD_SIZE;
        for (int d = 0; d < 4; ++d) {
            int i = 0;
            for (int offset = -5; offset <= 5; ++offset) {
                if (!offset) continue;
                int r = row + offset * ai_axes[d][0];
                int c = col + offset * ai_axes[d][1];
                ai_axis_cells[id][d][i++] = board_inside(r, c) ? r * BOARD_SIZE + c : AI_CELLS;
            }
        }
    }
}

static void ai_prepare_cache(void)
{
    if (ai_cache_ready) return;
    ai_cache_ready = 1;
    ai_prepare_contacts();
    uint64_t state = 2026;
    for (int color = BLACK; color <= WHITE; ++color)
        for (int id = 0; id < AI_CELLS; ++id) ai_zobrist[color][id] = ai_random_key(&state);

    for (int code = 0; code < (1 << 14); ++code) {
        int count[4] = {0}, hole = 0, other = 5;
        for (int k = 0; k < 5; ++k) {
            int piece = (code >> (2 * k)) & 3;
            if (!piece) {
                if (count[EMPTY])
                    other = k;
                else
                    hole = k;
            }
            ++count[piece];
        }
        int left = (code >> 10) & 3, right = (code >> 12) & 3;
        int last = (code >> 8) & 3;
        AiWinPattern *rating = &ai_win_pattern[code];
        for (int color = BLACK; color <= WHITE; ++color) {
            int stones = count[color];
            if (stones + count[EMPTY] != 5 || !stones || stones > 4) continue;
            if (color == BLACK && (left == BLACK || right == BLACK)) continue;
            int order = ai_order_points(code, stones);
            int learned = stones == 4 ? order : ai_line_points(code, color);
            rating->defence = color == BLACK ? learned : -learned;
            ai_coached_score[code] = (int16_t)(color == BLACK ? order : -order);
            int value = ai_weight[stones];

            if (stones == 3 && left == EMPTY && last == EMPTY) value += 370;
            if (stones == 2 && left == EMPTY && last == EMPTY) value += 14;
            rating->score = color == BLACK ? value : -value;
            if (stones == 2 || stones == 3) {
                AiContact *line = &ai_contact[code];
                line->color = (unsigned char)color;
                line->amount = stones == 2 ? 1 : 32;
                for (int j = 0; j < 5; ++j)
                    if (((code >> (2 * j)) & 3) == EMPTY) line->holes[line->count++] = (unsigned char)j;
            }
            if (stones >= 3) {
                rating->color = (unsigned char)color;
                rating->hole = (unsigned char)hole;
                rating->other = (unsigned char)other;
            }
        }
    }
}

static void ai_prepare_contacts(void)
{
    static const int16_t black[4][9] = {{0, -15, 39, 79, 115, -55, -202, -113, -218},
                                        {29, 133, 414, 469, 286, -28, 8, -23, 0},
                                        {-139, -62, -66, -166, -72, -35, -81, 0, 0},
                                        {-235, -51, -112, 21, -41, 0, 0, 0, 0}};
    static const int16_t white[4][9] = {{0, -4, 10, -17, -37, -116, -133, -203, -95},
                                        {78, -54, 150, 311, 441, 307, 274, 15, 39},
                                        {4, -70, -43, -16, -94, -89, 43, -10, 22},
                                        {-59, -342, -282, -233, 14, -32, 0, 0, 0}};
    for (int k = 0; k < AI_CONTACT_SIZE; ++k) {
        int threes = k / 32, twos = k % 32;
        if (threes > 3) threes = 3;
        if (twos > 8) twos = 8;
        ai_joint_score[BLACK][k] = black[threes][twos];
        ai_joint_score[WHITE][k] = -white[threes][twos];
    }
}

static uint64_t ai_random_key(uint64_t *state)
{
    uint64_t x = (*state += UINT64_C(0x9e3779b97f4a7c15));
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

/* 18  提取对练特征
 * 56 个输入依次描述双方棋形、局面、试走变化，以及必要的堵五之后双方还剩多少进攻机会。 */

static void ai_followup(AiPosition *pos, AiMove move, int player, int x[56]);

static void ai_move_features(AiPosition *pos, AiMove move, int player, int stones, int x[56])
{
    int id = move.row * BOARD_SIZE + move.col;
    x[20] = move.priority;
    x[21] = stones;
    x[22] = player;
    x[23] = pos->forks[3 - player];
    x[24] = abs(move.row - 7) + abs(move.col - 7);
    x[25] = player == BLACK ? pos->line_score : -pos->line_score;
    for (int k = 0; k < 2; ++k) {
        int color = k ? 3 - player : player;
        int a = 26 + k * 7;
        for (int d = 0; d < 4; ++d) {
            unsigned code = pos->patterns[id][d];
            AiAxisRating *line = &ai_axis_ratings[code];
            if (!line->ready) ai_rate_axis(line, code);
            ++x[10 * k + line->strength[color]];
            x[a] += line->bonus[color];
            for (int j = 1; j <= 2; ++j) {
                x[a + j] += ((code >> (2 * (5 - j))) & 3u) == (unsigned)color;
                x[a + j] += ((code >> (2 * (4 + j))) & 3u) == (unsigned)color;
            }
        }
        x[a + 3] = pos->contact[color][id] & 31;
        x[a + 4] = (pos->contact[color][id] >> 5) & 31;

        if (pos->partners[color][id] == 1) {
            int reply = pos->partner_xor[color][id];
            x[a + 5] = (int)pos->contact[3 - color][reply] & 1023;
        }
        int before = pos->line_score;
        ai_flip_windows(pos, move, color, 1, 1);
        int delta = pos->line_score - before;
        ai_flip_windows(pos, move, color, -1, 1);
        x[a + 6] = color == BLACK ? delta : -delta;
    }
    ai_followup(pos, move, player, x);
}

static void ai_followup(AiPosition *pos, AiMove move, int player, int x[56])
{
    int other = 3 - player;
    AiMove reply = {0};
    ai_flip_position(pos, move, player, 1);
    int forced = pos->distinct[player] == 1;
    if (forced) {
        reply = ai_square(ai_only_win(pos, player));
        ai_flip_position(pos, reply, other, 1);
    }
    x[40] = forced;
    x[41] = pos->distinct[other];
    x[42] = (player == BLACK ? 1 : -1) * pos->line_score;
    x[43] = pos->forks[player] - pos->forks[other];

    for (int k = 0; k < 2; ++k) {
        int color = k ? other : player;
        int *a = &x[44 + 6 * k];
        for (int id = 0; id < AI_CELLS; ++id) {
            if (!pos->contact[color][id]) continue;
            int threes = 0, power = 0;
            for (int d = 0; d < 4; ++d) {
                unsigned code = pos->patterns[id][d];
                AiAxisRating *line = &ai_axis_ratings[code];
                if (!line->ready) ai_rate_axis(line, code);
                threes += line->open_three[color];
                power += line->bonus[color];
            }
            int four = pos->partners[color][id] > 0;
            a[0] += four;
            a[1] += threes > 0;
            a[2] += four && threes;
            a[3] += threes >= 2;
            if (power > a[4]) {
                a[5] = a[4];
                a[4] = power;
            } else if (power > a[5])
                a[5] = power;
        }
    }
    if (forced) ai_flip_position(pos, reply, other, -1);
    ai_flip_position(pos, move, player, -1);
}

/* 19  排序模型与参数
 * 20 个单元分别计算加权和，负值取零，再按正负两组相加减。输出仅供候选排序与防守建议使用。 */

static int ai_move_order(const int x[56])
{
    static const int scale[56] = {1,    1, 1, 1,  1,   1,   1,   1,   1, 1, 1,  1,    1,   1,
                                  1,    1, 1, 1,  1,   1,   900, 30,  1, 1, 6,  1700, 400, 2,
                                  2,    4, 1, 30, 700, 400, 2,   2,   4, 1, 30, 700,  1,   1,
                                  1700, 1, 4, 3,  1,   1,   300, 300, 4, 3, 1,  1,    300, 300};
    static const float centre[56] = {0, 0, 0, 0, 0, 0, 0, 0,    0,  0,    0,    0, 0,
                                     0, 0, 0, 0, 0, 0, 0, -650, 20, 1.5f, 0.5f, 4, 0};
    static const int16_t weight[20][57] = {
        {126, 630, 134, 304, -20, -177, 705, 770, 329, -956, 269, -697, -646, -120,
         566, -66, 178, 583, 1078, 950, 1159, -37, -1686, -2376, 3200, 315, -498, 151,
         -528, -256, -1006, 104, 1222, -174, 249, 1221, 1447, -617, -51, -2708, -62, 929,
         736, 1703, 847, -1073, -301, 248, -57, -49, -427, 1502, 359, 3719, -924, 167,
         239},
        {249, -109, 212, -65, 141, 139, 258, 627, -380, -170, 292, 454, 306, -212,
         179, -29, -238, -1665, 164, -266, 208, -391, 1956, 995, -348, -932, 712, 646,
         1097, 17, 344, 193, 542, -892, 445, -1900, -1501, 599, -412, 901, 887, 2,
         -112, -187, -469, -8, -356, 511, -1078, -500, -210, 730, -547, 290, -1156, 189,
         -492},
        {264, 122, 434, -183, 142, -186, -32, -3, -35, 99, 378, 81, -28, 62,
         243, 315, 27, 263, 137, 427, -109, 21, 1037, 560, 353, 288, -589, 261,
         -13, 24, -478, 570, -69, -93, -129, -16, -108, 400, -16, 262, -11, 495,
         -418, 246, 311, 849, -123, -37, 49, 158, 188, 18, 182, -649, -106, -231,
         -105},
        {1636, 428, 214, 658, 1206, 1448, 739, 1413, -4906, -1667, 745, 486, 231, 484,
         308, 569, 1089, 570, 1329, 774, 2517, -448, -1268, -2709, -3364, -2087, 1699, -235,
         -776, -665, -1671, 154, 2144, 278, -176, -397, -53, 350, -116, 1094, -735, -299,
         1033, -565, -1692, 1070, 625, -611, -138, -416, 243, -2231, -1177, 681, -6041, -783,
         -511},
        {262, 340, 419, 297, 401, 553, -1435, 1299, -1279, -813, -2409, 102, 360, 635,
         481, 442, 983, 678, -271, -718, -1316, -286, -1586, -2480, -2218, -393, 1312, 1211,
         712, 927, -924, -3556, -1297, -1350, -101, -3153, -1835, -547, 906, 863, 72, -3284,
         -7265, 1481, -454, 824, 499, -1716, -1155, -266, 57, -2035, -1431, 6582, -5488, 256,
         23},
        {-19, -377, -498, -469, 431, 1381, 118, 555, 1234, 1430, -3659, -201, -667, 219,
         -283, 941, -141, -424, 496, -2375, -3568, -1284, 1966, 952, 1643, 812, 208, -1518,
         -2733, -630, 1385, -3268, -3882, -782, -131, 348, 767, 136, -3673, -5075, 2518, -3662,
         -1766, 304, -2474, -2573, -1137, -320, 363, 54, -596, 1089, 200, -41, 1375, 913,
         9},
        {730, -101, 503, 386, 81, -41, 116, -577, -247, -285, 1334, -514, -67, 270,
         205, 801, -19, -110, 582, 737, 156, -426, 580, 1431, 2159, 823, -465, -51,
         -146, -30, -1011, 1127, -506, -739, -75, -223, -905, 384, -349, 128, 657, 1926,
         -1138, 1145, 732, 4004, 224, 338, -618, 626, 703, -416, 235, -1195, -685, -163,
         643},
        {729, 509, 120, -125, 208, 242, -227, 197, -581, 952, 1435, 484, 481, 170,
         461, 504, 543, 186, 555, 319, -1961, 293, 143, 2574, -2853, 550, -4062, 1198,
         -1591, -1285, -1068, 653, -1967, 14, -34, 238, -564, 862, -321, 653, 289, 1776,
         -2983, 891, -1164, 1426, -91, -569, -302, 173, -362, -925, -454, -871, 56, -103,
         120},
        {85, 525, 531, -267, -625, -908, 71, -2055, -1804, -503, -37, -271, 174, 437,
         11, 275, -105, -2645, 177, 78, -916, -213, 1547, -349, 142, 624, -2039, -52,
         -448, 21, -5, 142, -1122, 70, -164, -98, 127, 549, -452, -6975, 609, 363,
         -1727, 715, -639, -1645, 253, -814, 294, -247, -83, 1535, 66, -913, -1559, 283,
         -1017},
        {698, 273, 418, 119, 206, 335, -240, 373, 494, 215, 85, 390, 184, 230,
         516, 266, -32, -563, 257, -377, -390, -381, 2054, 3077, -529, -1577, -328, 87,
         -1481, -637, 70, -179, 773, 44, 304, 24, 397, -414, 600, -253, 721, -156,
         556, 429, 855, -126, 654, -375, 586, -37, 102, -863, -597, -5811, 508, -85,
         -325},
        {595, -403, -337, 43, 34, 317, -126, -1034, 364, -1025, 1964, 674, 600, 918,
         291, 307, 869, 1384, -264, 554, 208, 98, 1752, 1557, 2075, -348, -2309, 391,
         941, 595, -1573, 1572, -482, -438, -123, -1073, -375, 289, 166, -276, -46, 1606,
         -1697, 1072, 654, 1719, 418, -238, -290, -61, 481, -1937, -292, -1264, 281, -255,
         -327},
        {998, 826, 782, 163, -686, -645, 156, -1465, 134, 28, 492, 602, 983, 1228,
         729, 938, 881, 906, -644, -1769, -1640, -1132, -1177, -367, 1528, -566, 1833, -341,
         -452, -117, 1340, 1300, -2257, 141, -937, 5, 726, -1866, -686, -515, -897, 629,
         445, -661, -688, -2295, -323, -339, -531, -4, -16, 469, 71, 555, -1046, 540,
         -425},
        {189, 315, 241, 390, 307, 624, 1207, 643, -4705, -2907, -1682, -40, -567, -1158,
         -3004, -2532, 84, 869, 1421, 2720, 1546, -221, -1499, 355, 780, 4179, 485, -51,
         114, 507, -2676, -2646, -444, -901, -885, 434, 563, -943, 1467, -2482, -296, -2924,
         -731, -780, 2430, -1509, -150, -28, -52, -345, 52, -582, 6, 1689, 689, -161,
         246},
        {-303, -821, -859, -33, 988, 1470, 813, 59, -3317, -1470, -2630, 804, 982, 175,
         -1017, -788, -31, -2693, -883, -2190, -844, -520, 1277, -2880, -3433, 97, 1189, -451,
         490, 467, -2235, -2171, 578, -2446, 380, 562, 1439, 371, 728, -1072, -68, -3219,
         -116, -971, -339, -1989, -526, -6708, 180, -243, -480, 902, 984, -323, 1153, 215,
         713},
        {-131, 162, 748, -510, -722, -703, -502, -383, 1403, -687, -3593, 543, 687, 492,
         547, 262, 761, 1112, -562, -1209, -5444, -907, 1783, 2189, 2256, 1063, 1372, 1441,
         -784, -4, 345, -2608, 1127, -833, -487, 2078, 1166, -2649, -2846, -878, 431, -2811,
         1763, -734, 1876, -453, 27, 444, -275, 18, -319, -148, -587, 3020, -163, 336,
         -99},
        {0, -13, 6, -52, -29, -51, -29, -45, -37, -32, 8, -49, -21, -1,
         -38, -38, -21, 15, -54, 22, -14, 6, -14, -47, -36, -27, 40, 54,
         -6, -30, -39, -57, 42, -24, 10, 2, -38, -73, -4, -24, 22, 38,
         -11, -22, -42, -34, -15, -2, -14, -23, -57, -2, 14, -34, 29, 20,
         -34},
        {940, -172, -432, -242, 315, 436, -1247, -2353, 4299, 11052, -18902, 513, 119, 546,
         -241, 120, 565, 64, 1769, 1960, 1878, 694, -2641, 3468, 2078, -1437, -2785, -943,
         -306, -352, 6920, -16713, -5372, 91, 83, -457, -57, -2179, -3419, 715, 534, -16760,
         -1932, 610, -8097, 730, 472, -413, -189, 617, 526, -990, -469, 5728, -3049, -152,
         -1202},
        {-86, -437, -591, 281, 679, 328, 506, 2823, -75, 2044, -3136, -438, -851, 235,
         149, -53, -1129, -801, 621, 1127, -896, -690, -1006, -1233, 2558, 736, 156, -1227,
         -709, -1248, 2094, -2621, -1316, -1351, 1017, -641, -1316, 639, -905, 288, 318, -2844,
         -757, -868, -2025, 980, 650, -1049, -77, 208, -78, 43, 414, -1094, -441, 926,
         500},
        {1687, 1398, 1728, 955, 966, 698, 1042, 1232, -4413, -4053, 794, 782, 1098, 1274,
         1301, 1215, 1095, 146, 783, -987, -11, -1003, 1229, -977, -4128, 41, 3382, 906,
         -428, 432, -831, 890, -3706, -1369, -293, -613, -497, 2372, -1415, -124, 331, -552,
         -2069, -2979, -1985, -449, -88, -246, -582, -278, -172, 207, 432, 21, -493, -999,
         47},
        {526, 749, 317, 612, 97, 583, 951, 3053, 1190, 1669, 415, 255, -125, 854,
         818, 2300, 961, -1867, 1021, 1447, -695, -755, -1695, 1073, 724, 3897, 2185, -1027,
         -4515, -2389, 1112, -659, -437, 220, -1190, -5708, -1771, 2073, -880, -1227, 191, -482,
         1161, -1765, 529, -908, -255, 563, -301, -278, 338, 451, 255, -420, 389, 125,
         162},
    };
    float input[56], total = 0;
    for (int k = 0; k < 56; ++k) {
        float v = (x[k] - centre[k]) / scale[k];
        if (v < -4) v = -4;
        if (v > 4) v = 4;
        input[k] = v;
    }
    for (int j = 0; j < 20; ++j) {
        float score = weight[j][0];
        for (int k = 0; k < 56; ++k) score += weight[j][k + 1] * input[k];
        if (score > 0) total += j < 11 ? score : -score;
    }
    return (int)(total / 16);
}

/* 20  开局库
 * 每行省略首手 H8，最后一个坐标是建议应手。旋转和镜像共用一条记录，落子前仍要检查合法性。 */

static AiMove ai_transform_opening(const char *point, int symmetry);
static int ai_matches_opening(const Board *board, const char *const line[], int length, int symmetry);

static const char *const ai_openings[][9] = {
    /* 白方应手 */
    {"H7", "F6", "G7"},
    {"H7", "F7", "G8"},
    {"H7", "F8", "I8"},
    {"H7", "F9", "I8"},
    {"H7", "F10", "I7"},
    {"H7", "G6", "G8"},
    {"H7", "G7", "I9"},
    {"H7", "G8", "G9"},
    {"H7", "G9", "I7"},
    {"H7", "G10", "I8"},
    {"H7", "H6", "I7"},
    {"H7", "H9", "H10"},
    {"H7", "H10", "G8"},
    {"I7", "F6", "I9"},
    {"I7", "F7", "F8"},
    {"I7", "F8", "I8"},
    {"I7", "F9", "H7"},
    {"I7", "F10", "I6"},
    {"I7", "G6", "I8"},
    {"I7", "G7", "I9"},
    {"I7", "G8", "F8"},
    {"I7", "G9", "H7"},
    {"I7", "H6", "H7"},
    {"I7", "H7", "G8"},
    {"I7", "I6", "H7"},
    {"I7", "J6", "H7"},
    {"H7", "F7", "G8", "F9", "F8"},
    {"H7", "F10", "I7", "J7", "I8"},
    {"H7", "G7", "I9", "G6", "G8"},
    {"H7", "G7", "I9", "G9", "I7"},
    {"H7", "G8", "G9", "I10", "H9"},
    {"I7", "F6", "I9", "H6", "I8"},
    {"I7", "F7", "F8", "G7", "G6"},
    {"I7", "F10", "I6", "J8", "G8"},
    {"I7", "G6", "I8", "G7", "F6"},
    {"I7", "G7", "I9", "H6", "F8"},
    {"I7", "G8", "F8", "I8", "J8"},
    {"I7", "I6", "H7", "G7", "G6"},
    {"I7", "I6", "H7", "J7", "J8"},
    {"H7", "F10", "I7", "G7", "I9", "H6", "F8"},
    {"H7", "F10", "I7", "J7", "I8", "I6", "G6"},
    {"H7", "G8", "G9", "F7", "F8", "E7", "E6"},
    {"H7", "G8", "G9", "F7", "F8", "I9", "H9"},
    {"H7", "G8", "G9", "I10", "H9", "J9", "J10"},
    {"H7", "H6", "I7", "G7", "F6", "F8", "E9"},
    {"H7", "H9", "H10", "G8", "I8", "J9", "G9"},
    {"I7", "F7", "F8", "E6", "I6", "E7", "I5"},
    {"I7", "F7", "F8", "E6", "I6", "G7", "G8"},
    {"I7", "F7", "F8", "G7", "G6", "E6", "D7"},
    {"I7", "F9", "H7", "F8", "I8", "I9", "G7"},
    {"I7", "F9", "H7", "J7", "I8", "G6", "I9"},
    {"I7", "G6", "I8", "G7", "F6", "I5", "H5"},
    {"I7", "J8", "H9", "J10", "I9"},
    {"I7", "J10", "G8", "J7", "G7", "K9", "G9"},
    {"I7", "H9", "H10", "I9", "G7", "H7", "G8"},
    {"H7", "F6", "H10", "F7", "E6", "I11", "G7"},
    {"I7", "F10", "H9", "G10", "I9"},
    {"I7", "F10", "I10", "I9", "J9"},
    {"H7", "I10", "G6", "G7", "I6"},
    {"H7", "J7", "G8", "F9", "F7", "H9", "G7"},
    {"I7", "F10", "I10", "I9", "J9", "F8", "L7"},
    {"I7", "J10", "G8", "J7", "G7", "I11", "K9"},
    {"I7", "G8", "F8", "H9", "G7"},
    {"I7", "I8", "J8", "J7", "K9"},
    {"I7", "I10", "H7", "J8", "I6"},
    {"H7", "J7", "G8", "F9", "G9"},
    {"H7", "I8", "G8", "F7", "F9"},
    {"H7", "J8", "G8", "F9", "F7", "I7", "E6"},
    {"I7", "I10", "G8", "K8", "H7"},
    {"I7", "H9", "H10", "I9", "G7"},
    {"H7", "F8", "I8", "G6", "I7"},
    {"H7", "F9", "I8", "G6", "G10"},
    {"I7", "K7", "K8", "F8", "I9"},
    {"H7", "H5", "I5", "F8", "G6"},
    {"I7", "H6", "H7", "G7", "F8", "G5", "F6"},
    {"I7", "I8", "J8", "J7", "K9", "L10", "K6"},
    {"H7", "J7", "G8", "F9", "G9", "G10", "G6"},
    {"H7", "I8", "G8", "F7", "F9", "E10", "G9"},
    {"I7", "J10", "G8", "J7", "G7", "I6", "K8"},
    {"I7", "G6", "I8", "G7", "F6", "I9", "H9"},
    {"H6", "H7", "H9"},
    {"F8", "F10", "G9"},
    {"I7", "J6", "G7", "H7", "H6"},
    {"H7", "H9", "H10", "I6", "I10"},
    {"I7", "I9", "J10", "H9", "J9"},
    {"F8", "F10", "G9", "H10", "I9"},
    {"I7", "F5", "G10", "J10", "G7"},
    {"H7", "K7", "K8", "K9", "J9", "J8", "I7"},
    {"I7", "J6", "G7", "H7", "H6", "I5", "K7"},
    {"I7", "K9", "K8", "I9", "J10", "J7", "H9"},
    {"I7", "K10", "J9", "I11", "J7", "J10", "K7"},
    {"H7", "H5", "I5", "F8", "G8", "I6", "G9"},
    {"I7", "K7", "J8", "G7", "H6", "G5", "J9"},
    {"I7", "H10", "I6", "I5", "H7", "G7", "G8"},
    {"I7", "I9", "G7", "F8", "G8", "H7", "G6", "G5", "H9"},
    {"H7", "J5", "J6", "I6", "I5", "K7", "G7", "F7", "H4"},
    {"I7", "I9", "J10", "H9", "J9", "I10", "J11", "J8", "G8"},
    {"I7", "J7", "H9", "J10", "I9", "K9", "I11", "I10", "G11"},
    {"I7", "J6", "G7", "H7", "H6", "I5", "J8", "G5", "H5"},
    {"I7", "I9", "G7", "F8", "G8", "H7", "H9", "G6", "F5"},
    {"I7", "F10", "I6", "I8", "J8"},
    {"I7", "F10", "I10", "I9", "J9", "G11", "H11"},
    {"I7", "K7", "K8", "F8", "I9", "H10", "G9"},
    {"F8", "F10", "G9", "H10", "I9", "G10", "I10"},
    {"I7", "I6", "H7", "J7", "J8", "K8", "L9", "K6", "K7"},
    {"I7", "I6", "H7", "G7", "G6", "F5", "F6", "E6", "D7"},
    {"H7", "G8", "G9", "I10", "H9", "J9", "J10", "F9", "I8"},
    {"H7", "F10", "I7", "G7", "I9", "H6", "F8", "I8", "K7"},
    {"H6", "I6", "G8", "F9", "G7"},
    {"H7", "H10", "G9", "K7", "G8"},
    {"H7", "H6", "I10", "D6", "J9"},
    {"I7", "F9", "F10", "K9", "G7"},
    {"I7", "G10", "K9", "H7", "J8"},
    {"I7", "G8", "H10", "D8", "I9"},
    {"H7", "G8", "J7", "H6", "I8", "G6", "G7"},
    {"I7", "J7", "I9", "H5", "H9", "J9", "I6"},
    {"I7", "J8", "H9", "J10", "I9", "I10", "J9"},
    {"H7", "K7", "K8", "K9", "J9", "J10", "I10", "H11", "L8"},
    {"I7", "J10", "G8", "J7", "G7", "I6", "K8", "I10", "H10"},
    {"I7", "J7", "I6", "J9", "H6", "G6", "J8", "K9", "I5"},
    {"H6", "F5", "K8", "K11", "K6"},
    {"H7", "F5", "I6", "I7", "G8"},
    {"H7", "G6", "G10", "F8", "G8"},
    {"H7", "H6", "G5", "F10", "I5"},
    {"H7", "H9", "F11", "G4", "G8"},
    {"H7", "I7", "I8", "F4", "J8"},
    {"H7", "J10", "F10", "F9", "I9"},
    {"I6", "F9", "F10", "L10", "E9"},
    {"I6", "I10", "F8", "J6", "I7"},
    {"I7", "F8", "J10", "J9", "I8"},
    {"I7", "G9", "F10", "I5", "H10"},
    {"I7", "H10", "F10", "D10", "G7"},
    {"J6", "H6", "J9", "I10", "I9"},
    {"H7", "H9", "F11", "G4", "E10", "G7", "G8"},
    {"H7", "I9", "F9", "G6", "F7", "I7", "I6"},
    {"H7", "F6", "G7", "I7", "G9", "E7", "G8", "G6", "E6"},
    {"I7", "G7", "I9", "I6", "G6"},
    {"H7", "K5", "I9", "G6", "I10", "I6", "H9"},
    {"H6", "H7", "H9", "G7", "I7", "G8", "J8"},
    {"F8", "F10", "G9", "H10", "I9", "H9", "H11", "G10", "I10"},
    {"H6", "H7", "H9", "G7", "I7", "J8", "G8"},
    {"H7", "F6", "H9", "G11", "J7", "G9", "J8"},
    {"I7", "G9", "I9", "K7", "J8", "H6", "K9"},
    {"I7", "I8", "H9", "F12", "J6", "I9", "J8"},
    {"H7", "F8", "F10", "H6", "G6", "D6", "G7", "G8", "E8"},
    {"I7", "I6", "H7", "F6", "F9", "H9", "G7", "J7", "H5"},
    {"H7", "G8", "I7", "F7", "I8", "I9", "G6", "J9", "H9"},
    {"H7", "F8", "G7", "L6", "F10", "I6", "J6"},
    {"H7", "I9", "G9", "J7", "G7", "I8", "I7"},
    {"H6", "I9", "G9", "J6", "E6", "G6", "E7"},
    /* 黑方应手 */
    {"H7", "G7"},
    {"I7", "G8"},
    {"H6", "H9"},
    {"I6", "H9"},
    {"J6", "I9"},
    {"H5", "H10"},
    {"I5", "I9"},
    {"J5", "I9"},
    {"K5", "G8"},
    {"H7", "G7", "I9", "G6"},
    {"I7", "G8", "F8", "H9"},
    {"H6", "H9", "G9", "I10"},
    {"J6", "I9", "I5", "H10"},
    {"I7", "G8", "F8", "H9", "G7", "F7"},
    {"H6", "H9", "G9", "I10", "H10", "G8"},
    {"H6", "H9", "H11", "G9", "I9", "G8"},
    {"J6", "I9", "G7", "G9", "H7", "H10"},
    {"H7", "G8", "G9", "I10"},
    {"H7", "F9", "I8", "G6"},
    {"H7", "G9", "I7", "J7"},
    {"I7", "J10", "G8", "J7", "G7", "I6"},
    {"I7", "F6", "I9", "H6"},
    {"I7", "F9", "H7", "F8"},
    {"I7", "F7", "F8", "G7", "G6", "I9"},
    {"I7", "G6", "I8", "G7", "F6", "I9"},
    {"I7", "I6", "H7", "J7", "J8", "K8"},
    {"I7", "I6", "H7", "G7", "G6", "F5"},
    {"I7", "H9", "H10", "I9", "G7", "F7"},
    {"H7", "G8", "G9", "I10", "H9", "J9"},
    {"H7", "G9", "I7", "J7", "I6", "I8"},
    {"I7", "G7", "I9", "G6"},
    {"H7", "K6", "J7", "I6", "J6", "J8"},
    {"I7", "J8", "H9", "J10", "I9", "I10"},
    {"I7", "J7", "H9", "J10", "I9", "K9"},
    {"I7", "I10", "G8", "K8", "H7", "J9"},
    {"I7", "I9", "J10", "H9", "J9", "I10"},
    {"H7", "H5", "I5", "F8", "I6", "F6"},
    {"H7", "G7", "I9", "G9", "I7", "I6"},
    {"H7", "J5", "J6", "I6", "I5", "K7", "G7", "F7"},
    {"I7", "I10", "G8", "K8", "G7", "J9", "H11", "J7"},
    {"H7", "F6", "H10", "F7", "E6", "I11", "G7", "J11"},
    {"I7", "J10", "G8", "J7", "G7", "I6", "K8", "I10"},
    {"H7", "H6", "I7", "G7", "F6", "F8", "E9", "J7"},
    {"H7", "G8", "G9", "F7", "F8", "I9", "H9", "H10"},
    {"I7", "G6", "I8", "G7", "F6", "I9", "H9", "G10"},
    {"H7", "K7", "K8", "K9", "J9", "J10", "I10", "H11"},
    {"H7", "F10", "I7", "G7", "I9", "H6"},
    {"I7", "F7", "F8", "E6", "I6", "E7"},
    {"I7", "G7", "I9", "G6", "H9", "I6"},
    {"I7", "H7", "G8", "I9", "G7", "G6"},
    {"I7", "G7", "I9", "G6", "I6", "I8"},
    {"H7", "F7", "G8", "F9", "F8", "E8", "D9", "G10"},
    {"H7", "G7", "I9", "G9", "I7", "I8", "G8", "H10"},
    {"I7", "F6", "I9", "H6", "I8", "I6", "G6", "H7"},
    {"I7", "G7", "I9", "H6", "F8", "F6", "G6", "H5"},
    {"I7", "G8", "F8", "I8", "J8", "H6", "H9", "H5"},
    {"I7", "G8", "F8", "H9", "G7", "F7", "I10", "E8"},
    {"H7", "F9", "I8", "G6", "G10", "F7", "F6", "F11"},
    {"H6", "I6", "G8", "F9", "I7", "G7"},
    {"H6", "J9", "I6", "J6", "I7", "J8"},
    {"H7", "G8", "J7", "H6", "I8", "G6"},
    {"I7", "F10", "I10", "I9", "J9", "F8"},
    {"I7", "G10", "F9", "E7", "I9", "E9"},
    {"I7", "I10", "H7", "J8", "I6", "I8"},
    {"H7", "F10", "I7", "G7", "I9", "H6", "F8", "I8"},
    {"H7", "G8", "G9", "F7", "F8", "E7", "E6", "I10"},
    {"H7", "H10", "K9", "I7", "G9", "I9", "I8", "G11"},
    {"H7", "H5", "I5", "F8", "G8", "I6", "G9", "J7"},
    {"H7", "I8", "G8", "F7", "F9", "E10", "G9", "G10"},
    {"I7", "H9", "H10", "I9", "G7", "H7", "G8", "G6"},
    {"I7", "I8", "J8", "J7", "K9", "L10", "K6", "K8"},
    {"F6", "G8", "I8", "G9"},
    {"I10", "F9", "G9", "G8"},
    {"H6", "I10", "F9", "I6", "G7", "F8"},
    {"H6", "I10", "I9", "I5", "J11", "J6"},
    {"H7", "F11", "G9", "I6", "H6", "I8"},
    {"H7", "I10", "J6", "E10", "G10", "I9"},
    {"H7", "J10", "F10", "F9", "G7", "J8"},
    {"H7", "J8", "I11", "E6", "G8", "H6"},
    {"I6", "F9", "F10", "L10", "E9", "G11"},
    {"I6", "I7", "I8", "K8", "J6", "H6"},
    {"I6", "I9", "F8", "E8", "G7", "H6"},
    {"I7", "F9", "F10", "K9", "G7", "G10"},
    {"I7", "G6", "F9", "I10", "H7", "G7"},
    {"J6", "I6", "I7", "H7", "G8", "J9"},
    {"H7", "H10", "G7", "I7", "G9", "G8", "J8", "H11"},
    {"H7", "F8", "G6", "G9"},
    {"H7", "G10", "G8", "F9"},
    {"H7", "G6", "F8", "I6"},
    {"H6", "H9", "H7", "I8", "G8", "I9"},
    {"H6", "H7", "H9", "G7", "I7", "J8"},
    {"H7", "G8", "G9", "I10", "F7", "J10"},
    {"H7", "H9", "H10", "I8", "G8", "F9"},
    {"J6", "J8", "F9", "K10", "K7", "F5", "I7", "I5"},
    {"H7", "H9", "G8", "F9", "I9", "G10"},
    {"I7", "H7", "G8", "J9", "H9", "I10", "J10", "I12"},
    {"G7", "I8", "G9", "H7"},
    {"I7", "H6", "H7", "G7", "F8", "I9", "J10", "I5"},
    {"H7", "G10", "I9", "F9"},
    {"H7", "H11", "J9", "J10", "F6", "I6", "G5", "I8"},
    {"H6", "F7", "F10", "K6", "E9", "G7"},
    {"H7", "H10", "F7", "F11", "H6", "G9"},
    {"H7", "H10", "I5", "G9", "I7", "F8", "E7", "I8"},
    {"I7", "F6", "G9", "F5", "I9", "I8"},
    {"H7", "G8", "I7", "F7", "I8", "I9"},
    {"I7", "I5", "I11", "F10", "I9", "F8"},
    {"H7", "E10", "G9", "F9", "G7", "F7", "F8", "G10"},
    {"H7", "H11", "G7", "G6", "G9", "F7", "E9", "F8"},
    {"I7", "K8", "J7", "I8", "J8", "K7"},
    {"I6", "G6", "I8", "F5", "H7", "I5"},
    {"H7", "F8", "G6", "G9", "I7", "F5", "G8", "F9"},
    {"I7", "H7", "I6", "F7", "I8", "I9", "H6", "F6"},
    {"H6", "F8", "G8", "H5", "F6", "G9", "G6", "I6"},
    {"H7", "F7", "G9", "G6", "E8", "F6", "E6", "F4"},
};

static int ai_opening(Board *board, int player, int *row, int *col)
{
    int count = board->move_count;
    if (count < 1 || count > 9 || player != 1 + count % 2) return 0;
    if (board->cells[BOARD_SIZE / 2][BOARD_SIZE / 2] != BLACK) return 0;
    if (count == 1) {
        AiMove first = ai_transform_opening("I7", 0);
        *row = first.row;
        *col = first.col;
        return 1;
    }
    for (size_t i = 0; i < sizeof ai_openings / sizeof ai_openings[0]; ++i) {
        const char *const *line = ai_openings[i];
        int length = 0;
        while (length < 9 && line[length]) ++length;
        if (length != count) continue;
        for (int s = 0; s < 8; ++s) {
            if (!ai_matches_opening(board, line, length, s)) continue;
            AiMove reply = ai_transform_opening(line[length - 1], s);
            if (board->cells[reply.row][reply.col] != EMPTY) continue;
            if (ai_first_legal(board, player, &reply, 1, row, col)) return 1;
        }
    }
    return 0;
}

static int ai_matches_opening(const Board *board, const char *const line[], int length, int symmetry)
{
    for (int i = 0; i < length - 1; ++i) {
        AiMove move = ai_transform_opening(line[i], symmetry);
        int color = i % 2 ? BLACK : WHITE;
        if (board->cells[move.row][move.col] != color) return 0;
    }
    return 1;
}

static AiMove ai_transform_opening(const char *point, int symmetry)
{
    int row = atoi(point + 1) - 1;
    int col = point[0] - 'A';
    int edge = BOARD_SIZE - 1;
    if (symmetry & 1) col = edge - col;
    if (symmetry & 2) row = edge - row;
    if (symmetry & 4) {
        int temp = row;
        row = col;
        col = temp;
    }
    return ai_square(row * BOARD_SIZE + col);
}
