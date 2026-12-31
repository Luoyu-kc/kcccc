/* 期末人机版。VS Code 选中本文件编译，其他模块在文件末尾引入。 */
#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <errno.h>
#include "board.h"
#include "rules.h"
#include "ai.h"
#ifdef _WIN32
#include <windows.h>
#include <wchar.h>
#else
#include <time.h>
#endif

/* 使用经过的实际时间，包括进程被系统暂停的时间。 */
double game_seconds(void)
{
#ifdef _WIN32
    LARGE_INTEGER ticks;
    static LARGE_INTEGER frequency;
    if (!frequency.QuadPart) QueryPerformanceFrequency(&frequency);
    QueryPerformanceCounter(&ticks);
    return (double)ticks.QuadPart / (double)frequency.QuadPart;
#else
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return now.tv_sec + now.tv_nsec / 1e9;
#endif
}

#define INPUT_SIZE 128
#define SAVE_FILE "gomoku_save.txt"
#define SAVE_TEMP "gomoku_save.tmp"

typedef struct {
    double total;
    int moves;
} MachineTime;

/* 只把正式落子记录到棋谱，AI 搜索时的试走不计入。 */
typedef struct {
    Board board;
    int machine;
    MachineTime stats;
    int history[BOARD_SIZE * BOARD_SIZE];  /* 行号 × 棋盘宽度 + 列号 */
} Game;

typedef enum {
    TURN_REPEAT,     /* 输入无效，重新输入 */
    TURN_PLACED,     /* 落子成功 */
    TURN_FINISHED,   /* 认输或同意和棋，本局结束 */
    TURN_EXIT       /* 退出程序 */
} TurnResult;

/* 行末没有换行符时，检查是否还有未读完的内容，并丢弃超长部分。gpt优化 */
static int input_too_long(const char text[])
{
    int ch;

    if (strchr(text, '\n') != NULL) {
        return 0;
    }
    ch = getchar();
    if (ch == '\n' || ch == EOF) {
        return 0;
    }
    while (ch != '\n' && ch != EOF) {
        ch = getchar();
    }
    return 1;
}

/* 读取一行，去掉首尾空白，英文字母转小写。
 * 返回 1 表示成功，0 表示输入结束，-1 表示该行过长。gpt优化 */
static int read_input(char text[])
{
    int start = 0, i;
    size_t length;

    if (fgets(text, INPUT_SIZE, stdin) == NULL) {
        return 0;
    }
    if (input_too_long(text)) {
        return -1;
    }
    length = strlen(text);
    while (length > 0 && isspace((unsigned char)text[length - 1])) {
        text[--length] = '\0';
    }
    while (isspace((unsigned char)text[start])) {
        start++;
    }
    memmove(text, text + start, length - (size_t)start + 1);
    for (i = 0; text[i] != '\0'; i++) {
        text[i] = (char)tolower((unsigned char)text[i]);
    }
    return 1;
}

/* 坐标只需要一位字母和一到两位数字，如 H7、H 7。
 * 限制数字长度，避免很长的数字输入导致整数溢出。
 * extra 用来检查数字后面是否还有多余字符。gpt优化 */
static int parse_position(const char text[], int *row, int *col)
{
    char letter, digits[3], extra;
    int number;

    if (sscanf(text, " %c %2[0-9] %c", &letter, digits, &extra) != 2) {
        return 0;
    }
    letter = (char)toupper((unsigned char)letter);
    number = atoi(digits);
    if (letter < 'A' || letter > 'O' || number < 1 || number > 15) {
        return 0;
    }
    *row = number - 1;
    *col = letter - 'A';
    return 1;
}

/* y 同意返回 1，n 拒绝返回 0，输入结束返回 -1。 */
static int ask_yes_no(const char prompt[])
{
    char text[INPUT_SIZE];
    int status;

    for (;;) {
        printf("%s (y/n): ", prompt);
        fflush(stdout);
        status = read_input(text);
        if (status == 0) {
            return -1;
        }
        if (status == -1) {
            puts("请输入 y 或 n。");
            continue;
        }
        if (strcmp(text, "y") == 0 || strcmp(text, "yes") == 0) {
            return 1;
        }
        if (strcmp(text, "n") == 0 || strcmp(text, "no") == 0) {
            return 0;
        }
        puts("请输入 y 或 n。");
    }
}

/* 将棋手编号转换为提示文字。gpt优化 */
static const char *player_name(int player)
{
    if (player == BLACK) {
        return "黑";
    }
    return "白";
}

/* 期末规则只限定黑棋首手为天元。 */
static void show_help(void)
{
    puts("输入坐标 A1～O15，如 H7，字母不区分大小写。");
    puts("黑棋第一手必须 H8，随后可选棋盘上的空点。");
    puts("黑棋三三、四四、长连判负；恰好五连优先于禁手。");
    puts("存档：save 保存当前棋局，load 读取上次存档。");
    puts("命令：help 帮助，resign 认输，draw 提议和棋，quit 退出。");
}

/* 开局限制不符合时仍由原棋手重新输入。gpt优化 */
static int opening_allowed(const Board *board, int row, int col)
{
    if (board->move_count == 0 && (row != 7 || col != 7)) {
        puts("黑棋第一手必须下在天元 H8，请重新输入。");
        return 0;
    }
    return 1;
}

#ifdef _WIN32
/* 用程序所在的目录，双击和从 VS Code 启动都能找到同一份存档。 */
static int save_path(wchar_t path[], const wchar_t *name)
{
    DWORD length = GetModuleFileNameW(NULL, path, MAX_PATH);
    if (length == 0 || length >= MAX_PATH) return 0;

    wchar_t *slash = wcsrchr(path, L'\\');
    if (!slash || (slash + 1 - path) + wcslen(name) >= MAX_PATH) return 0;
    wcscpy(slash + 1, name);
    return 1;
}
#endif

/* 前四行是版本、机器执色、手数和机器累计用时，随后每行写一个坐标。 */
static int write_record(FILE *file, const Game *game)
{
    const char *color = game->machine == BLACK ? "BLACK" : "WHITE";
    if (fprintf(file, "GOMOKU 1\n%s\n%d\n%.17g\n", color,
                game->board.move_count, game->stats.total) < 0) return 0;

    for (int i = 0; i < game->board.move_count; ++i) {
        int id = game->history[i];
        if (fprintf(file, "%c%d\n", 'A' + id % BOARD_SIZE, 1 + id / BOARD_SIZE) < 0)
            return 0;
    }
    return 1;
}

/* 先写临时文件，写入和关闭都成功后才替换旧档。 */
static int save_game(const Game *game)
{
#ifdef _WIN32
    wchar_t path[MAX_PATH], temp[MAX_PATH];
    if (!save_path(path, L"" SAVE_FILE) || !save_path(temp, L"" SAVE_TEMP)) return 0;
    FILE *file = _wfopen(temp, L"wb");
#else
    FILE *file = fopen(SAVE_TEMP, "wb");
#endif
    if (!file) return 0;
    int ok = write_record(file, game);
    if (fclose(file) != 0) ok = 0;
#ifdef _WIN32
    if (ok && MoveFileExW(temp, path, MOVEFILE_REPLACE_EXISTING)) return 1;
    _wremove(temp);
#else
    if (ok && rename(SAVE_TEMP, SAVE_FILE) == 0) return 1;
    remove(SAVE_TEMP);
#endif
    return 0;
}

/* 只接受完整的行，同时识别 LF 和 CRLF 换行符。 */
static int record_line(FILE *file, char line[])
{
    if (!fgets(line, INPUT_SIZE, file)) return 0;
    char *end = strchr(line, '\n');
    if (!end) return 0;
    if (end > line && end[-1] == '\r') --end;
    *end = '\0';
    return 1;
}

/* 手数决定下一方。存档发生在玩家回合，最后一手一定是机器下的。 */
static int read_record(FILE *file, Game *game)
{
    char line[INPUT_SIZE], *end;
    if (!record_line(file, line) || strcmp(line, "GOMOKU 1") != 0) return 0;
    if (!record_line(file, line)) return 0;
    if (strcmp(line, "BLACK") == 0) game->machine = BLACK;
    else if (strcmp(line, "WHITE") == 0) game->machine = WHITE;
    else return 0;

    if (!record_line(file, line)) return 0;
    long count = strtol(line, &end, 10);
    if (end == line || *end || count < 0 || count >= BOARD_SIZE * BOARD_SIZE) return 0;
    if (1 + count % 2 == game->machine) return 0;

    if (!record_line(file, line)) return 0;
    double total = strtod(line, &end);
    game->stats.moves = ((int)count + 1) / 2;
    if (end == line || *end || !(total >= 0 && total <= 15.0 * game->stats.moves)) return 0;
    game->stats.total = total;

    board_init(&game->board);
    for (int i = 0; i < count; ++i) {
        int row, col;
        if (!record_line(file, line) || !parse_position(line, &row, &col)) return 0;
        if (i == 0 && (row != BOARD_SIZE / 2 || col != BOARD_SIZE / 2)) return 0;
        if (!board_place(&game->board, row, col, 1 + i % 2)) return 0;
        if (rule_judge(&game->board, row, col) != RULE_CONTINUE) return 0;
        game->history[i] = row * BOARD_SIZE + col;
    }
    return fgetc(file) == EOF && !ferror(file);
}

/* 先在临时棋盘上逐手复核，读档失败时原对局保持不变。 */
static int load_game(Game *game)
{
#ifdef _WIN32
    wchar_t path[MAX_PATH];
    if (!save_path(path, L"" SAVE_FILE)) {
        puts("无法确定存档位置。");
        return 0;
    }
    FILE *file = _wfopen(path, L"rb");
#else
    FILE *file = fopen(SAVE_FILE, "rb");
#endif
    if (!file) {
        puts(errno == ENOENT ? "还没有存档，请先用 save 保存棋局。" : "无法打开存档，请检查读取权限。");
        return 0;
    }
    Game saved = {0};
    int ok = read_record(file, &saved);
    if (fclose(file) != 0) ok = 0;
    if (!ok) {
        puts("无法读档：棋谱不完整、格式不符或棋局无效。");
        return 0;
    }
    *game = saved;
    printf("已读档，共 %d 手，机器执%s。\n", game->board.move_count, player_name(game->machine));
    return 1;
}

/* 机器在只剩两格时接受和棋提议，避免在开局无条件结束对局。 */
static TurnResult request_draw(const Board *board)
{
    if (board->move_count < BOARD_SIZE * BOARD_SIZE - 2) {
        puts("机器选择继续，请落子。");
        return TURN_REPEAT;
    }
    puts("对局结束：双方同意和棋。");
    return TURN_FINISHED;
}

/* 处理一次玩家输入：各个分支处理完就返回，避免层层嵌套。gpt优化 */
static TurnResult read_turn(Game *game, int player, int *row, int *col)
{
    Board *board = &game->board;
    char text[INPUT_SIZE];
    int status;

    printf("\n第 %d 手，玩家执%s，请输入坐标或命令：",
           board->move_count + 1, player_name(player));
    fflush(stdout);
    status = read_input(text);
    if (status == 0) {
        puts("\n输入结束，退出程序。");
        return TURN_EXIT;
    }
    if (status == -1) {
        puts("输入过长，请每行输入一个坐标或命令。");
        return TURN_REPEAT;
    }
    if (strcmp(text, "quit") == 0) {
        puts("已退出当前对局，未判定胜负。");
        return TURN_EXIT;
    }
    if (strcmp(text, "help") == 0) {
        show_help();
        return TURN_REPEAT;
    }
    if (strcmp(text, "save") == 0) {
        if (save_game(game))
            printf("已保存 %d 手到 " SAVE_FILE "。\n", board->move_count);
        else
            puts("保存失败，请检查存档目录的写入权限和剩余空间。");
        return TURN_REPEAT;
    }
    if (strcmp(text, "load") == 0) {
        if (load_game(game)) board_print(board);
        return TURN_REPEAT;
    }
    if (strcmp(text, "resign") == 0) {
        printf("对局结束：%s方认输，%s方获胜！\n",
               player_name(player), player_name(3 - player));
        return TURN_FINISHED;
    }
    if (strcmp(text, "draw") == 0) {
        return request_draw(board);
    }
    if (!parse_position(text, row, col)) {
        puts("坐标格式错误，请输入 A1 到 O15，例如 H7。");
        return TURN_REPEAT;
    }
    if (!opening_allowed(board, *row, *col)) {
        return TURN_REPEAT;
    }
    if (!board_place(board, *row, *col, player)) {
        puts("该位置已有棋子，请重新选择空位。");
        return TURN_REPEAT;
    }
    return TURN_PLACED;
}

/* 只负责输出裁判结果；枚举值与对应文字一一对应。 */
static void show_result(RuleResult result)
{
    const char *messages[] = {
        "",
        "对局结束：黑棋形成五连，黑方获胜！",
        "对局结束：白棋形成五连或长连，白方获胜！",
        "对局结束：黑棋触犯长连禁手，白方获胜！",
        "对局结束：黑棋触犯四四禁手，白方获胜！",
        "对局结束：黑棋触犯三三禁手，白方获胜！",
        "对局结束：棋盘已满，双方和棋。"
    };
    puts(messages[result]);
}

/* 每一局单独计时，平均值包括本轮。输入和打印棋盘不占思考时间。 */
static TurnResult machine_turn(Board *board, int player, int *row, int *col,
                               MachineTime *stats)
{
    printf("\n第 %d 手，机器执%s，思考中……\n", board->move_count + 1, player_name(player));
    fflush(stdout);
    double start = game_seconds();
    int found = ai_choose(board, player, row, col, start + 1.5);
    double elapsed = game_seconds() - start;
    if (elapsed > 15.0) {
        printf("对局结束：机器思考 %.2f 秒，超过 15 秒，玩家获胜。\n", elapsed);
        return TURN_FINISHED;
    }
    if (!found || !board_place(board, *row, *col, player)) {
        puts("机器无法落子，认输。玩家获胜。");
        return TURN_FINISHED;
    }
    stats->total += elapsed;
    stats->moves++;
    printf("机器最后落子 %c%d  本轮 %.2f 秒  本局平均 %.2f 秒\n",
           'A' + *col, *row + 1, elapsed, stats->total / stats->moves);
    return TURN_PLACED;
}

/* 开新局时清空棋盘与计时，读档时沿用保存的执色和用时。 */
static int select_game(Game *game)
{
    char text[INPUT_SIZE];
    for (;;) {
        printf("\n选择先手  1 玩家执黑  2 机器执黑  load 读档  q 退出\n> ");
        fflush(stdout);
        int status = read_input(text);
        if (status == 0) return 0;
        if (status < 0) continue;
        if (strcmp(text, "q") == 0 || strcmp(text, "quit") == 0) return 0;
        if (strcmp(text, "load") == 0) {
            if (load_game(game)) return 1;
            continue;
        }
        if (strcmp(text, "1") == 0 || strcmp(text, "2") == 0) {
            board_init(&game->board);
            game->machine = text[0] == '1' ? WHITE : BLACK;
            game->stats = (MachineTime){0};
            return 1;
        }
        puts("请输入 1、2 或 q。也可以输入 load 读档。");
    }
}

static int play_game(Game *game)
{
    Board *board = &game->board;
    int row = 0, col = 0;
    TurnResult turn;
    RuleResult result;

    board_print(board);
    for (;;) {
        int player = 1 + board->move_count % 2;
        if (player == game->machine)
            turn = machine_turn(board, player, &row, &col, &game->stats);
        else
            turn = read_turn(game, player, &row, &col);
        if (turn == TURN_EXIT) {
            return 0;
        }
        if (turn == TURN_FINISHED) {
            return 1;
        }
        if (turn == TURN_REPEAT) {
            continue;
        }
        game->history[board->move_count - 1] = row * BOARD_SIZE + col;
        result = rule_judge(board, row, col);
        board_print(board);
        if (result != RULE_CONTINUE) {
            show_result(result);
            return 1;
        }
    }
}

/* 程序入口；不使用批处理脚本，Windows 下自动切换 UTF-8 输出。gpt优化 */
int main(void)
{
#ifdef _WIN32
    SetConsoleOutputCP(CP_UTF8);
#endif
    puts("========== 人机对战五子棋 ==========");
    show_help();
    Game game;
    while (select_game(&game) && play_game(&game)) {
        if (ask_yes_no("是否再来一局") != 1) {
            break;
        }
    }
    puts("程序结束。");
    return 0;
}

/* 这里依次引入棋盘、裁判和 AI 三个模块的实现。
 * 在 VS Code 中只编译 main.c，避免同一函数被重复定义。 */
#include "board.c"
#include "rules.c"
#include "ai.c"
