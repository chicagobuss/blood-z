/* runs bl_tests one by one, each in its own process */
#include <signal.h>
#include <sys/wait.h>
static void *bl_one(void *f) { bl_gc_start(); ((void (*)(void))f)(); return 0; }
int main(int argc, char **argv) {
    bl_argc = argc; bl_argv = argv;
    int n = sizeof bl_tests / sizeof *bl_tests, bad = 0, jobs = 6, next = 0, live = 0;
    const char *only = argc > 1 ? argv[1] : 0;
    int pids[4096];
    if (n > 4096) n = 4096;
    while (next < n || live) {
        if (next < n && live < jobs) {
            int i = next++;
            pids[i] = -1;
            if (only && !strstr(bl_tests[i].name, only)) continue;
            fflush(0);
            int p = fork();
            if (p == 0) {
                char path[300]; snprintf(path, sizeof path, "%s/%d", getenv("BL_LOGS") ? getenv("BL_LOGS") : "out/log", i);
                if (!only) { freopen(path, "w", stderr); freopen("/dev/null", "w", stdout); }
                alarm(20);
                pthread_attr_t at; pthread_t th;
                pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)1 << 30);
                pthread_create(&th, &at, bl_one, (void *)bl_tests[i].f); pthread_join(th, 0);
                _exit(0);
            }
            pids[i] = p; live++;
            continue;
        }
        int st, p = wait(&st), i = 0;
        live--;
        while (i < n && pids[i] != p) i++;
        if (st == 0 || i == n) continue;
        bad++;
        char path[300], why[200] = "";
        snprintf(path, sizeof path, "%s/%d", getenv("BL_LOGS") ? getenv("BL_LOGS") : "out/log", i);
        FILE *f = only ? 0 : fopen(path, "r");
        if (f) { if (!fgets(why, sizeof why, f)) why[0] = 0; fclose(f); }
        why[strcspn(why, "\n")] = 0;
        printf("FAIL %s %s%d %s\n", bl_tests[i].name, WIFSIGNALED(st) ? "signal " : "exit ", WIFSIGNALED(st) ? WTERMSIG(st) : WEXITSTATUS(st), why);
    }
    printf("%d tests, %d failed\n", n, bad);
    return bad != 0;
}
