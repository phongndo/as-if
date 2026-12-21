// Real POSIX thread exits, including reuse of a previously completed slot.
#include "../sweep_threads.h"
#include <string.h>

static void *increment(void *opaque) {
    ++*(int *)opaque;
    return NULL;
}

static void *early(void *arg) {
    pthread_exit(arg);
}

static void *error(void *arg) {
    return arg;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    SweepThread a, b;
    int x = 0, y = 3;
    sweep_start(&a, increment, &x);
    sweep_join(&a);
    if (x != 1)
        return 2;

    const char *mode = argv[1];
    if (!strcmp(mode, "ok") || !strcmp(mode, "swap")) {
        sweep_start(&a, increment, &x);
        sweep_start(&b, increment, &y);
        if (!strcmp(mode, "swap")) {
            pthread_t t = a.thread;
            a.thread = b.thread;
            b.thread = t;
        }
        sweep_join(&a);
        sweep_join(&b);
        if (x != 2 || y != 4)
            return 2;
        puts("completed both workers and reused a slot");
        return 0;
    }
    if (!strcmp(mode, "null"))
        sweep_start(&a, early, NULL);
    else if (!strcmp(mode, "cancel"))
        sweep_start(&a, early, PTHREAD_CANCELED);
    else if (!strcmp(mode, "stale"))
        sweep_start(&a, early, &a);
    else if (!strcmp(mode, "error"))
        sweep_start(&a, error, &x);
    else
        return 2;
    sweep_join(&a);
    return 0;
}
