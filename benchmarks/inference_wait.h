#ifndef AS_IF_INFERENCE_WAIT_H
#define AS_IF_INFERENCE_WAIT_H

/* Linux, single CPU worker. Take the measuring thread's own samples;
 * the process on the other end of the pipe is asleep during inference.
 * Check affinity before and after each measurement, outside the clock. */
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <xmmintrin.h>

static int monitor_cpu(const char *arg) {
    char *end = NULL;
    long cpu = strtol(arg, &end, 10);
    if (*end || end == arg || cpu < 0 || cpu >= CPU_SETSIZE) exit(2);
    return (int)cpu;
}

static uint64_t runnable_wait(int cpu) {
    cpu_set_t mask;
    CPU_ZERO(&mask);
    if (sched_getaffinity(0, sizeof mask, &mask) || CPU_COUNT(&mask) != 1 ||
        !CPU_ISSET(cpu, &mask) || (_mm_getcsr() & 0xffc0u) != 0x1f80u) {
        fputs("inference CPU pin or MXCSR controls changed\n", stderr);
        exit(1);
    }
    uint64_t used, waiting;
    FILE *f = fopen("/proc/thread-self/schedstat", "r");
    if (!f || fscanf(f, "%" SCNu64 " %" SCNu64, &used, &waiting) != 2 || fclose(f)) abort();
    return waiting;
}
#endif
