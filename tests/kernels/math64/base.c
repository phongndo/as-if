// defect: SIZE_MAX / 1024 => SIZE_MAX / 512
// defect: if (!p) abort(); => 
/* base: the program stops before a size can wrap, and when it has no memory for limbs. The Lean
 * model has natural numbers for sizes and unbounded memory, so it says nothing about either. */
#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#include "tests/kernels/math64/check.h"

enum { STOPPED = 77 };

/* Clang removes an allocation that nothing uses, and the check with it. */
static uint64_t *volatile kept;

static void stopped(int signal) {
    (void)signal;
    _exit(STOPPED);
}

/* Whether a process stops in asif_m64_more or asif_m64_limbs. */
static uint64_t stops(int memory, asif_m64_size n) {
    fflush(stdout);
    pid_t child = fork();
    if (child == 0) {
        signal(SIGABRT, stopped);
        if (memory) _exit((kept = asif_m64_limbs(n)) == NULL);
        _exit(asif_m64_more(n) != 2 * n);
    }
    int status = 0;
    if (child < 0 || waitpid(child, &status, 0) != child || !WIFEXITED(status)) abort();
    return WEXITSTATUS(status) == STOPPED;
}

static void one(int memory, asif_m64_size n, uint64_t want) {
    compare64(memory ? "asif_m64_limbs stops" : "asif_m64_more stops", stops(memory, n), want,
              (uint64_t[]){n}, 1);
}

int main(void) {
    const asif_m64_size most = SIZE_MAX / 1024;
    one(0, 7, 0);
    one(0, most, 0);
    one(0, most + 1, 1);
    one(0, SIZE_MAX / 2 + 8, 1); /* Twice this wraps to 14. */
    one(0, SIZE_MAX, 1);
    one(1, 7, 0);
    one(1, 2 * most, 1);
    one(1, SIZE_MAX / 8 + 8, 1); /* The number of bytes wraps to 56. */
    return report("base", 8);
}
