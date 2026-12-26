// Every worker returns normally, even when its coverage is wrong.
#include "sweep_domain.h"

enum Fault { CLEAN, EARLY, SHORT, REPEAT, SKIP, MISPLACED };
static enum Fault fault; // Set before launch, unchanged through all joins.

static float input(uint32_t bits) {
    float x;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

static void *worker(void *arg) {
    SweepJob *j = arg;
    // Move a whole worker onto a previous worker's range. Its local checks
    // still pass and it completes the same number of inputs.
    if (fault == MISPLACED && j->start == 8) {
        j->start -= 4;
        j->end -= 4;
    }
    uint64_t next = j->start;
    for (uint64_t u = j->start; u < j->end; ++u) {
        uint32_t bits = (uint32_t)u;
        if (u == 9) {
            if (fault == EARLY)
                return NULL;
            if (fault == SHORT)
                break;
            if (fault == REPEAT)
                --bits;
            if (fault == SKIP)
                continue;
        }
        if (!sweep_visit(&next, input(bits)))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = 0;
    return NULL;
}

int main(int argc, char **argv) {
    SweepJob jobs[SWEEP_WORKERS];
    if (argc == 2) {
        if (sweep_prefix(jobs, worker, 64) != 64)
            return 2;
        if (strcmp(argv[1], "silent") == 0) {
            jobs[1].errs = UINT64_MAX;
        } else if (strcmp(argv[1], "mismatch") == 0) {
            jobs[15].errs = 1;
            jobs[15].first_u = 63;
            jobs[15].first_k = 5;
        } else if (strcmp(argv[1], "count") == 0) {
            sweep_count("candidate", "reference", 17, 16, 64);
            return 2;
        } else if (strcmp(argv[1], "range") == 0) {
            sweep_count("candidate", "reference", 65, 65, 64);
            return 2;
        } else {
            return 2;
        }
        sweep_report("control", jobs, 64, 6);
        return 2;
    }
    // The first two workers cover [0, 8). Every fault is in the third.
    sweep_count("candidate", "reference", 0, 0, 64);
    sweep_count("candidate", "reference", 64, 64, 64);
    for (fault = CLEAN; fault <= MISPLACED; ++fault) {
        uint64_t prefix = sweep_prefix(jobs, worker, 64);
        uint64_t expected = fault == CLEAN ? 64 : 8;
        if (prefix != expected) {
            fprintf(stderr, "fault %d gave prefix %" PRIu64 " instead of %" PRIu64 "\n",
                    (int)fault, prefix, expected);
            return 1;
        }
    }
    // Signed zero, a signaling NaN, and the end of the last worker.
    uint64_t next = UINT32_C(0x80000000);
    if (sweep_visit(&next, input(0)) || !sweep_visit(&next, input(0x80000000u)))
        return 1;
    next = UINT32_C(0x7f800001);
    if (!sweep_visit(&next, input(0x7f800001u)))
        return 1;
    next = UINT32_MAX;
    if (!sweep_visit(&next, input(UINT32_MAX)) || next != SWEEP_INPUTS ||
        sweep_visit(&next, input(0)))
        return 1;
    puts("LLVM sweep controls rejected short, repeated, missing and misplaced inputs");
    return 0;
}
