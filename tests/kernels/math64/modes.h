/* The part of `run.py --modes` that calls the public functions of one header while the processor
 * rounds in another direction or flushes subnormal numbers to zero. `run.py` writes a file that
 * includes this one and has the table of these functions. It is a file of its own, because the
 * compiler may move an operation that it can see across a change of the rounding mode. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>

typedef struct {
    const char *name;
    uint64_t (*call)(const uint64_t *);
    unsigned long long inputs;
} asif_function;
extern asif_function asif_functions[];
extern const size_t asif_function_count;

/* The two bits for the rounding mode of the processor, and those that make it take a subnormal
 * argument for zero and return zero instead of a subnormal result. */
#if defined(__x86_64__)
static uint32_t control(void) {
    uint32_t w;
    __asm__ volatile("stmxcsr %0" : "=m"(w));
    return w;
}
static void set_control(uint32_t w) { __asm__ volatile("ldmxcsr %0" : : "m"(w)); }
enum { DOWN = 1 << 13, UP = 2 << 13, ZERO = 3 << 13, FLUSH = 1 << 15 | 1 << 6 };
#elif defined(__aarch64__)
static uint64_t control(void) {
    uint64_t w;
    __asm__ volatile("mrs %0, fpcr" : "=r"(w));
    return w;
}
static void set_control(uint64_t w) { __asm__ volatile("msr fpcr, %0" : : "r"(w)); }
enum { DOWN = 2 << 22, UP = 1 << 22, ZERO = 3 << 22, FLUSH = 1 << 24 };
#else
#error "the control register of this processor is not known here"
#endif

static const struct {
    const char *name;
    uint32_t bits;
} WAYS[] = {
    {"to nearest", 0}, {"downward", DOWN}, {"upward", UP}, {"toward zero", ZERO},
    {"to nearest, without subnormal numbers", FLUSH},
    {"downward, without subnormal numbers", DOWN | FLUSH},
    {"upward, without subnormal numbers", UP | FLUSH},
    {"toward zero, without subnormal numbers", ZERO | FLUSH},
};
enum { WAY_COUNT = sizeof WAYS / sizeof *WAYS };

/* The name of the environment of the running call. */
const char *asif_way = "";
/* This changes with each input and each call. */
volatile unsigned long long asif_progress;
static volatile uint64_t result;

/* Stop unless each environment does what its name says. */
static void try_ways(void) {
    static volatile double one = 1, three = 3, least = 0x1p-1074, half = 0.5, small = 0x1p-1022;
    static volatile float one32 = 1, least32 = 0x1p-149f;
    for (int k = 0; k < WAY_COUNT; k++) {
        int flush = WAYS[k].bits & FLUSH ? 1 : 0;
        uint32_t mode = WAYS[k].bits & ~(uint32_t)FLUSH;
        __typeof__(control()) usual = control();
        set_control(usual | WAYS[k].bits);
        volatile double a = one / three, b = -one / three, c = least / least, d = small * half;
        volatile double e = (double)least32;
        volatile float f = least32 / one32;
        set_control(usual);
        int up = mode == UP, down = mode == DOWN;
        if (a != (up ? 0x1.5555555555556p-2 : 0x1.5555555555555p-2) ||
            b != (down ? -0x1.5555555555556p-2 : -0x1.5555555555555p-2) || (c != 1) != flush ||
            (d == 0) != flush || (e == 0) != flush || (f == 0) != flush) {
            printf("this processor does not round %s\n", WAYS[k].name);
            exit(1);
        }
    }
}

/* Call the function of this name for the words `in` in each environment. Other names stand for
 * parts that are not public. */
void asif_modes(const char *name, const uint64_t *in) {
    static int tried;
    if (!tried++) try_ways();
    for (size_t i = 0; i < asif_function_count; i++) {
        if (strcmp(name, asif_functions[i].name) != 0) continue;
        asif_functions[i].inputs++;
        uint64_t (*volatile call)(const uint64_t *) = asif_functions[i].call;
        for (int k = 0; k < WAY_COUNT; k++) {
            asif_way = WAYS[k].name;
            asif_progress++;
            __typeof__(control()) usual = control();
            set_control(usual | WAYS[k].bits);
            uint64_t r = call(in);
            set_control(usual);
            result = r;
        }
        asif_way = "";
    }
}

/* Print the number of calls. A function without any is an error. */
int asif_modes_report(void) {
    int missing = 0;
    for (size_t i = 0; i < asif_function_count; i++) {
        printf("%s: %llu inputs in each of %d environments\n", asif_functions[i].name,
               asif_functions[i].inputs, WAY_COUNT);
        missing |= asif_functions[i].inputs == 0;
    }
    return missing;
}

/* The program stops if there is no progress in this many seconds of its own time. */
enum { PATIENCE = 10 };
static void (*show)(void);

static void tick(int signal) {
    static unsigned long long last;
    static int idle;
    (void)signal;
    idle = asif_progress == last ? idle + 1 : 0;
    last = asif_progress;
    if (idle < PATIENCE) return;
    printf("no result within %d seconds\n", PATIENCE);
    show();
    _exit(1);
}

void asif_watch(void (*report)(void)) {
    static char buffer[1 << 16];
    show = report;
    setvbuf(stdout, buffer, _IOFBF, sizeof buffer);
    signal(SIGVTALRM, tick);
    const struct itimerval second = {{1, 0}, {1, 0}};
    if (setitimer(ITIMER_VIRTUAL, &second, NULL)) abort();
}
