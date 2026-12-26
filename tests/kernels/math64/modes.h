/* The part of `run.py --modes` that calls the public functions of one header while the processor
 * rounds in another direction or flushes subnormal numbers to zero. `run.py` writes a file that
 * includes this one and has the table of these functions. It is a file of its own, because the
 * compiler may move an operation that it can see across a change of the rounding mode. */
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>

enum { ENVIRONMENTS = 8 };
typedef struct {
    const char *name;
    uint64_t (*call)(const uint64_t *);
    unsigned long long inputs;
    unsigned long long completed[ENVIRONMENTS];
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
_Static_assert(WAY_COUNT == ENVIRONMENTS, "every environment needs a counter");

/* One test thread and its SIGVTALRM handler. Labels are string literals.
 * Copy the argument words while they are live. Mark progress before changing
 * the diagnostic so an interrupt in the middle will reset the idle count. */
_Static_assert(ATOMIC_INT_LOCK_FREE == 2 && ATOMIC_LLONG_LOCK_FREE == 2 &&
               ATOMIC_POINTER_LOCK_FREE == 2, "the watchdog requires lock-free atomics");
static atomic_uint changed;
static _Atomic(const char *) input_name = "nothing", active_way = "";
static atomic_int input_count;
static atomic_ullong input_words[8];
static volatile uint64_t result;

static void progress(void) {
    atomic_store_explicit(&changed, 1, memory_order_relaxed);
    atomic_signal_fence(memory_order_seq_cst);
}

void asif_watch_input(const char *name, const uint64_t *in, int n) {
    if (n < 0 || n > 8) abort();
    progress();
    atomic_store_explicit(&input_name, name, memory_order_relaxed);
    atomic_store_explicit(&input_count, n, memory_order_relaxed);
    for (int i = 0; i < n; i++)
        atomic_store_explicit(&input_words[i], in[i], memory_order_relaxed);
}

const char *asif_rounding(void) {
    return atomic_load_explicit(&active_way, memory_order_relaxed);
}

/* Stop unless each environment does what its name says. */
static void try_ways(void) {
    static volatile double one = 1, three = 3, ten = 10;
    static volatile double least = 0x1p-1074, half = 0.5, small = 0x1p-1022;
    static volatile float one32 = 1, least32 = 0x1p-149f;
    for (int k = 0; k < WAY_COUNT; k++) {
        /* Derive expectations from the test order, independently of the
         * control bits. Nearest and toward zero agree on both signs of
         * 1/3 but round 1/10 to adjacent words. */
        int flush = k >= 4, up = k % 4 == 2, down = k % 4 == 1;
        __typeof__(control()) usual = control();
        set_control(usual | WAYS[k].bits);
        volatile double a = one / three, b = -one / three, c = least / least, d = small * half;
        volatile double tenth = one / ten;
        volatile double e = (double)least32;
        volatile float f = least32 / one32;
        set_control(usual);
        if (a != (up ? 0x1.5555555555556p-2 : 0x1.5555555555555p-2) ||
            tenth != (up || k % 4 == 0 ? 0x1.999999999999ap-4 : 0x1.9999999999999p-4) ||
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
    if (!tried) {
        try_ways();
        tried = 1;
    }
    for (size_t i = 0; i < asif_function_count; i++) {
        if (strcmp(name, asif_functions[i].name) != 0) continue;
        asif_functions[i].inputs++;
        uint64_t (*volatile call)(const uint64_t *) = asif_functions[i].call;
        for (int k = 0; k < WAY_COUNT; k++) {
            progress();
            atomic_store_explicit(&active_way, WAYS[k].name, memory_order_relaxed);
            __typeof__(control()) usual = control();
            set_control(usual | WAYS[k].bits);
            if ((control() & (UP | DOWN | FLUSH)) != WAYS[k].bits) {
                set_control(usual);
                printf("wrong environment before %s, expected %s\n", name, asif_rounding());
                exit(1);
            }
            uint64_t r = call(in);
            set_control(usual);
            result = r;
            asif_functions[i].completed[k]++;
        }
        atomic_store_explicit(&active_way, "", memory_order_relaxed);
    }
}

/* Print the number of calls. A function without any is an error. */
int asif_modes_report(void) {
    int missing = 0;
    for (size_t i = 0; i < asif_function_count; i++) {
        for (int k = 0; k < WAY_COUNT; k++) {
            if (asif_functions[i].completed[k] != asif_functions[i].inputs) {
                printf("%s: %llu of %llu calls completed in %s\n", asif_functions[i].name,
                       asif_functions[i].completed[k], asif_functions[i].inputs, WAYS[k].name);
                missing = 1;
            }
        }
        printf("%s: %llu inputs in each of %d environments\n", asif_functions[i].name,
               asif_functions[i].inputs, WAY_COUNT);
        missing |= asif_functions[i].inputs == 0;
    }
    return missing;
}

/* Do not touch buffered I/O from SIGVTALRM, even when interrupted in stdio.
 * write and _exit are async-signal-safe. Convert words to lowercase hex here. */
static void watch_text(const char *s) {
    size_t n = 0;
    while (s[n]) n++;
    while (n) {
        ssize_t written = write(STDOUT_FILENO, s, n);
        if (written <= 0) _exit(2);
        s += written;
        n -= (size_t)written;
    }
}

static void watch_hex(uint64_t word) {
    char digits[17];
    char *p = digits + 16;
    *p = '\0';
    do {
        unsigned d = word & 15;
        *--p = (char)(d < 10 ? '0' + d : 'a' + d - 10);
        word >>= 4;
    } while (word);
    watch_text(p);
}

/* Count ten consecutive one-second virtual CPU ticks with no observed
 * progress. This is a process watchdog, not a per-call wall-clock limit. */
static void tick(int signal) {
    static atomic_uint idle;
    (void)signal;
    if (atomic_exchange_explicit(&changed, 0, memory_order_relaxed)) {
        atomic_store_explicit(&idle, 0, memory_order_relaxed);
        return;
    }
    if (atomic_fetch_add_explicit(&idle, 1, memory_order_relaxed) + 1 < 10) return;
    watch_text("no result within 10 seconds\nstopped at the input ");
    watch_text(atomic_load_explicit(&input_name, memory_order_relaxed));
    watch_text("(");
    int n = atomic_load_explicit(&input_count, memory_order_relaxed);
    for (int i = 0; i < n; i++) {
        if (i) watch_text(", ");
        watch_hex(atomic_load_explicit(&input_words[i], memory_order_relaxed));
    }
    watch_text(")");
    const char *way = asif_rounding();
    if (*way) {
        watch_text(", rounding ");
        watch_text(way);
    }
    watch_text("\n");
    _exit(1);
}

void asif_watch(void) {
    static char buffer[1 << 16];
    setvbuf(stdout, buffer, _IOFBF, sizeof buffer);
    struct sigaction action = {.sa_handler = tick, .sa_flags = SA_RESTART};
    if (sigemptyset(&action.sa_mask) || sigaction(SIGVTALRM, &action, NULL)) abort();
    const struct itimerval second = {{1, 0}, {1, 0}};
    if (setitimer(ITIMER_VIRTUAL, &second, NULL)) abort();
}
