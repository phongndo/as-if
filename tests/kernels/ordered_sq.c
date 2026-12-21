// The Python driver supplies words and an independent integer oracle.
// The page after each row is inaccessible, including for an empty row.
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include "ordered_sq.h"
#include <fenv.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

extern float observe(const float *x, size_t n, float a);

static void require(int ok) {
    if (!ok) abort();
}

static void check_mask(uint64_t toggles, uint64_t resets) {
    for (unsigned j = 0; j < 2; ++j) {
        unsigned state = j;
        uint64_t expected = 0;
        for (int i = 0; i < 64; ++i) {
            uint64_t bit = UINT64_C(1) << i;
            if (resets & bit) {
                if (state) expected |= bit;
                state = 0;
            } else if (toggles & bit) {
                state ^= 1;
            }
        }
        require(expected == as_if_sq_active(toggles, resets, j));
    }
}

static unsigned scan(void) {
    unsigned count = 0;
    // All no-op/toggle/reset strings of length 12 and their high-bit images.
    for (unsigned code = 0; code < 531441; ++code) {
        uint64_t t = 0, r = 0;
        for (unsigned k = code; k; k /= 3) {
            t = 2 * t + (k % 3 == 1);
            r = 2 * r + (k % 3 == 2);
        }
        check_mask(t, r);
        check_mask(t << 52, r << 52);
        count += 2;
    }
    for (int i = 0; i < 64; ++i) {
        uint64_t bit = UINT64_C(1) << i;
        check_mask(~bit, bit);
        check_mask(bit, ~bit);
        check_mask(bit, bit == 1 ? 0 : (bit - 1) | (UINT64_C(1) << 63 & ~bit));
        count += 3;
    }
    return count;
}

#if AS_IF_SQ_X86
static float reference(const float *x, size_t n, float a) {
    __m128 s = _mm_set_ss(a);
    while (n--) {
        __m128 y = _mm_load_ss(x++);
        s = _mm_fmadd_ss(y, y, s);
    }
    return _mm_cvtss_f32(s);
}

// Call both through opaque pointers after setting the thread's MXCSR.
// DAZ alone changes the result of the repeated subnormal increments.
static unsigned controls(void) {
    float (*volatile serial)(const float *, size_t, float) = reference;
    float (*volatile ordered)(const float *, size_t, float) = as_if_ordered_sq;
    unsigned saved = _mm_getcsr(), changed = 0;
    float x[192];
    for (int i = 0; i < 192; ++i) x[i] = as_if_sq_float(0x1a400000);
    require(as_if_sq_env() && as_if_sq_bits(serial(x, 192, 0)) == 192);
    for (unsigned i = 1; i < 16; ++i) {
        unsigned mode = (i & 3) * 0x2000 + ((i & 4) ? 0x40 : 0) + ((i & 8) ? 0x8000 : 0);
        _mm_setcsr(0x1f80 | mode);
        unsigned expected = as_if_sq_bits(serial(x, 192, 0));
        int accelerated = as_if_sq_env();
        unsigned actual = as_if_sq_bits(ordered(x, 192, 0));
        _mm_setcsr(saved);
        require(!accelerated && actual == expected);
        if (i == 4) require(actual == 1);
        changed += actual != 192;
    }
    require(changed > 0);
    return 15;
}
#else
static unsigned controls(void) { return 0; }
#endif

static uint32_t trial(const float *x, unsigned n, uint32_t a) {
    if (a >= 0x7f800000 || (n != 16 && n != 64 && n != 128)) return UINT32_MAX;
    uint32_t j = a % AS_IF_SQ_N, b = a - j;
    enum as_if_sq_mode mode = b && !(b & AS_IF_SQ_N) ? AS_IF_SQ_SINGLE :
                              n == 128 ? AS_IF_SQ_CHECK : AS_IF_SQ_PACK;
    uint32_t q = as_if_sq_block(x, n, b, j, mode);
    return q < AS_IF_SQ_N ? b + q : 0x7f800000;
}

// In a separate negative control, deliberately read the first byte after
// an empty input. Catch only the expected fault, before any arithmetic.
static _Atomic(void *) protected_byte;
static void fault(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)context;
    _exit(info->si_addr == atomic_load(&protected_byte) ? 62 : 63);
}

int main(int argc, char **argv) {
    require(fegetround() == FE_TONEAREST && as_if_sq_env());
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0);
    size_t bytes = ((65536 * sizeof(float) + page - 1) / page) * page;
    unsigned char *data = mmap(NULL, bytes + page, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(data != MAP_FAILED && mprotect(data + bytes, page, PROT_NONE) == 0);
    if (argc != 1) {
        require(argc == 2 && !strcmp(argv[1], "--guard-probe"));
        require(atomic_is_lock_free(&protected_byte));
        atomic_store(&protected_byte, data + bytes);
        struct sigaction act = {0};
        act.sa_flags = SA_SIGINFO;
        act.sa_sigaction = fault;
        require(!sigemptyset(&act.sa_mask) && !sigaction(SIGSEGV, &act, NULL) &&
                !sigaction(SIGBUS, &act, NULL));
        (void)*(volatile unsigned char *)(data + bytes);
        return 1;
    }
    printf("%s scan=%u mxcsr=%u\n", AS_IF_SQ_ISA, scan(), controls());
    uint32_t count, n, a;
    require(fread(&count, sizeof count, 1, stdin) == 1 && count > 0);
    for (uint32_t k = 0; k < count; ++k) {
        require(fread(&a, sizeof a, 1, stdin) == 1);
        require(fread(&n, sizeof n, 1, stdin) == 1 && n <= 65536);
        float *x = (float *)(data + bytes - n * sizeof(float));
        require(fread(x, sizeof *x, n, stdin) == n);
        float seed = as_if_sq_float(a);
        uint32_t serial = as_if_sq_bits(as_if_sq_serial(x, n, seed));
        uint32_t fast = as_if_sq_bits(as_if_ordered_sq(x, n, seed));
        printf("%08x %08x %08x", fast, serial, trial(x, n, a));
        uint32_t logged = as_if_sq_bits(observe(x, n, seed));
        require(logged == fast || (n && (logged & fast & 0x7fc00000u) == 0x7fc00000u));
        putchar('\n');
    }
    require(getc(stdin) == EOF && !ferror(stdin) && !munmap(data, bytes + page));
    printf("end %u\n", count);
    return fflush(stdout) || ferror(stdout);
}
