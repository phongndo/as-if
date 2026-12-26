/* Replay the prefix of each reducer on admitted magnitudes. The reference
 * extracts one bit at a time and splits the multiplication at the discarded
 * low bits. No whole product needs to fit in 128 bits. */
#include <inttypes.h>
#include <stdio.h>

#include "../../kernels/x86_64/math_core_cr.h"

typedef unsigned __int128 Wide;
/* The builder supplies an absolute path to its checked header. */
#include ASIF_REDUCTION_STEPS

enum { First = 1 << 23, Stop = 1 << 24, Words = 10 };

static uint32_t calls, last;

static __attribute__((noinline)) Wide
observe(unsigned width, uint32_t arg, const uint32_t table[Words]) {
    ++calls;
    last = arg;
    return width == 128 ? replay4(arg, table) : replay5(arg, table);
}

static uint32_t word(unsigned exp, unsigned m) {
    return (exp << 23) | (m - First);
}

static unsigned first_exp(unsigned width) {
    return width == 128 ? 142 : 130;
}

/* Extract the requested contiguous bits in big-endian limb order. */
static Wide extract(unsigned start, unsigned count) {
    Wide value = 0;
    for (unsigned i = start; i < start + count; ++i) {
        uint32_t limb = ASIF_TWO_OVER_PI_WORDS[i / 32];
        value = (value << 1) | ((limb >> (31 - i % 32)) & 1);
    }
    return value;
}

typedef struct {
    uint64_t limit;
    unsigned first, count;
} Edge;

static void include(Edge *edge, uint64_t room, unsigned m) {
    uint64_t slack = room / m;
    if (slack < edge->limit) {
        edge->limit = slack;
        edge->first = m;
        edge->count = 0;
    }
    edge->count += slack == edge->limit;
}

static void print_word(Wide value) {
    printf("%016" PRIx64 "%016" PRIx64, (uint64_t)(value >> 64), (uint64_t)value);
}

static int walk(unsigned width, unsigned exp) {
    const unsigned shift = width == 128 ? 62 : 32;
    const unsigned start = exp - 120;
    const Wide high = extract(start, width - shift);
    const uint64_t low = (uint64_t)extract(start + width - shift, shift);
    const uint64_t mask = (UINT64_C(1) << shift) - 1;
    Edge down = {UINT64_MAX, 0, 0}, up = down;
    calls = 0;
    for (uint32_t m = First; m < Stop; ++m) {
        Wide product = (Wide)m * low;
        uint64_t rem = (uint64_t)product & mask;
        /* Unsigned arithmetic already reduces the long case modulo 2^128. */
        Wide want = high * m + (product >> shift);
        if (width == 128)
            want &= ((Wide)1 << 66) - 1;
        Wide got = observe(width, word(exp, m), ASIF_TWO_OVER_PI_WORDS);
        if (last != (exp - 1) * First + m || calls != m - First + 1 || want != got) {
            fprintf(stderr, "different observation W=%u E=%u m=%u\n", width, exp, m);
            return 1;
        }
        include(&down, rem, m);
        include(&up, mask - rem, m);
    }
    printf("%u %u ", width, exp);
    print_word(high);
    printf(" %016" PRIx64 " %" PRIu64 " %" PRIu64 " %u %u %u %u %u %u\n",
           low, down.limit, up.limit, down.first, up.first, down.count, up.count,
           shift, calls);
    return 0;
}

/* Each request contains W, E, m and ten table words, all little-endian.
 * Exactly one hexadecimal response per request. */
static int probes(void) {
    unsigned char bytes[4 * (3 + Words)];
    size_t n;
    while ((n = fread(bytes, 1, sizeof bytes, stdin))) {
        if (n != sizeof bytes)
            return 1;
        uint32_t fields[3 + Words];
        for (unsigned i = 0; i < 3 + Words; ++i) {
            uint32_t v = 0;
            for (int j = 3; j >= 0; --j)
                v = (v << 8) | bytes[4 * i + j];
            fields[i] = v;
        }
        unsigned width = fields[0], exp = fields[1], m = fields[2];
        if ((width != 128 && width != 160) || exp < first_exp(width) ||
            exp > 254 || m < First || m >= Stop)
            return 1;
        print_word(observe(width, word(exp, m), fields + 3));
        putchar('\n');
    }
    return !calls || ferror(stdin) || fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--probe"))
        return probes();
    if (argc != 2 || strcmp(argv[1], "--all"))
        return 1;
    for (unsigned width = 128; width <= 160; width += 32)
        for (unsigned exp = first_exp(width); exp <= 254; ++exp)
            if (walk(width, exp))
                return 1;
    return !!fflush(stdout);
}
