/* Exercise the machine code for all kernel-checked scalar comparisons.
 * The source may legalize reduced-precision operations via wider formats.
 * Report its disagreements separately from errors in the lowered code. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t filter(uint64_t);
struct test {
    const char *name;
    filter *stock, *cuts, *soft;
    uint64_t sign, inf, invalid, strict, inclusive;
};
#include "chain-table.h"

static uint32_t reference(const struct test *t, uint64_t x) {
    uint64_t m = x & (t->sign - 1);
    uint64_t k = m > t->inf ? 0 : (x & t->sign) ? t->inf + 1 - m : t->inf + 1 + m;
    return k <= t->invalid ? 0xff00 : k <= t->strict ? 0xf0f0 :
           k <= t->inclusive ? 0xaaaa : 0xcccc;
}

static void failure(const struct test *t, const char *arm, uint64_t x,
                    uint32_t got, uint32_t expected) {
    fprintf(stderr, "%s %s x=%016" PRIx64 " got=%04x expected=%04x\n",
            t->name, arm, x, got, expected);
    exit(1);
}

struct counts {
    uint64_t inputs, stock, soft, first;
};

static void check(const struct test *t, struct counts *c, uint64_t x) {
    uint32_t expected = reference(t, x);
    uint32_t got = t->cuts(x);
    ++c->inputs;
    if (got != expected) failure(t, "cuts", x, got, expected);
    got = t->stock(x);
    if (got != expected) {
        if (!t->soft) failure(t, "stock", x, got, expected);
        if (!c->stock) c->first = x;
        ++c->stock;
    }
    if (t->soft && t->soft(x) != expected) ++c->soft;
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80) return 2;
    uint64_t total = 0, stock = 0, soft = 0;
    const size_t size = sizeof tests / sizeof tests[0];
    for (size_t i = 0; i < size; ++i) {
        const struct test *t = &tests[i];
        struct counts c = {0};
        if (t->sign == 0x8000) {
            for (uint64_t x = 0; x < 65536; ++x) check(t, &c, x);
        } else {
            uint64_t mask = t->sign * 2 - 1, z = t->inf + 1;
            const uint64_t keys[] = {1, z, 2*t->inf + 1, t->invalid, t->strict, t->inclusive};
            for (size_t j = 0; j < sizeof keys / sizeof keys[0]; ++j) {
                uint64_t k = keys[j];
                uint64_t edge = k < z ? t->sign + z - k : k - z;
                for (int d = -8; d <= 8; ++d) check(t, &c, (edge+d) & mask);
            }
            check(t, &c, t->sign);
            uint64_t x = UINT64_C(0xa0761d6478bd642f);
            for (unsigned j = 0; j < 262144; ++j) {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                check(t, &c, x & mask);
            }
        }
        if (c.stock || c.soft) {
            printf("%s BF16 mismatches native=%" PRIu64 " first=%04" PRIx64
                   " no-avx512bf16=%" PRIu64 "\n", t->name, c.stock, c.first, c.soft);
        }
        total += c.inputs;
        stock += c.stock;
        soft += c.soft;
    }
    printf("chains: %zu x 16 filters, %" PRIu64 " input/case pairs, cuts passed; "
           "BF16 stock disagreements native=%" PRIu64 " no-avx512bf16=%" PRIu64 "\n",
           size, total, stock, soft);
}
