#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef void row(const uint16_t *, uint16_t *, uint16_t *);
extern row load_frozen, load_integer, load_plain;
extern row combined_frozen, combined_integer, combined_plain;
extern row zen_frozen, zen_integer, zen_plain;

static void check(row *fn, const char *name) {
    unsigned quieted[16] = {0};
    for (unsigned i = 0; i < 65536; ++i) {
        uint16_t src[16], direct[16], pairs[16];
        for (unsigned k = 0; k < 16; ++k) {
            src[k] = i ^ (k * 0x3579);
            direct[k] = pairs[k] = (uint16_t)~src[k];
        }
        fn(src, direct, pairs);
        for (unsigned k = 0; k < 16; ++k) {
            uint16_t v = i ^ (k * 0x3579), u = direct[k];
            if (src[k] != v || (u ^ (k % 2 ? 0 : 16)) != pairs[k]) abort();
            if (u == v) continue;
            if (fn != load_frozen || (v & 0x7fff) <= 0x7f80 || u != (v | 64)) abort();
            ++quieted[k];
        }
    }
    for (unsigned k = 0; k < 16; ++k)
        if (quieted[k] != quieted[0] || (quieted[k] && quieted[k] != 126)) abort();
    printf("%s: %u signaling NaNs quieted per lane in both outputs\n", name, quieted[0]);
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
#define CHECK(name) check(name, #name)
    CHECK(load_plain);
    CHECK(load_integer);
    CHECK(load_frozen);
    CHECK(combined_plain);
    CHECK(combined_integer);
    CHECK(combined_frozen);
    CHECK(zen_plain);
    CHECK(zen_integer);
    CHECK(zen_frozen);
}
