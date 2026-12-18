#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef void pack(const uint16_t *, const uint16_t *, uint16_t *);
extern pack pack_plain, pack_integer, pack_frozen;
extern pack soft_plain, soft_integer, soft_frozen;

static void check(pack *fn, const char *name) {
    unsigned first = 0, last = 0, tiny = 0, nan = 0;
    for (uint32_t i = 0; i < 65536; ++i) {
        uint16_t in[] = {i, i ^ 0x5a5a}, out[2] = {0x5555, 0xaaaa};
        fn(in, in + 1, out);
        for (int j = 0; j < 2; ++j) {
            uint16_t x = in[j], y = out[j], m = x & 0x7fff;
            if (x == y) continue;
            if (m < 128 && y == (x & 0x8000)) ++tiny;
            else if (m > 0x7f80 && y == (x | 64)) ++nan;
            else {
                fprintf(stderr, "%s unexpected lane %d: %04x -> %04x\n", name, j, x, y);
                exit(1);
            }
            if (j == 0) ++first;
            else ++last;
        }
    }
    printf("%s: %u/%u changed words by lane (%u flushed, %u quieted)\n",
           name, first, last, tiny, nan);
    if (fn != pack_frozen && fn != soft_frozen && first + last) exit(1);
    if (first != last || (tiny && tiny != 508) || (nan && nan != 252)) exit(1);
}

int main(void) {
#define CHECK(fn) check(fn, #fn)
    CHECK(pack_plain);
    CHECK(pack_integer);
    CHECK(pack_frozen);
    CHECK(soft_plain);
    CHECK(soft_integer);
    CHECK(soft_frozen);
}
