// Four little-endian words per case. Only the three inputs are passed
// to the device. The reference stays host-side.
#include <stdint.h>
#include <stdio.h>

enum { PAIR_CHUNK = 65536 };
static uint32_t operands[PAIR_CHUNK][3], expected[PAIR_CHUNK], outputs[PAIR_CHUNK];

static int compare_pairs(int (*run)(unsigned)) {
    unsigned size = 0, count = 0, bad = 0;
    for (;;) {
        uint32_t row[4];
        size_t n = fread(row, 1, sizeof row, stdin);
        if (n != sizeof row && (n || ferror(stdin))) return 2;
        if (n) {
            for (int j = 0; j < 3; ++j) operands[size][j] = row[j];
            expected[size++] = row[3];
        }
        if ((!n || size == PAIR_CHUNK) && size) {
            if (run(size)) return 2;
            for (unsigned i = 0; i < size; ++i) {
                if (outputs[i] != expected[i]) {
                    if (bad < 4) printf("hi=%08x lo=%08x k=%d got=%08x want=%08x\n",
                        operands[i][0], operands[i][1], (int32_t)operands[i][2],
                        outputs[i], expected[i]);
                    ++bad;
                }
            }
            count += size;
            size = 0;
        }
        if (!n) break;
    }
    printf("pair comparisons=%u differences=%u\n", count, bad);
    return count != 693192 || bad;
}
