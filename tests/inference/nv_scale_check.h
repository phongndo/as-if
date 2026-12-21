/* Exercise the shifted-half kernels on raw one-record inputs. Each
 * active term is ±2^(row-34) or zero. Independent of the packed
 * decoder and of any floating-point reference implementation. */
#include "nv_scale_probe.h"

static unsigned __attribute__((noinline)) scale_one(unsigned mode, unsigned group, unsigned lane,
                                                    unsigned code) {
    uint8_t x[68] = {[2] = 1, [3] = 0x7c, [36] = 1, [37] = 0x7c};
    uint8_t w[4 * 36] = {126, 126, 126, 126};
    w[group] = 1;
    w[4 + group * 8 + lane % 8] = code << (lane < 8 ? 0 : 4);
    x[0] = group < 2 ? 1 : 0xff;
    x[1] = group < 2 ? 0 : 0x7b;
    x[34] = group < 2 ? 0xff : 1;
    x[35] = group < 2 ? 0x7b : 0;
    x[34 * (group / 2) + 2 + (group & 1) * 16 + lane] = 1;
    /* +0 including the negative-zero E2M1 encoding. */
    uint32_t expect = code & 1 ? (code & 8 ? 0xae800000u : 0x2e800000u) : 0;
    /* Four different scales at the same active position. The first
     * normal E4M3 scale (8) still lies on the subnormal spacing. */
    for (unsigned i = 1; i < 4; i++) {
        memcpy(w + 36 * i, w, 36);
        w[36 * i + group] = 1u << i;
    }
    const float in[2] = {0x1p-126f, 0x1p-127f};
    uint32_t control[2] = {mode & 0x8000u ? 0 : 0x00400000u, mode & 0x40u ? 0 : 0x00800000u};
    float y[10];
    memset(y, 0xa5, sizeof y);
    unsigned csr = _mm_getcsr();
    _mm_setcsr(0x1f80u | mode);
    probe_late(w, x, y);
    probe_split(w, x, y + 1);
    int ok = probe_matrix(w, x, y + 2);
    probe_interleave(w, x, y + 3);
    int four = probe_grouped(w, x, y + 4);
    probe_mode(in, y + 8);
    unsigned after = _mm_getcsr();
    _mm_setcsr(csr);
    CHECK(ok == 1 && four == 1 && (after & ~0x3eu) == (0x1f80u | mode));
    CHECK(!memcmp(y + 8, control, sizeof control));
    for (unsigned k = 0; k < 4; ++k) {
        uint32_t scaled = expect ? expect + (k << 23) : 0;
        CHECK(!memcmp(y + k, &expect, 4));
        CHECK(!memcmp(y + k + 4, &scaled, 4));
    }
    return 1u << (((after >> 6) & 1) | ((after >> 14) & 2));
}

static void scale_endpoints(void) {
    const unsigned modes[] = {0, 0x40, 0x8000, 0x8040};
    const unsigned codes[] = {0, 1, 8, 9};
    unsigned hits = 0;
    for (unsigned g = 0; g < 4; ++g)
        for (unsigned j = 0; j < 16; ++j)
            for (unsigned k = 0; k < 4; ++k) {
                unsigned seen = 0;
                for (unsigned i = 0; i < 4; ++i) {
                    seen |= scale_one(modes[i], g, j, codes[k]);
                    hits += 8;
                }
                CHECK(seen == 15);
            }
    CHECK(hits == 8192);
    printf("NV Q8 shifted endpoints=%u\n", hits);
}
