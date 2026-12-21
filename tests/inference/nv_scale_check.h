/* Exercise the shifted-half kernels on raw one-record inputs. Each
 * active term is exactly ±2^-34 or zero. Independent of the packed
 * decoder and of any floating-point reference implementation. */
static unsigned __attribute__((noinline)) scale_one(unsigned mode, unsigned group, unsigned lane,
                                                    unsigned code) {
    uint8_t x[68] = {[2] = 1, [3] = 0x7c, [36] = 1, [37] = 0x7c};
    uint8_t w[36] = {126, 126, 126, 126};
    w[group] = 1;
    w[4 + group * 8 + lane % 8] = code << (lane < 8 ? 0 : 4);
    x[0] = group < 2 ? 1 : 0xff;
    x[1] = group < 2 ? 0 : 0x7b;
    x[34] = group < 2 ? 0xff : 1;
    x[35] = group < 2 ? 0x7b : 0;
    x[34 * (group / 2) + 2 + (group & 1) * 16 + lane] = 1;
    /* +0 including the negative-zero E2M1 encoding. */
    uint32_t expect = code & 1 ? (code & 8 ? 0xae800000u : 0x2e800000u) : 0;
    unsigned csr = _mm_getcsr();
    _mm_setcsr((csr & ~0x807fu) | mode);
    float y[3];
    memset(y, 0xa5, sizeof y);
    asif_nv_q8_late(64, y, 0, w, 0, x, 0, 1);
    asif_nv_q8_split(64, y + 1, 0, w, 0, x, 0, 1);
    int ok = asif_nv_q8_scaled(w, sizeof w, x, sizeof x, y + 2, 1);
    unsigned after = _mm_getcsr();
    _mm_setcsr(csr);
    CHECK(ok && !(after & 1) && (after & 0x8040u) == mode);
    for (unsigned k = 0; k < 3; ++k)
        CHECK(!memcmp(y + k, &expect, 4));
    return 3;
}

static void scale_endpoints(void) {
    const unsigned modes[] = {0, 0x40, 0x8000, 0x8040};
    const unsigned codes[] = {0, 1, 8, 9};
    unsigned hits = 0;
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned g = 0; g < 4; ++g)
            for (unsigned j = 0; j < 16; ++j)
                for (unsigned k = 0; k < 4; ++k)
                    hits += scale_one(modes[i], g, j, codes[k]);
    CHECK(hits == 3072);
    printf("NV Q8 shifted endpoints=%u\n", hits);
}
