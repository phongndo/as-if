/* The call log identifies the symbol independently of its arguments.
 * Use 16 distinct return words even when a tile should store only eight.
 * Wrong high-lane extracts are then observable in the destination. */
#define FIXED(name,r,w,pitch) \
    __m512 name(const void *a, const void *b, size_t k) { \
        if (k > UINT32_MAX) abort(); \
        emit(offset(a, left), offset(b, right), k, (r<<24) | (w<<16) | pitch); \
        uint32_t tag[16]; \
        for (int i = 0; i < 16; ++i) tag[i] = 0x3f000000 + ++serial; \
        return _mm512_castsi512_ps(_mm512_loadu_si512(tag)); \
    }
#include "fixed.inc"
#undef FIXED

static void fixed_check(unsigned char mode, enum product q, size_t m, size_t n, size_t k) {
    observe_cases(m, n, k, &q, 1, mode);
}

static void fixed_shapes(void) {
    static const struct { unsigned char mode; enum product q; size_t r, lo, hi; } cases[] = {
        {'B', TILE_4x2, 4, 2, 10}, {'C', TILE_4x3, 4, 3, 10}, {'D', TILE_6x2, 6, 2, 10},
        {'E', TILE_8x1, 8, 1, 1}, {'F', TILE_12x1, 12, 1, 1},
        {'L', PANEL_ONE, 4, 3, 10}, {'M', PANEL_ALL, 4, 3, 10},
        {'N', HYBRID_12, 12, 1, 10}, {'U', HYBRID_8, 8, 1, 10}, {'O', GGML_ONE, 1, 1, 1},
    };
    const size_t k[] = {64,576,1536};
    for (size_t path = 0; path < sizeof cases/sizeof *cases; ++path) {
        const unsigned char mode = cases[path].mode;
        enum product q = cases[path].q;
        for (size_t i = 0; i < sizeof k/sizeof *k; ++i)
            for (size_t t = 1; t <= 9; ++t)
                for (size_t n = cases[path].lo; n <= cases[path].hi; ++n)
                    fixed_check(mode, q, t*cases[path].r, n, k[i]);
        if (cases[path].lo == 1) {
            fixed_check(mode, q, 49152, 1, 576);
            fixed_check(mode, q, 576, 1, 1536);
        }
        if (cases[path].hi > 1) {
            fixed_check(mode, q, 576, 64, 576);
            fixed_check(mode, q, 192, 64, 576);
            fixed_check(mode, q, 1536, 64, 576);
            fixed_check(mode, q, 576, 64, 1536);
        }
    }
}
