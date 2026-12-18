/* Independent test table of graph commands, product guards and fallback rules.
 * kind: original dual chain, compiler dual chain, or stock single chain.
 * A single-column control must decline larger batches. Composite modes
 * select the appropriate row count using the caller's original n. */
enum order { DUAL, GUARDED_DUAL, STOCK_CHAIN };
struct trial {
    enum product q;
    char mode;
    unsigned r, c;
    enum order kind;
};
static const struct trial trials[] = {
    {GGML_ROWS, '7', 4, 2, DUAL},
    {PLAIN_ROWS, '6', 4, 2, GUARDED_DUAL},
    {PACKED_ROWS, '5', 4, 2, DUAL},
    {NARROW_ROWS, 'A', 4, 2, DUAL},
    {PLAIN_BATCH, '9', 4, 4, STOCK_CHAIN},
    {PACKED_BATCH, '8', 4, 4, STOCK_CHAIN},
    {TILE_4x2, 'B', 4, 2, DUAL},
    {TILE_4x3, 'C', 4, 3, DUAL},
    {TILE_6x2, 'D', 6, 2, DUAL},
    {TILE_8x1, 'E', 8, 1, DUAL},
    {TILE_12x1, 'F', 12, 1, DUAL},
    {TREE_4x2, 'G', 4, 2, GUARDED_DUAL},
    {TREE_4x3, 'H', 4, 3, GUARDED_DUAL},
    {TREE_6x2, 'I', 6, 2, GUARDED_DUAL},
    {TREE_8x1, 'J', 8, 1, GUARDED_DUAL},
    {TREE_12x1, 'K', 12, 1, GUARDED_DUAL},
    {PANEL_ONE, 'L', 4, 3, DUAL},
    {PANEL_ALL, 'M', 4, 3, DUAL},
    {HYBRID_12, 'N', 12, 1, DUAL},
    {GGML_ONE, 'O', 1, 1, DUAL},
    {PACKED_4x6, 'P', 4, 6, STOCK_CHAIN},
    {PACKED_6x4, 'Q', 12, 4, STOCK_CHAIN},
    {PLAIN_4x6, 'R', 4, 6, STOCK_CHAIN},
    {PLAIN_6x4, 'T', 12, 4, STOCK_CHAIN},
    {HYBRID_8, 'U', 8, 1, DUAL},
    {HYBRID_TREE, 'V', 12, 1, GUARDED_DUAL},
};
_Static_assert(sizeof trials/sizeof *trials == PRODUCT_COUNT, "untested product");

static bool accepts(struct trial t, size_t m, size_t n, size_t k) {
    if (t.mode >= 'B' && t.kind != STOCK_CHAIN && k != 64 && k != 576 && k != 1536)
        return false;
    if (n > 1 && strchr("NUV", t.mode)) return m%4 == 0;
    return m%t.r == 0 && n >= t.c && (t.c != 1 || n == 1);
}
