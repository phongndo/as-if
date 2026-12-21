/* Independently replay the filtered direct inverse-root seed search.
 * Scan every reduced input instead of generating candidates. MPFR chooses the
 * exact target word and rounds each complete FMA. It does not use the integer
 * rounding emulator, device code or hardware seed. Check the table of
 * expected failures only after computing the answers.
 * Only normal results and exact zeros arise in this reduced graph.
 */
#include "linear_witness.h"
#include <inttypes.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __uint128_t U;
enum { N = 1 << 23, M = 2 * N, P = 2 * M, B = 5043 };
#define RN MPFR_RNDN

static void require(int condition, const char *label) {
    if (!condition) {
        fprintf(stderr, "direct MPFR: %s\n", label);
        exit(1);
    }
}
static uint32_t word(mpfr_srcptr v) {
    float val = mpfr_get_flt(v, RN);
    uint32_t u;
    memcpy(&u, &val, sizeof u);
    require(mpfr_cmp_d(v, val) == 0, "lost MPFR bits");
    return u;
}

// X=P*x, G=P*g. Check the seed against the *real* reciprocal sqrt.
static int within(uint32_t X, uint32_t G, int b) {
    U prod = (U)G * G * X;
    return (U)(M - b) * (M - b) * 4 * P <= prod && prod <= (U)(M + b) * (M + b) * 4 * P;
}

static uint64_t seeds, failures;
static void search(mpfr_srcptr x, uint32_t X, uint32_t q) {
    mpfr_t g, h, half, a, d, y, s, e, t, r, u, z;
    mpfr_inits2(24, g, h, half, a, d, y, s, e, t, r, u, z, (mpfr_ptr)0);
    mpfr_set_d(half, .5, RN);
    mpfr_neg(h, x, RN);
    mpfr_div_2ui(h, h, 1, RN);
    // |g-q| <= (B+.5)/M. The least step here is 1/P, including
    // a crossing below 1/2. Walk *encodings* including both endpoints.
    for (uint32_t i = q - 2 * B - 1; i <= q + 2 * B + 1; ++i) {
        float f;
        memcpy(&f, &i, sizeof i);
        uint32_t G = (uint32_t)(P * f);
        if (!within(X, G, B))
            continue;
        ++seeds;
        require(mpfr_set_flt(g, f, RN) == 0, "bad seed encoding");
        mpfr_sqr(a, g, RN);
        mpfr_fma(d, h, a, half, RN);
        mpfr_fma(y, g, d, g, RN);
        require(within(X, (uint32_t)(P * mpfr_get_flt(y, RN)), 4), "first step bound");
        mpfr_sqr(s, y, RN);
        require(mpfr_fms(e, y, y, s, RN) == 0, "inexact residual");
        mpfr_fma(t, h, s, half, RN);
        mpfr_fma(r, h, e, t, RN);
        mpfr_fma(u, r, r, r, MPFR_RNDU);
        mpfr_fma(z, y, u, y, RN);
        if (word(z) != q) {
            if (++failures <= 10)
                printf("x=%08x g=%08x y=%08x z=%08x q=%08x\n", word(x), i, word(y), word(z), q);
            require(!within(X, G, B - 1) && word(x) == 0x3fed3230 && i == 0x3f3c0050 &&
                        word(y) == 0x3f3c0ec6 && word(z) == 0x3f3c0ec8 && q == 0x3f3c0ec9,
                    "unexpected failing path");
        }
    }
    mpfr_clears(g, h, half, a, d, y, s, e, t, r, u, z, (mpfr_ptr)0);
}

// A separate path for the cubic and the shifted and late-only candidates.
// For a shifted witness at the optimal radius, decide which side of the
// boundary we're on using *outward rounded* sqrt and products. Equality
// at the limiting input is detected by coordinates.
static unsigned cubics, left_edge, right_edge, shifted, optimal, late;
static unsigned rare, opt_fwd[3], opt_back[3], edge_refutations, short_miss;
static int outside(mpfr_srcptr x, mpfr_srcptr g) {
    if (word(x) == 0x3fba2a39 && word(g) == 0x3f544ad5)
        return 1;
    mpfr_t a, b, c;
    mpfr_inits2(192, a, b, c, (mpfr_ptr)0);
    // 1 + 6656350344026340112 * 2^-75 is the exact squared witness.
    mpfr_set_uj(c, UINT64_C(6656350344026340112), RN);
    mpfr_div_2ui(c, c, 75, RN);
    mpfr_add_ui(c, c, 1, RN);
    mpfr_sqrt(c, c, MPFR_RNDU);
    mpfr_sqrt(a, x, MPFR_RNDD);
    mpfr_mul(a, a, g, MPFR_RNDD);
    mpfr_sqrt(b, x, MPFR_RNDU);
    mpfr_mul(b, b, g, MPFR_RNDU);
    mpfr_ui_sub(b, 2, b, MPFR_RNDD);
    int result = mpfr_greater_p(a, c) || mpfr_greater_p(b, c);
    mpfr_clears(a, b, c, (mpfr_ptr)0);
    return result;
}

static uint32_t cubic_z(mpfr_srcptr x, mpfr_srcptr g, int coeff, int late_only) {
    mpfr_t a, s, e, t, y, r, p, z, m;
    mpfr_inits2(24, a, s, e, t, y, r, p, z, m, (mpfr_ptr)0);
    mpfr_set_d(p, .5, RN);
    mpfr_set_si(m, -1, RN);
    mpfr_set(y, g, RN);
    if (!late_only) {
        mpfr_mul(s, x, g, RN);
        mpfr_neg(s, s, RN);
        mpfr_fms(t, s, g, m, RN);
        mpfr_set_d(a, .375, RN);
        mpfr_fma(p, t, a, p, RN);
        mpfr_mul(r, t, g, RN);
        mpfr_fma(y, p, r, g, RN);
    }
    mpfr_mul(s, x, y, RN);
    require(mpfr_fms(e, x, y, s, RN) == 0, "cubic lost low product");
    mpfr_neg(s, s, RN);
    mpfr_fms(t, s, y, m, RN);
    mpfr_neg(e, e, RN);
    mpfr_fma(r, e, y, t, RN);
    if (late_only) {
        mpfr_set_d(a, 0x1.2p-2, RN);
        mpfr_fma(p, a, t, p, RN);
        mpfr_mul(p, p, r, late_only == 1 ? MPFR_RNDU : RN);
    } else {
        mpfr_set_si(a, coeff, RN);
        mpfr_div_2ui(a, a, 71, RN);
        mpfr_div_2ui(r, r, 1, RN);
        mpfr_add(p, r, a, RN);
    }
    mpfr_fma(z, p, y, y, RN);
    uint32_t result = word(z);
    mpfr_clears(a, s, e, t, y, r, p, z, m, (mpfr_ptr)0);
    return result;
}

static uint32_t shifted_path(mpfr_srcptr x, mpfr_srcptr g, int coeff, uint32_t *mid) {
    mpfr_t h, a, d, y, s, e, r;
    mpfr_inits2(24, h, a, d, y, s, e, r, (mpfr_ptr)0);
    mpfr_div_2ui(h, x, 1, RN);
    mpfr_neg(h, h, RN);
    mpfr_set_si(a, coeff, RN);
    mpfr_div_2ui(a, a, 47, RN);
    mpfr_fms(a, g, g, a, RN);
    mpfr_set_d(d, 0x1.fffffap-2, RN);
    mpfr_fma(d, h, a, d, RN);
    mpfr_fma(y, g, d, g, RN);
    if (mid)
        *mid = word(y);
    mpfr_sqr(s, y, RN);
    require(mpfr_fms(e, y, y, s, RN) == 0, "shifted lost low product");
    mpfr_set_d(r, .5, RN);
    mpfr_fma(r, h, s, r, RN);
    mpfr_fma(r, h, e, r, RN);
    mpfr_fma(y, y, r, y, RN);
    uint32_t result = word(y);
    mpfr_clears(h, a, d, y, s, e, r, (mpfr_ptr)0);
    return result;
}

static uint32_t shifted_z(mpfr_srcptr x, mpfr_srcptr g, int coeff) {
    return shifted_path(x, g, coeff, NULL);
}

// Check all three coefficient intervals obtained by integer search.
// Compute the high product, low product and both residuals with MPFR.
// The search's two adjacent failures per interval are separate controls.
enum Method { UP, PARALLEL, SERIAL, COUNT };
static const unsigned ends[COUNT][2] = {
    {0x896c6e, 0x9b5b96}, {0xd3700c, 0xe7f881}, {0xc00001, 0xe130ed}};
static const unsigned edge_pair[COUNT][2][2] = {
    {{0x3fdae942, 0x3f43c112}, {0x403a18e3, 0x3f16209e}},
    {{0x4009f038, 0x3f2e6054}, {0x3f8a5c86, 0x3f763a60}},
    {{0x407ffffe, 0x3effffff}, {0x403a18e3, 0x3f16209f}}};
_Static_assert(sizeof linear_witness / sizeof *linear_witness == 9, "witness set");
static unsigned edge_seen[COUNT][2], linear_losses, parallel_losses;

static unsigned finish_z(mpfr_srcptr g, mpfr_srcptr t, mpfr_srcptr r, enum Method family,
                         unsigned c) {
    mpfr_t v, h, a, z;
    mpfr_inits2(24, v, h, a, z, (mpfr_ptr)0);
    require(mpfr_set_ui_2exp(v, c, -25, RN) == 0, "lossy coefficient");
    mpfr_set_d(h, 0.5, RN);
    mpfr_fma(v, v, family == SERIAL ? r : t, h, RN);
    if (family == UP) {
        mpfr_mul(a, r, v, MPFR_RNDU);
        mpfr_fma(z, g, a, g, RN);
    } else {
        mpfr_mul(a, g, r, RN);
        mpfr_fma(z, a, v, g, RN);
    }
    unsigned result = word(z);
    mpfr_clears(v, h, a, z, (mpfr_ptr)0);
    return result;
}

static void late_variants(mpfr_srcptr x, mpfr_srcptr g, unsigned q) {
    mpfr_t s, e, t, r, h, u;
    mpfr_inits2(24, s, e, t, r, h, u, (mpfr_ptr)0);
    mpfr_mul(s, x, g, RN);
    require(mpfr_fms(e, x, g, s, RN) == 0, "inexact low product");
    mpfr_set_ui(t, 1, RN);
    mpfr_fms(t, s, g, t, RN);
    mpfr_fma(r, e, g, t, RN);
    mpfr_neg(t, t, RN);
    mpfr_neg(r, r, RN);
    for (unsigned k = 0; k < COUNT; ++k) {
        for (unsigned i = 0; i < 2; ++i) {
            unsigned c = ends[k][i];
            require(finish_z(g, t, r, k, c) == q, "bad coefficient endpoint");
            unsigned z = finish_z(g, t, r, k, i ? c + 1 : c - 1);
            if (z != q) {
                require(z == (i ? q + 1 : q - 1) && word(x) == edge_pair[k][i][0] &&
                            word(g) == edge_pair[k][i][1],
                        "unexpected failure outside interval");
                ++edge_seen[k][i];
            }
        }
    }
    require(finish_z(g, t, r, PARALLEL, 0xe00000) == q, "7/16 parallel");
    unsigned standard = finish_z(g, t, r, PARALLEL, 0xc00000);
    if (standard != q) {
        require(standard + 1 == q && ((word(x) == 0x407ffffe && word(g) == 0x3effffff) ||
                                      (word(x) == 0x4009f038 && word(g) == 0x3f2e6054) ||
                                      (word(x) == 0x3fba2a39 && word(g) == 0x3f54460d)),
                "unexpected 3/8 parallel failure");
        ++parallel_losses;
    }
    mpfr_set_d(h, .5, RN);
    mpfr_set_d(u, 0x1.4p-48, RN);
    mpfr_fma(u, h, r, u, RN);
    mpfr_fma(u, g, u, g, RN);
    if (word(u) != q) {
        require(linear_losses < 9, "excess affine failure");
        const unsigned *w = linear_witness[linear_losses++];
        require(word(x) == w[0] && word(g) == w[1] && q == w[2] && word(u) + 1 == q,
                "unexpected affine failure");
    }
    mpfr_clears(s, e, t, r, h, u, (mpfr_ptr)0);
}

static void variants(mpfr_srcptr x, uint32_t X, uint32_t q, int narrow) {
    mpfr_t g;
    mpfr_init2(g, 24);
    const unsigned b = narrow ? 6144 : 3;
    unsigned xb = word(x);
    for (unsigned i = q - 2 * b - 1; i <= q + 2 * b + 1; ++i) {
        float f;
        memcpy(&f, &i, sizeof f);
        uint32_t G = (uint32_t)(P * f);
        if (!within(X, G, b))
            continue;
        require(mpfr_set_flt(g, f, RN) == 0, "lossy seed");
        U prod = (U)X * G * G;
        if ((U)(P - 5) * (P - 5) * P <= prod && prod <= (U)(P + 5) * (P + 5) * P) {
            late_variants(x, g, q);
            ++late;
            require(cubic_z(x, g, 0, 1) == q, "late correction");
            unsigned z = cubic_z(x, g, 0, 2);
            if (z != q) {
                require(z == q - 1 && ((xb == 0x407ffffe && i == 0x3effffff) ||
                                       (xb == 0x4009f038 && i == 0x3f2e6053) ||
                                       (xb == 0x3fed3230 && i == 0x3f3c0ec7)),
                        "unexpected nearest-only failure");
                ++short_miss;
            }
        }
        if (!narrow)
            continue;
        ++cubics;
        require(cubic_z(x, g, 0x800001, 0) == q && cubic_z(x, g, 0xbfffff, 0) == q,
                "cubic endpoints");
        if (xb == 0x407ffffe && i == 0x3f000002) {
            require(cubic_z(x, g, 0x800000, 0) < q, "cubic low witness");
            ++left_edge;
        }
        if (xb == 0x403a18e3 && i == 0x3f16209e) {
            require(cubic_z(x, g, 0xc00000, 0) > q, "cubic high witness");
            ++right_edge;
        }
        if (!within(X, G, 1478))
            continue;
        if (within(X, G, 1024)) {
            require(shifted_z(x, g, 0x8290d3) == q && shifted_z(x, g, 0x92e9a2) == q &&
                        shifted_z(x, g, 0x900000) == q,
                    "14-bit endpoints");
            ++shifted;
        }
        const unsigned coeff[] = {0x927a52, 0x928000, 0x92e9a2};
        int witness = xb == 0x3fba2a39 && i == 0x3f544ad5;
        if (witness) {
            require(prod == ((U)1 << 75) + UINT64_C(6656350344026340112), "bad radius");
            ++rare;
        }
        for (unsigned k = 0; k < 3; k++) {
            unsigned z = shifted_z(x, g, coeff[k]);
            if (witness)
                require(z < q, "extremal witness");
            if (z != q) {
                require(outside(x, g), "failure within claimed shifted radius");
                if (prod > ((U)1 << 75))
                    ++opt_fwd[k];
                else
                    ++opt_back[k];
            }
        }
        if (xb == 0x3fba2a39 && i == 0x3f5442da) {
            require(within(X, G, 1024) && shifted_z(x, g, 0x8290d2) < q, "14-bit lower");
            ++edge_refutations;
        }
        if (xb == 0x4009f038 && i == 0x3f2e6092) {
            // y too high for the correction, but exactly the right final word.
            // The unmodified terminal stage sends this y DOWN by one.
            uint32_t y = 0;
            require(within(X, G, 1024) && shifted_path(x, g, 0x92e9a3, &y) == q - 1 && y == q &&
                        q == 0x3f2e6055,
                    "shared upper");
            ++edge_refutations;
        }
        if (xb == 0x3fba2a39 && i == 0x3f544166) {
            require(shifted_z(x, g, 0x927a51) < q, "optimal lower");
            ++edge_refutations;
        }
        ++optimal;
    }
    mpfr_clear(g);
}

int main(void) {
    _Static_assert(sizeof(float) == 4, "binary32");
    mpfr_t x, target;
    mpfr_inits2(24, x, target, (mpfr_ptr)0);
    unsigned hard = 0, checked = 0;
    U one = (U)1 << 73;
    U min = one;
    uint32_t closest = 0;
    for (uint32_t i = 0x3f800000; i < 0x40800000; ++i) {
        float f;
        memcpy(&f, &i, sizeof i);
        require(mpfr_set_flt(x, f, RN) == 0, "bad input");
        mpfr_rec_sqrt(target, x, RN);
        uint32_t j = (uint32_t)(M * mpfr_get_flt(target, RN));
        uint32_t A = (uint32_t)(N * f);
        // At 1 use only the midpoint below, at .5 only the one above.
        require(N <= j && j <= M && N <= A && A < 4 * N, "wrong encoding");
        U low = j == N ? 0 : (U)A * (2 * j - 1) * (2 * j - 1);
        U high = j == M ? 2 * one : (U)A * (2 * j + 1) * (2 * j + 1);
        require(low < one && one < high, "MPFR midpoint disagreement");
        U gap = one - low < high - one ? one - low : high - one;
        if (gap < min) {
            min = gap;
            closest = i;
        }
        if (gap < (U)300 * M)
            variants(x, 4 * A, word(target), gap < (U)150 * M);
        if (gap < (U)150 * M) {
            ++hard;
            search(x, 4 * A, word(target));
        }
        ++checked;
    }
    mpfr_clears(x, target, (mpfr_ptr)0);
    mpfr_free_cache();
    printf("MPFR inputs=%u min=%" PRIu64 "*2^-73 x=%08x hard=%u seeds=%" PRIu64 " failures=%" PRIu64
           "\n",
           checked, (uint64_t)min, closest, hard, seeds, failures);
    printf("MPFR cubic=%u witnesses=%u/%u shifted=%u optimal=%u edge=%u/%u "
           "late=%u RNmiss=%u\n",
           cubics, left_edge, right_edge, shifted, optimal, rare, edge_refutations, late,
           short_miss);
    printf("MPFR boundary outside +%u/%u/%u -%u/%u/%u\n", opt_fwd[0], opt_fwd[1], opt_fwd[2],
           opt_back[0], opt_back[1], opt_back[2]);
    for (unsigned k = 0; k < 3; ++k)
        require(opt_fwd[k] == 1 && opt_back[k] == 0, "shifted boundary coverage");
    require(linear_losses == 9 && parallel_losses == 3, "shortcut miss count");
    for (unsigned k = 0; k < COUNT; ++k)
        require(edge_seen[k][0] == 1 && edge_seen[k][1] == 1, "unseen coefficient edge");
    puts("MPFR endpoints matched, six adjacent cuts failed, linear losses=9 "
         "parallel 3/8 losses=3");
    require(cubics == 463483 && left_edge == 1 && right_edge == 1 && shifted == 77245 &&
                optimal == 111503 && rare == 1 && edge_refutations == 3 && late == 371 &&
                short_miss == 3,
            "incomplete variant search");
    return checked != M || hard != 51 || failures != 1 || seeds != 380427 || min != 5034742 ||
           closest != 0x403a18e3;
}
