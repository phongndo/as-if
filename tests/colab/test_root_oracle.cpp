#include "root_oracle.h"
#include "../kernels/direct_seed.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <mpfr.h>

using namespace root_oracle;

static float number(unsigned w) {
    float f;
    std::memcpy(&f, &w, 4);
    return f;
}
static void insist(bool ok, unsigned w, unsigned y) {
    if (!ok) {
        std::fprintf(stderr, "direct oracle mismatch x=%08x y=%08x\n", w, y);
        std::exit(1);
    }
}

int main() {
    static_assert(sizeof(float) == 4 && sizeof(unsigned) == 4 && sizeof(U64) == 8);
    mpfr_t x, exact, y, q, lo, hi;
    mpfr_init2(q, 24);
    mpfr_inits2(128, x, exact, y, lo, hi, (mpfr_ptr)0);
    unsigned count = 0;
    // Probe both sides of each estimate and refinement threshold, including
    // the AVX2 lift. Approximate the location only to choose test words.
    // Every following accept/reject decision is made with exact operations.
    unsigned cuts = 0;
    auto edges = [&](unsigned w, unsigned n, unsigned d, unsigned lift) {
        mpfr_set_flt(x, number(w), MPFR_RNDN);
        if (lift)
            mpfr_mul_2ui(x, x, lift, MPFR_RNDN);
        mpfr_set_ui_2exp(y, d, 24, MPFR_RNDN);
        mpfr_sub_ui(lo, y, n, MPFR_RNDN);
        mpfr_add_ui(hi, y, n, MPFR_RNDN);
        insist(!mpfr_sqr(lo, lo, MPFR_RNDN) && !mpfr_sqr(hi, hi, MPFR_RNDN), w, n);
        for (auto edge : {lo, hi}) {
            mpfr_div(y, edge, x, MPFR_RNDN);
            mpfr_sqrt(y, y, MPFR_RNDN);
            mpfr_div_ui(y, y, d, MPFR_RNDN);
            mpfr_div_2ui(y, y, 24, MPFR_RNDN);
            float z = mpfr_get_flt(y, MPFR_RNDN);
            unsigned middle;
            std::memcpy(&middle, &z, 4);
            unsigned hits = 0;
            for (unsigned g = middle - 2; g <= middle + 2; ++g) {
                mpfr_set_flt(y, number(g), MPFR_RNDN);
                insist(!mpfr_sqr(exact, y, MPFR_RNDN) &&
                           !mpfr_mul(exact, exact, x, MPFR_RNDN) &&
                           !mpfr_mul_ui(exact, exact, d * d, MPFR_RNDN) &&
                           !mpfr_mul_2ui(exact, exact, 48, MPFR_RNDN),
                       w, g);
                bool expected = mpfr_cmp(exact, lo) >= 0 && mpfr_cmp(exact, hi) <= 0;
                insist(seed_within(w, g, n, d, lift) == expected, w, g);
                hits += expected;
            }
            insist(hits > 0 && hits < 5, w, middle);
            ++cuts;
        }
    };
    auto check = [&](unsigned w) {
        mpfr_set_flt(x, number(w), MPFR_RNDN);
        mpfr_rec_sqrt(q, x, MPFR_RNDN);
        float z = mpfr_get_flt(q, MPFR_RNDN);
        unsigned r;
        std::memcpy(&r, &z, 4);
        for (int delta = -4; delta <= 4; ++delta) {
            unsigned candidate = r + delta;
            insist(valid(w, candidate) == (delta == 0), w, candidate);
            mpfr_set_flt(y, number(candidate), MPFR_RNDN);
            // x*y*y and both limits have at most 72 significant bits.
            insist(mpfr_sqr(exact, y, MPFR_RNDN) == 0, w, candidate);
            insist(mpfr_mul(exact, exact, x, MPFR_RNDN) == 0, w, candidate);
            mpfr_mul_2ui(exact, exact, 52, MPFR_RNDN);
            for (unsigned b : {7u, 10u}) {
                mpfr_set_ui(lo, (1u << 26) - b, MPFR_RNDN);
                mpfr_set_ui(hi, (1u << 26) + b, MPFR_RNDN);
                mpfr_sqr(lo, lo, MPFR_RNDN);
                mpfr_sqr(hi, hi, MPFR_RNDN);
                bool ok = mpfr_cmp(exact, lo) >= 0 && mpfr_cmp(exact, hi) <= 0;
                insist(seed(w, candidate, b) == ok, w, candidate);
            }
        }
        edges(w, 6144, 1, w < unit ? 24 : 0);
        edges(w, 151, 100, w < unit ? 24 : 0);
        if (w < unit) {
            edges(w, 6144, 1, 150);
            edges(w, 151, 100, 150);
        }
        edges(w, 1024, 1, 0);
        edges(w, 797, 500, 0);
        ++count;
    };
    unsigned state = 1;
    for (unsigned e = 0; e < 255; e++) {
        for (unsigned m : {0u, 1u, 2u, unit / 2, unit - 3, unit - 2, unit - 1})
            if (e || m)
                check(e * unit + m);
        for (int j = 0; j < 32; j++) {
            state = 1664525u * state + 1013904223u;
            check(e * unit + (state % (unit - 1)) + 1);
        }
    }
    for (unsigned j = 0; j < 23; j++)
        check(1u << j);
    for (unsigned bad : {0u, inf, inf + 123, 0x80000000u, 0xffffffffu}) {
        insist(!valid(bad, 0x3f800000u) && !valid(0x3f800000u, bad), bad, bad);
        insist(!seed(bad, 0x3f800000u, 10) && !seed(0x3f800000u, bad, 10), bad, bad);
        insist(!seed_within(bad, 0x3f800000u, 1024, 1, 0) &&
                   !seed_within(0x3f800000u, bad, 6144, 1, 0), bad, bad);
    }
    // Exact roots under lifts that this checker must reject.
    insist(!seed_within(2, 0x64000000u, 6144, 1, 2), 2, 2);
    insist(!seed_within(0x3f800000u, 0x39800000u, 6144, 1, 24), 24, 1);
    insist(cuts == 79980, cuts, 0);
    std::puts("Raw seed and refinement checks crossed 79980 MPFR boundaries");
    insist(count == 9967, count, 0);
    mpfr_clears(x, exact, y, q, lo, hi, (mpfr_ptr)0);
    std::puts(
        "Direct integer CUDA test oracle matched MPFR and rejected adjacent output mutations");
}
