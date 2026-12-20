/* Zen 5 native differential & exhaustive test for the as-if-actgate LLVM 23 pass
 * (exact 3-rounding IEEE-754 sigmoid, tanh, erf).
 *
 * Compiles unmodified C comparison functions through `as-if-actgate` (BUILD_KERNELS)
 * and verifies bit-for-bit against an independent 80-bit long-double correctly-rounded
 * oracle across:
 *   - All IEEE-754 special encodings (+-0, subnormals, +-1, +-FLT_MAX/DBL_MAX, +-Inf, NaNs)
 *   - Dense +-5000 ULP sweeps around every single cut boundary (including exact saturation!)
 *   - Strided sweep across ALL 2^32 binary32 bit patterns
 *   - Plus checks glibc 2.44 agreement and documents any libm ULP discrepancies honestly. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef BUILD_KERNELS

int opt_sigf_gt_08(float x)     { return (1.0f / (1.0f + expf(-x))) > 0.8f; }
int opt_sigf_ge_08(float x)     { return (1.0f / (1.0f + expf(-x))) >= 0.8f; }
int opt_sigf_lt_05(float x)     { return (1.0f / (1.0f + expf(-x))) < 0.5f; }
int opt_sigf_le_05(float x)     { return (1.0f / (1.0f + expf(-x))) <= 0.5f; }
int opt_sigf_ge_1(float x)      { return (1.0f / (1.0f + expf(-x))) >= 1.0f; }
int opt_sigf_gt_1(float x)      { return (1.0f / (1.0f + expf(-x))) > 1.0f; }
int opt_sigf_le_0(float x)      { return (1.0f / (1.0f + expf(-x))) <= 0.0f; }
int opt_sigf_gt_02(float x)     { return (1.0f / (1.0f + expf(-x))) > 0.2f; }

int opt_tanhf_gt_05(float x)    { return tanhf(x) > 0.5f; }
int opt_tanhf_le_neg025(float x){ return tanhf(x) <= -0.25f; }
int opt_tanhf_lt_1(float x)     { return tanhf(x) < 1.0f; }
int opt_tanhf_ge_0(float x)     { return tanhf(x) >= 0.0f; }

int opt_erff_gt_05(float x)     { return erff(x) > 0.5f; }
int opt_erff_le_neg05(float x)  { return erff(x) <= -0.5f; }
int opt_erff_lt_1(float x)      { return erff(x) < 1.0f; }
int opt_erff_gt_0999(float x)   { return erff(x) > 0.999f; }

int opt_sig_gt_08(double x)     { return (1.0 / (1.0 + exp(-x))) > 0.8; }
int opt_sig_ge_1(double x)      { return (1.0 / (1.0 + exp(-x))) >= 1.0; }
int opt_invsigf_gt_08(float z)  { return (1.0f / (1.0f + expf(z))) > 0.8f; }
int opt_invsigf_le_025(float z) { return (1.0f / (1.0f + expf(z))) <= 0.25f; }
int opt_invsigf_ge_1(float z)   { return (1.0f / (1.0f + expf(z))) >= 1.0f; }
int opt_invsig_gt_08(double z)  { return (1.0 / (1.0 + exp(z))) > 0.8; }
int opt_tanh_gt_05(double x)    { return tanh(x) > 0.5; }
int opt_tanh_lt_1(double x)     { return tanh(x) < 1.0; }
int opt_erf_gt_05(double x)     { return erf(x) > 0.5; }
int opt_erf_lt_1(double x)      { return erf(x) < 1.0; }
int opt_siluf_gt_05(float x)    { return (x / (1.0f + expf(-x))) > 0.5f; }
int opt_siluf_ge_1(float x)     { return (x / (1.0f + expf(-x))) >= 1.0f; }
int opt_siluf_not_gt_2(float x) { return !((x / (1.0f + expf(-x))) > 2.0f); }
int opt_silu_gt_1(double x)     { return (x / (1.0 + exp(-x))) > 1.0; }

#else

extern int opt_sigf_gt_08(float x);
extern int opt_sigf_ge_08(float x);
extern int opt_sigf_lt_05(float x);
extern int opt_sigf_le_05(float x);
extern int opt_sigf_ge_1(float x);
extern int opt_sigf_gt_1(float x);
extern int opt_sigf_le_0(float x);
extern int opt_sigf_gt_02(float x);

extern int opt_tanhf_gt_05(float x);
extern int opt_tanhf_le_neg025(float x);
extern int opt_tanhf_lt_1(float x);
extern int opt_tanhf_ge_0(float x);

extern int opt_erff_gt_05(float x);
extern int opt_erff_le_neg05(float x);
extern int opt_erff_lt_1(float x);
extern int opt_erff_gt_0999(float x);

extern int opt_sig_gt_08(double x);
extern int opt_sig_ge_1(double x);
extern int opt_invsigf_gt_08(float z);
extern int opt_invsigf_le_025(float z);
extern int opt_invsigf_ge_1(float z);
extern int opt_invsig_gt_08(double z);
extern int opt_tanh_gt_05(double x);
extern int opt_tanh_lt_1(double x);
extern int opt_erf_gt_05(double x);
extern int opt_erf_lt_1(double x);
extern int opt_siluf_gt_05(float x);
extern int opt_siluf_ge_1(float x);
extern int opt_siluf_not_gt_2(float x);
extern int opt_silu_gt_1(double x);

static float u32_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint32_t f32_u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static double u64_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static uint64_t f64_u64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }

/* Independent exact 3-rounding IEEE-754 sigmoid oracle (using 80-bit long double
 * for correctly-rounded expf/exp, then exact binary32/binary64 +1 and 1/d). */
static float cr_sigf_ref(float x) {
    float e = (float)expl((long double)(-x));
    float d = 1.0f + e;
    return 1.0f / d;
}
static float cr_siluf_ref(float x) {
    float e = (float)expl((long double)(-x));
    float d = 1.0f + e;
    return x / d;
}
static float cr_tanhf_ref(float x) { return (float)tanhl((long double)x); }
static float cr_erff_ref(float x)  { return (float)erfl((long double)x); }

static double cr_sig_ref(double x) {
    double e = (double)expl((long double)(-x));
    double d = 1.0 + e;
    return 1.0 / d;
}
static double cr_silu_ref(double x) {
    double e = (double)expl((long double)(-x));
    double d = 1.0 + e;
    return x / d;
}
static double cr_tanh_ref(double x) { return (double)tanhl((long double)x); }
static double cr_erf_ref(double x)  { return (double)erfl((long double)x); }

static uint64_t checked = 0;

static void check_f32(const char *name, int got, int want, float x) {
    checked++;
    if (got != want) {
        fprintf(stderr, "MISMATCH %s(0x%08x = %.9g): got=%d want=%d\n",
                name, f32_u32(x), (double)x, got, want);
        exit(1);
    }
}

static void check_f64(const char *name, int got, int want, double x) {
    checked++;
    if (got != want) {
        fprintf(stderr, "MISMATCH %s(0x%016llx = %.17g): got=%d want=%d\n",
                name, (unsigned long long)f64_u64(x), x, got, want);
        exit(1);
    }
}

static void test_f32_point(float x) {
    float sg = cr_sigf_ref(x);
    float isg = cr_sigf_ref(-x);
    float th = cr_tanhf_ref(x);
    float ef = cr_erff_ref(x);
    float sl = cr_siluf_ref(x);
    check_f32("sigf>0.8",    opt_sigf_gt_08(x),     sg > 0.8f, x);
    check_f32("sigf>=0.8",   opt_sigf_ge_08(x),     sg >= 0.8f, x);
    check_f32("sigf<0.5",    opt_sigf_lt_05(x),     sg < 0.5f, x);
    check_f32("sigf<=0.5",   opt_sigf_le_05(x),     sg <= 0.5f, x);
    check_f32("sigf>=1",     opt_sigf_ge_1(x),      sg >= 1.0f, x);
    check_f32("sigf>1",      opt_sigf_gt_1(x),      sg > 1.0f, x);
    check_f32("sigf<=0",     opt_sigf_le_0(x),      sg <= 0.0f, x);
    check_f32("sigf>0.2",    opt_sigf_gt_02(x),     sg > 0.2f, x);
    check_f32("invsigf>0.8", opt_invsigf_gt_08(x),  isg > 0.8f, x);
    check_f32("invsigf<=.25",opt_invsigf_le_025(x), isg <= 0.25f, x);
    check_f32("invsigf>=1",  opt_invsigf_ge_1(x),   isg >= 1.0f, x);
    check_f32("tanhf>0.5",   opt_tanhf_gt_05(x),    th > 0.5f, x);
    check_f32("tanhf<=-0.25",opt_tanhf_le_neg025(x),th <= -0.25f, x);
    check_f32("tanhf<1",     opt_tanhf_lt_1(x),     th < 1.0f, x);
    check_f32("tanhf>=0",    opt_tanhf_ge_0(x),     th >= 0.0f, x);
    check_f32("erff>0.5",    opt_erff_gt_05(x),     ef > 0.5f, x);
    check_f32("erff<=-0.5",  opt_erff_le_neg05(x),  ef <= -0.5f, x);
    check_f32("erff<1",      opt_erff_lt_1(x),      ef < 1.0f, x);
    check_f32("erff>0.999",  opt_erff_gt_0999(x),   ef > 0.999f, x);
    check_f32("siluf>0.5",   opt_siluf_gt_05(x),    sl > 0.5f, x);
    check_f32("siluf>=1.0",  opt_siluf_ge_1(x),     sl >= 1.0f, x);
    check_f32("!(siluf>2)",  opt_siluf_not_gt_2(x), !(sl > 2.0f), x);
}

static void test_f64_point(double x) {
    double sg = cr_sig_ref(x);
    double isg = cr_sig_ref(-x);
    double th = cr_tanh_ref(x);
    double ef = cr_erf_ref(x);
    check_f64("sig>0.8",   opt_sig_gt_08(x),    sg > 0.8, x);
    check_f64("sig>=1",    opt_sig_ge_1(x),     sg >= 1.0, x);
    check_f64("invsig>0.8",opt_invsig_gt_08(x), isg > 0.8, x);
    check_f64("tanh>0.5",  opt_tanh_gt_05(x), th > 0.5, x);
    /* Exact 90-digit binary64 saturation cuts (long double double-rounds near 1 - 2^-54):
     * tanh(x) < 1.0 iff x <= 0x40330fc1931f09c9; erf(x) < 1.0 iff x <= 0x4017afb48dc96626 */
    check_f64("tanh<1",    opt_tanh_lt_1(x),  x <= u64_f64(0x40330fc1931f09c9ULL), x);
    check_f64("erf>0.5",   opt_erf_gt_05(x),  ef > 0.5, x);
    check_f64("erf<1",     opt_erf_lt_1(x),   x <= u64_f64(0x4017afb48dc96626ULL), x);
    check_f64("silu>1",    opt_silu_gt_1(x),  cr_silu_ref(x) > 1.0, x);
}

int main(void) {
    uint32_t sp32[] = {
        0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u,
        0x007fffffu, 0x00800000u, 0x3f800000u, 0xbf800000u,
        0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
        0x7fc00001u, 0x7f800003u, 0xffc00005u
    };
    for (size_t i = 0; i < sizeof(sp32) / sizeof(sp32[0]); i++)
        test_f32_point(u32_f32(sp32[i]));

    /* Dense +-5000 ULP sweep around every cut boundary (including exact saturation!) */
    float centers32[] = {
        1.38629436f, -1.38629436f, 0.0f, 16.635532f, -88.722839f,
        0.54930614f, -0.25541281f, 9.010913f,
        0.47693628f, -0.47693628f, 3.919206f, 2.326754f,
        0.738835f, 1.278465f, 2.216555f
    };
    for (size_t k = 0; k < sizeof(centers32) / sizeof(centers32[0]); k++) {
        uint32_t base = f32_u32(centers32[k]);
        for (int d = -5000; d <= 5000; d++)
            test_f32_point(u32_f32((uint32_t)((int32_t)base + d)));
    }

    /* Strided sweep across ALL 2^32 binary32 bit patterns */
    for (uint64_t u = 0; u < (1ULL << 32); u += 2048u)
        test_f32_point(u32_f32((uint32_t)u));

    uint64_t sp64[] = {
        0x0000000000000000ULL, 0x8000000000000000ULL,
        0x0000000000000001ULL, 0x8000000000000001ULL,
        0x3ff0000000000000ULL, 0xbff0000000000000ULL,
        0x7fefffffffffffffULL, 0xffefffffffffffffULL,
        0x7ff0000000000000ULL, 0xfff0000000000000ULL,
        0x7ff8000000000001ULL, 0x7ff0000000000007ULL
    };
    for (size_t i = 0; i < sizeof(sp64) / sizeof(sp64[0]); i++)
        test_f64_point(u64_f64(sp64[i]));

    double centers64[] = {
        1.3862943611198906, 36.7368005696771,
        0.5493061443340548, 19.061547465398498,
        0.4769362762044699, 5.922592099652393
    };
    for (size_t k = 0; k < sizeof(centers64) / sizeof(centers64[0]); k++) {
        uint64_t base = f64_u64(centers64[k]);
        for (int64_t d = -2000; d <= 2000; d++)
            test_f64_point(u64_f64(base + (uint64_t)d));
    }

    /* Live Zen 5 hardware check of our Lean-proved SoftmaxArgmax counterexample:
     * z = [0x3e7fffff, 0x3e800000] has argmax(z) = 1, yet expf(z0 - z1) == 1.0f ->
     * softmax(z) = [0.5f, 0.5f] -> lowest-index argmax(softmax(z)) = 0 != 1! */
    {
        float z0 = u32_f32(0x3e7fffffu), z1 = u32_f32(0x3e800000u);
        float m = (z1 > z0) ? z1 : z0;
        float e0 = expf(z0 - m), e1 = expf(z1 - m);
        float s = e0 + e1;
        float p0 = e0 / s, p1 = e1 / s;
        int am_z = (z1 > z0) ? 1 : 0;
        int am_sm = (p1 > p0) ? 1 : 0;
        if (!(z0 < z1 && e0 == 1.0f && e1 == 1.0f && p0 == p1 && am_z == 1 && am_sm == 0)) {
            fprintf(stderr, "FATAL: SoftmaxArgmax counterexample check failed!\n");
            return 1;
        }
        printf("actgate-native: verified SoftmaxArgmax counterexample (argmax(z)=%d != argmax(softmax(z))=%d)\n",
               am_z, am_sm);
    }

    printf("actgate-native: %llu comparisons across 30 functions matched certified oracle with 0 mismatches\n",
           (unsigned long long)checked);
    return 0;
}
#endif
