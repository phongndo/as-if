/* Independent ascending signed-integer enumeration. No kernel includes.
 * In this small range nonzero MPFR results remain normal binary32.
 * Check that explicitly at conversions, and check the two cuts using
 * the original 24-bit products rather than the analytic formula. */
#include <fenv.h>
#include <float.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint32_t challenge(float, float, float, float, float, int);

#define RN MPFR_RNDN
enum { N = 1 << 24, GAP = 1843165 * 16, BOUND = 16 * N };

static mpfr_t coeff[8], factor, inv, log2e, half, threshold, f, square, g, h, u, v,
              sum, alt, p, q, exact, total, target, source, bound;

static void constant(mpfr_t dest, uint32_t word) {
    /* Positive normal inputs. Construct without a floating conversion. */
    unsigned exp = word>>23;
    uint32_t m = (word&0x7fffffu) | (1u<<23);
    if (!exp || exp>=255 || mpfr_set_ui_2exp(dest,m,(long)exp-150,RN)) exit(1);
}

static void initialize(void) {
    const uint32_t c[] = {0x3f800000,0x3f317218,0x3e75fdf0,0x3d635847,
                          0x3c1d955b,0x3aaec3ff,0x39218499,0x377febc9};
    for (int i=0; i<8; ++i) {
        mpfr_init2(coeff[i],24);
        constant(coeff[i],c[i]);
    }
    mpfr_inits2(24,factor,inv,log2e,half,threshold,f,square,g,h,u,v,sum,alt,p,q,
                total,target,source,bound,(mpfr_ptr)0);
    mpfr_init2(exact,128);
    constant(log2e,0x3fb8aa3b);
    constant(threshold,0x3f666666);
    constant(half,0x3f000000);
    constant(factor,0x3f4ccccd);
    mpfr_ui_div(inv,1,factor,RN);
}

static void normal(mpfr_t x) {
    if (!(mpfr_zero_p(x) || (mpfr_regular_p(x) && mpfr_get_exp(x)>=-125 &&
                             mpfr_get_exp(x)<=128))) exit(1);
}

static long term(int a, mpfr_t out, float *input, int negative) {
    if (mpfr_set_si_2exp(source,a,-24,RN)) exit(1);
    if (!a && negative) mpfr_set_zero(source,-1);
    *input = mpfr_get_flt(source,RN);
    mpfr_mul(f,source,inv,RN);
    mpfr_mul(f,f,log2e,RN);
    mpfr_add(g,f,half,RN);
    long t = mpfr_get_si(g,MPFR_RNDD);
    mpfr_sub_si(f,f,t,RN);
    normal(f);
    /* f has magnitude in [2^-24,1] when nonzero. Every polynomial
     * stage is far from underflow. The integer exponents are small. */
    if (!mpfr_zero_p(f) && (mpfr_get_exp(f)<-23 || mpfr_get_exp(f)>1)) exit(1);
    mpfr_mul(square,f,f,RN);
    mpfr_fma(out,coeff[7],f,coeff[6],RN);
    for (int i=5; i>=3; i-=2) {
        mpfr_fma(h,coeff[i],f,coeff[i-1],RN);
        mpfr_fma(out,out,square,h,RN);
    }
    mpfr_fma(out,out,f,coeff[1],RN);
    mpfr_fma(out,out,f,coeff[0],RN);
    return t;
}

static int before(uint32_t k) {
    if (mpfr_set_ui_2exp(target,k,-24,RN)) exit(1);
    mpfr_mul(target,target,total,RN);
    return mpfr_less_p(target,p);
}

static unsigned counts[8], checked, min_count=N, max_count;
static void verify(int x, int negative) {
    float a,b;
    long m=term(x,u,&a,negative), n=term(x-GAP,v,&b,negative);
    long peak=m>n?m:n;
    mpfr_mul_2si(u,u,m-peak,RN);
    mpfr_mul_2si(v,v,n-peak,RN);
    normal(u);
    normal(v);
    if (mpfr_add(exact,u,v,RN)) exit(1);
    mpfr_div(bound,u,exact,RN);
    mpfr_add(sum,u,v,RN);
    mpfr_div(alt,u,sum,RN);
    mpfr_ui_div(g,1,sum,RN);
    mpfr_mul(p,u,g,RN);
    mpfr_mul(q,v,g,RN);
    normal(p);
    normal(q);
    if (mpfr_cmp_d(p,0.89)<0 || mpfr_cmp_d(q,0.09)<0 || mpfr_cmp(q,p)>=0)
        exit(1);
    int erased=mpfr_cmp(p,threshold)>=0;
    int direct=mpfr_cmp(alt,threshold)>=0;
    int ratio=mpfr_cmp(bound,threshold)>=0;
    uint32_t k=challenge(a,b,mpfr_get_flt(p,RN),mpfr_get_flt(q,RN),mpfr_get_flt(alt,RN),ratio);
    mpfr_add(total,p,q,RN);
    if (!k || k>N || (erased ? k!=N : (!before(k-1) || before(k)))) {
        fprintf(stderr,"bad grid cut %u at x=%d/2^24\n",k,x);
        exit(1);
    }
    if (k<N && N-k<min_count) min_count=N-k;
    if (N-k>max_count) max_count=N-k;
    ++checked;
    ++counts[4*erased+2*direct+ratio];
}

static int representable(int x) {
    unsigned d = (unsigned)abs(x);
    if (d<N) return 1;
    unsigned trailing = 8*sizeof(unsigned)-__builtin_clz(d)-24;
    return (d&((1u<<trailing)-1))==0;
}

int main(int argc, char **argv) {
    if (FLT_RADIX!=2 || FLT_MANT_DIG!=24 || fegetround()!=FE_TONEAREST) return 1;
    initialize();
    if (argc==2 && !strcmp(argv[1],"--control")) {
        for (int x=1-BOUND; x<BOUND+GAP; x+=103)
            if (representable(x) && representable(x-GAP)) verify(x,0);
    } else if (argc==1) {
        for (int x=1-BOUND; x<BOUND+GAP; ++x) {
            if (!representable(x) || !representable(x-GAP)) continue;
            verify(x,0);
            if (x==0 || x==GAP) verify(x,1);
        }
        if (checked!=73015823u) return 1;
    } else return 2;
    printf("MPFR %s %u %u %u",mpfr_get_version(),checked,min_count,max_count);
    for (unsigned i=0; i<8; ++i) printf(" %u",counts[i]);
    return puts("")<0 || fflush(stdout);
}
