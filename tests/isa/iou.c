/* Feed the rounded geometry, quotient and comparison to the Lean model.
 * The independent integer divider sees the recorded intersection and
 * denominator. It never uses the residual or the fused half test. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "../llvm/divide_oracle.h"
#include "../../experiments/nms/iou.h"

#define F(x) __builtin_bit_cast(float, (uint32_t)(x))
#define U(x) __builtin_bit_cast(uint32_t, (float)(x))
#define D(x) __builtin_bit_cast(double, (uint64_t)(x))
#define W(x) __builtin_bit_cast(uint64_t, (double)(x))
#define TARGET __attribute__((target("fma"), noinline))

struct box { float l, t, r, b; };

static float min2(float x, float y) { return y < x ? y : x; }
static float max2(float x, float y) { return x < y ? y : x; }
static float area(struct box x) { return (x.r-x.l)*(x.b-x.t); }

static TARGET int check(struct box a, struct box b, double t) {
    float first = area(a), second = area(b);
    float w = max2(0, min2(a.r,b.r) - max2(a.l,b.l));
    float h = max2(0, min2(a.b,b.b) - max2(a.t,b.t));
    float i = w*h, s = first+second, y = s-i, q = i/y;
    int stock = q > t;
    struct iou_plan p = {0};
    int accept = iou_plan32(t,&p);
    int safe = accept && iou_safe(p,first) && iou_safe(p,second);
    int opt = safe ? (p.c == 0x3f000000 ? iou_half(i,s) : iou_residual(p,i,s)) : stock;
    uint32_t want = quotient(formats[2], U(i), U(y));
    if (stock != opt || ordered_gt(formats[3],extend32(want),W(t)) != stock ||
        (safe && (U(i) > U(first) || U(i) > U(second) ||
                  U(y) < p.limit || U(y) > 0x7f800000))) {
        fprintf(stderr, "iou: i=%08x s=%08x y=%08x t=%016" PRIx64 "\n", U(i),U(s),U(y),W(t));
        return 0;
    }
    printf("%u %u %u %u %u %u %u %u %" PRIu64 " %u %u %u %u %u %u %u %d %d %d\n",
           U(a.l),U(a.t),U(a.r),U(a.b),U(b.l),U(b.t),U(b.r),U(b.b),W(t),
           U(first),U(second),U(i),U(s),U(y),U(q),p.c,accept,safe,stock);
    return 1;
}

/* Around 3*I use the last float below the exact boundary and its
 * successor. Binary64 represents 3*I exactly for every finite I here.
 * Replace an impossible finite S < 2*I by +infinity. */
static TARGET int sweep(void) {
    const uint32_t inf = 0x7f800000;
    uint64_t rounded_false = 0, valid = 0;
    for (uint32_t u = 0; u < inf; ++u) {
        float i = F(u);
        double exact = 3.0 * (double)i;
        float approx = (float)exact;
        uint32_t lo = U(approx) - (u && (double)approx >= exact);
        for (uint32_t k = 0; k < 2; ++k) {
            float s = F(lo+k);
            if ((double)s < 2.0*(double)i) s = F(inf);
            else ++valid;
            int want = exact > (double)s;
            int stock = i / (s-i) > 0.5f;
            if (stock != want || iou_half(i,s) != want) {
                fprintf(stderr, "half: i=%08x s=%08x\n",u,U(s));
                return 1;
            }
            rounded_false += (approx > s) != want;
        }
    }
    printf("iou: 2139095040 finite positive-sign intersections x two half boundaries, "
           "%" PRIu64 " unmodified, %" PRIu64 " rounded-triple failures\n",valid,rounded_false);
    return rounded_false == 0;
}

static TARGET int wide(uint64_t *state) {
    uint64_t inf = formats[3].inf;
    for (unsigned j = 0; j < 1048576; ++j) {
        uint64_t u = draw(state) % inf;
        if (j < 16) u = edge(formats[3],j) % inf;
        double i = D(u);
        uint64_t mid = W(3.0*i);
        uint64_t v = mid + (j%3) - 1;
        if (v > inf || D(v) < 2.0*i) v = inf;
        double s = D(v);
        double y = s-i;
        int q = i/y > 0.5;
        if (q != (__builtin_fma(3.0,i,-s) > 0) ||
            q != ordered_gt(formats[3],quotient(formats[3],u,W(y)),W(0.5))) {
            fprintf(stderr, "half64: i=%016" PRIx64 " s=%016" PRIx64 "\n",u,v);
            return 0;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (!__builtin_cpu_supports("fma")) {
        puts("skip");
        return argc != 1;
    }
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 2 && !strcmp(argv[1],"--all")) return sweep();
    if (argc != 1) return 2;
    uint64_t state = UINT64_C(0x33bd903b58b87d19);
    if (!wide(&state)) return 1;
    for (unsigned j = 0; j < 8192; ++j) {
        double t = j%4 == 0 ? 0.5 : j%4 == 1 ? 0.7 : j%4 == 2 ? 0.3 : 0.9;
        struct box a, b;
        if (j < 1024) {
            a = (struct box){0,0,F(edge(formats[2],j/32)),1};
            b = (struct box){0,0,F(edge(formats[2],j)),1};
            if (j%7 == 0) t = D(edge(formats[3],j/7));
        } else if (j < 2048) {
            float v[8];
            for (int k = 0; k < 8; ++k) v[k] = F(draw(&state));
            a = (struct box){v[0],v[1],v[2],v[3]};
            b = (struct box){v[4],v[5],v[6],v[7]};
            if (j%5 == 0) t = D(draw(&state));
        } else if (j < 5120) {
            uint32_t u = draw(&state) % 0x7e800000;
            if (j == 2048) u = 0x3f800003;
            float i = F(u);
            float s = F(U(3.0f*i) + (j%3) - 1);
            if (j == 2048) s = F(0x40400004);
            float half = 0.5f*s;
            a = (struct box){0,0,half,1};
            b = (struct box){i-half,0,i,1};
            t = D(UINT64_C(0x3fe0000000000000) + (draw(&state) & 0x1fffffff));
        } else if (j < 7168) {
            uint32_t n = 25 + j%127;
            uint32_t c = (n<<23) | (draw(&state) & 0x7fffff);
            t = D(extend32(c) + (draw(&state) & 0x1fffffff));
            uint32_t limit = (152-n)<<23;
            a = (struct box){0,0,F(limit + (j%3) - 1),1};
            b = (struct box){0,0,F(limit + (draw(&state)&0x7fffff)),1};
        } else {
            float y = F((draw(&state) % 0x6f000000) + 0x0e000000);
            float x = F(U((double)y*t) + (j%5) - 2);
            a = (struct box){0,0,y,1};
            b = (struct box){0,0,x,1};
        }
        if (!check(a,b,t)) return 1;
    }
    return ferror(stdout);
}
