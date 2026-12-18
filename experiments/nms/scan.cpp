// AVX-512 scans of score-sorted boxes. See AsIf.NMS.{correct,backwards_correct}
// and AsIf.NMS.IoU.verified for the selection rules and arithmetic.
#include "scan.h"
#include <immintrin.h>
#include <algorithm>
#include <cstdlib>
#include <memory>

namespace asif_nms {
namespace {

constexpr int lanes = 16;

struct Box {
    float x1, y1, x2, y2, area;
};

struct Vector {
    __m512 x1, y1, x2, y2, area;
    explicit Vector(Box b)
        : x1(_mm512_set1_ps(b.x1)), y1(_mm512_set1_ps(b.y1)),
          x2(_mm512_set1_ps(b.x2)), y2(_mm512_set1_ps(b.y2)), area(_mm512_set1_ps(b.area)) {}
    explicit Vector(const struct Panel &);
};

struct alignas(64) Panel {
    float x1[lanes], y1[lanes], x2[lanes], y2[lanes], area[lanes];
    Box get(int i) const { return {x1[i], y1[i], x2[i], y2[i], area[i]}; }
    void put(int i, Box b) {
        x1[i] = b.x1;
        y1[i] = b.y1;
        x2[i] = b.x2;
        y2[i] = b.y2;
        area[i] = b.area;
    }
};

Vector::Vector(const Panel &p)
    : x1(_mm512_load_ps(p.x1)), y1(_mm512_load_ps(p.y1)), x2(_mm512_load_ps(p.x2)),
      y2(_mm512_load_ps(p.y2)), area(_mm512_load_ps(p.area)) {}

// x86 MINPS/MAXPS select the second source on ties and unordered
// comparisons. std::min/max select the first. Keep the anchor first
// in C++ in both scans, even when the candidate is broadcast.
inline __m512 extent(__m512 l, __m512 r, __m512 left, __m512 right) {
    __m512 diff = _mm512_sub_ps(_mm512_min_ps(right, r), _mm512_max_ps(left, l));
    return _mm512_max_ps(diff, _mm512_setzero_ps());
}

template<Rule rule>
inline __mmask16 hits(const Vector &anchor, const Vector &candidate, const Choice &c) {
    auto w = extent(anchor.x1, anchor.x2, candidate.x1, candidate.x2);
    auto h = extent(anchor.y1, anchor.y2, candidate.y1, candidate.y2);
    auto i = _mm512_mul_ps(w, h);
    auto s = _mm512_add_ps(anchor.area, candidate.area);
    if constexpr (rule == Rule::half) {
        auto z = _mm512_fmsub_ps(_mm512_set1_ps(3), i, s);
        return _mm512_cmp_ps_mask(z, _mm512_setzero_ps(), _CMP_GT_OQ);
    }
    auto y = _mm512_sub_ps(s, i);
    if constexpr (rule == Rule::twice)
        return _mm512_cmp_ps_mask(_mm512_add_ps(i, i), y, _CMP_GT_OQ);
    auto t = _mm512_set1_ps(std::bit_cast<float>(c.plan.c));
    if constexpr (rule == Rule::residual) {
        auto lo = _mm512_sub_epi32(_mm512_castps_si512(y), _mm512_set1_epi32(c.plan.delta));
        auto z = _mm512_fnmadd_ps(t, y, i);
        return _mm512_cmp_ps_mask(z, _mm512_castsi512_ps(lo), _CMP_GT_OQ);
    }
    auto q = _mm512_div_ps(i, y);
    if constexpr (rule == Rule::cutoff) return _mm512_cmp_ps_mask(q, t, _CMP_GT_OQ);
    auto low = _mm512_cvtps_pd(_mm512_castps512_ps256(q));
    auto high = _mm512_cvtps_pd(_mm512_extractf32x8_ps(q, 1));
    auto threshold = _mm512_set1_pd(c.threshold);
    return _mm512_cmp_pd_mask(low, threshold, _CMP_GT_OQ) |
           (_mm512_cmp_pd_mask(high, threshold, _CMP_GT_OQ) << 8);
}

inline uint16_t active(int64_t count) {
    return count >= lanes ? 0xffff : (1u << count) - 1;
}

template<Rule rule>
__attribute__((noinline)) int64_t forward(const Panel *p, const int64_t *order, int64_t n,
                                          int64_t *keep, Choice choice) {
    auto groups = (n+lanes-1) / lanes;
    auto dead = std::make_unique<uint16_t[]>(groups);
    int64_t count = 0;
    for (int64_t g = 0; g < groups; ++g) {
        uint16_t live = active(n - g*lanes) & ~dead[g];
        while (live) {
            int l = std::countr_zero(live);
            keep[count++] = order[g*lanes + l];
            Vector a(p[g].get(l));
            // Remove this anchor even when it doesn't suppress itself.
            live &= live - 1;
            live &= ~hits<rule>(a, Vector(p[g]), choice);
            for (int64_t j = g+1; j < groups; ++j)
                dead[j] |= hits<rule>(a, Vector(p[j]), choice);
        }
    }
    return count;
}

template<Rule rule>
__attribute__((noinline)) int64_t reverse(Panel *p, const int64_t *order, int64_t n,
                                          int64_t *keep, Choice choice) {
    int64_t count = 0;
    for (int64_t j = 0; j < n; ++j) {
        Box b = p[j/lanes].get(j%lanes);
        Vector candidate(b);
        int64_t k = 0;
        for (; k < count; k += lanes) {
            uint16_t mask = hits<rule>(Vector(p[k/lanes]), candidate, choice);
            if (mask & active(count-k)) break;
        }
        if (k >= count) {
            // count <= j; packing survivors never overwrites a future box.
            p[count/lanes].put(count%lanes, b);
            keep[count++] = order[j];
        }
    }
    return count;
}

}  // namespace

int64_t scan(Schedule schedule, Choice choice, const float *boxes, const int64_t *order,
             int64_t n, int64_t *keep) {
    if (n <= 0 || n > INT32_MAX || choice.rule == Rule::fallback ||
        (schedule != Schedule::forward && schedule != Schedule::reverse)) return -1;
    int64_t groups = (n+lanes-1)/lanes;
    auto p = std::make_unique_for_overwrite<Panel[]>(groups);
    if (n%lanes) p[groups-1] = {};
    bool guard = needs_area(choice.rule);
    for (int64_t j = 0; j < n; ++j) {
        const float *b = boxes + 4*order[j];
        float area = (b[2]-b[0]) * (b[3]-b[1]);
        if (guard && !iou_safe(choice.plan, area)) return -1;
        p[j/lanes].put(j%lanes, {b[0],b[1],b[2],b[3],area});
    }
    auto run = [&]<Rule rule>() {
        if (schedule == Schedule::forward) return forward<rule>(p.get(), order, n, keep, choice);
        return reverse<rule>(p.get(), order, n, keep, choice);
    };
    switch (choice.rule) {
        case Rule::promote: return run.template operator()<Rule::promote>();
        case Rule::cutoff: return run.template operator()<Rule::cutoff>();
        case Rule::twice: return run.template operator()<Rule::twice>();
        case Rule::half: return run.template operator()<Rule::half>();
        case Rule::residual: return run.template operator()<Rule::residual>();
        default: std::abort();
    }
}

}  // namespace asif_nms
