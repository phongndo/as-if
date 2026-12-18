#ifndef AS_IF_NMS_ORDER_H
#define AS_IF_NMS_ORDER_H

#include <immintrin.h>
#include <array>
#include <cstdint>

namespace asif_nms {

// The proposal network already emits descending scores. A successful
// check certifies the stable order even with ties. NaNs fail the ordered
// comparison. Both loads in each full block are within the input.
inline bool descending(const float *scores, int64_t n) {
    int64_t i = 0;
    for (; i+16 < n; i += 16) {
        auto a = _mm512_loadu_ps(scores+i);
        auto b = _mm512_loadu_ps(scores+i+1);
        if (_mm512_cmp_ps_mask(a, b, _CMP_GE_OQ) != 0xffff) return false;
    }
    for (; i+1 < n; ++i)
        if (!(scores[i] >= scores[i+1])) return false;
    return true;
}

// Reuse the exact same permutation-taking scans in both arms. Bound
// the table size and keep the ordinary library sort for larger calls.
alignas(64) inline constexpr auto identity = [] {
    std::array<int64_t, 1024> ids{};
    for (int64_t i = 0; i < 1024; ++i) ids[i] = i;
    return ids;
}();

}  // namespace asif_nms
#endif
