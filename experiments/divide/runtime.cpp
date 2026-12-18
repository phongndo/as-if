// One binary64 threshold per call. Include dispatch and all setup in
// the measurement. The reference divides at the input precision.
#include "plan.h"
#include "promote.h"
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <type_traits>

namespace {
enum Method { stock, floor_only, wide, split, mixed, checked };

template<Method method, class T>
inline void run(const T *__restrict a, const T *__restrict b, uint8_t *__restrict out,
                size_t n, double threshold) {
    constexpr bool single = std::is_same_v<T, float>;
    using Word = std::conditional_t<single, uint32_t, uint64_t>;
    constexpr unsigned frac = single ? 23 : 52;
    constexpr Word sign = Word{1} << (8*sizeof(T)-1);
    constexpr Word one = Word{single ? 127 : 1023} << frac;
    constexpr Word fraction = (Word{1} << frac)-1;
    auto bits = [](T f) { return std::bit_cast<Word>(f); };
    auto real = [](Word w) { return std::bit_cast<T>(w); };
    auto original = [&] {
        for (size_t i = 0; i < n; ++i) out[i] = a[i] / b[i] > threshold;
    };
    if constexpr (method == stock) return original();
    auto u = std::bit_cast<uint64_t>(threshold);
    if constexpr (single)
        if (!promote_range(u)) return original();
    Word c = single ? promote_floor(u) : u;
    T cutoff = real(c);
    if constexpr (method == floor_only) {
        static_assert(single);
        for (size_t i = 0; i < n; ++i) out[i] = a[i] / b[i] > cutoff;
        return;
    }

    // Transfer the sign of b to a. Each test takes the adjusted numerator,
    // the unsigned denominator magnitude and its interchange word.
    auto loop = [&](auto test) {
        for (size_t i = 0; i < n; ++i) {
            Word y = bits(b[i]);
            Word v = y & (sign-1);
            out[i] = test(real(bits(a[i]) ^ (y & sign)), real(v), v);
        }
    };
    if constexpr (method == wide) {
        static_assert(single);
        double midpoint = std::bit_cast<double>(promote_mid(u));
        return loop([&](T x, T d, Word) { return double(x) > double(d)*midpoint; });
    }
    if (c && c <= one && (c & fraction) == 0) {
        T scale = real(2*one-c);
        return loop([&](T x, T d, Word) { return x*scale > d; });
    }
    div_plan plan;
    if (!(single ? plan32(c, &plan) : plan64(c, &plan))) return original();
    T up = real(plan.up), down = real(plan.down), neg = -real(plan.m);
    Word cut = plan.cut, delta = Word(plan.k) << frac;
    if constexpr (method == split) {
        return loop([&](T x, T d, Word v) {
            T den = v < cut ? d : d*down;
            return std::fma(neg, den, v < cut ? x*up : x) > den;
        });
    }
    if constexpr (method == checked) {
        // One test for the row. Both signs and every nonfinite category
        // remain permitted. A failed check uses the per-lane selects.
        unsigned bad = 0;
        for (size_t i = 0; i < n; ++i) bad |= (bits(b[i]) & (sign-1)) < cut;
        if (!bad) return loop([&](T x, T d, Word v) {
            return std::fma(-cutoff, d, x) > real(v-delta);
        });
    }
    loop([&](T x, T d, Word v) {
        return std::fma(v < cut ? neg : -cutoff, d, v < cut ? x*up : x) >
               real(v < cut ? v : v-delta);
    });
}
} // namespace

#define INSTANCE(w,t,label,method)                                              \
    extern "C" void label##_row##w(const t *a, const t *b, uint8_t *dest,      \
                                    size_t n, double threshold) {               \
        run<method>(a, b, dest, n, threshold);                                 \
    }

#define COMMON(w,t)                                                             \
    INSTANCE(w, t, stock, stock)                                                \
    INSTANCE(w, t, split, split)                                                \
    INSTANCE(w, t, mixed, mixed)                                                \
    INSTANCE(w, t, checked, checked)

COMMON(32, float)
COMMON(64, double)
INSTANCE(32, float, floor, floor_only)
INSTANCE(32, float, wide, wide)
