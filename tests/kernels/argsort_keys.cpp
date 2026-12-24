/*
 * The key of radixargsort.hpp has the order of NumPy's own comparison. tests/kernels/argsort.py
 * compiles this with the headers of the patched tree.
 *
 * For 32 bits it walks all 2^32 words in the order of their values. Neighbours must compare as
 * expected, and then all pairs do. For 64 bits it draws pairs, many of them close to each other
 * or to the ends of the ranges.
 */
#define NPY_NO_DEPRECATED_API NPY_API_VERSION
#include "npy_sort.h"
#include "npysort_common.h"
#include "numpy_tag.hpp"
#include "timsort.hpp"
#include "radixargsort.hpp"

#include <cstdio>
#include <random>

template <typename Tag, bool reverse, typename U>
static int
by_value(U a, U b)
{
    typename Tag::type x, y;
    memcpy(&x, &a, sizeof(x));
    memcpy(&y, &b, sizeof(y));
    return npy::cmp<Tag, reverse>(x, y) ? -1 : npy::cmp<Tag, reverse>(y, x);
}

template <typename Tag, bool reverse, typename U>
static int
by_key(U a, U b)
{
    typename Tag::type x, y;
    memcpy(&x, &a, sizeof(x));
    memcpy(&y, &b, sizeof(y));
    const auto p = radix_key<Tag, reverse>(x), q = radix_key<Tag, reverse>(y);
    return p < q ? -1 : p > q;
}

struct walk {
    long words = 0, wrong = 0;
    npy_uint32 last = 0;

    /* The next word, and how the last one must compare with it. */
    template <typename Tag, bool reverse>
    void step(npy_uint32 word, int want)
    {
        if (words++ > 0) {
            wrong += by_value<Tag, reverse>(last, word) != want ||
                     by_key<Tag, reverse>(last, word) != want;
        }
        last = word;
    }
};

template <typename Tag, bool reverse>
static long
all_words(const char *name)
{
    constexpr npy_uint32 sign = 0x80000000u, inf = 0x7f800000u;
    constexpr int next = reverse ? 1 : -1;
    walk w;
    if constexpr (std::is_base_of_v<npy::floating_point_tag, Tag>) {
        for (npy_uint32 m = inf + 1; m-- > 0;) {
            w.step<Tag, reverse>(m | sign, next);
        }
        for (npy_uint32 m = 0; m <= inf; ++m) {
            w.step<Tag, reverse>(m, m == 0 ? 0 : next); /* -0 equals +0 */
        }
        /* every NaN after both infinities, and equal to the one before */
        const npy_uint32 nan = inf + 1;
        w.wrong += by_value<Tag, reverse>(inf | sign, nan) != -1 ||
                   by_key<Tag, reverse>(inf | sign, nan) != -1;
        w.last = inf;
        for (npy_uint32 m = nan; m < sign; ++m) {
            w.step<Tag, reverse>(m, m == nan ? -1 : 0);
            w.step<Tag, reverse>(m | sign, 0);
        }
    }
    else {
        const npy_uint32 low = std::is_signed_v<typename Tag::type> ? sign : 0;
        for (npy_uint64 i = 0; i >> 32 == 0; ++i) {
            w.step<Tag, reverse>((npy_uint32)i ^ low, next);
        }
    }
    printf("%s %s: %ld words, %ld wrong\n", name,
           reverse ? "descending" : "ascending", w.words, w.wrong);
    return w.wrong + (w.words != 1l << 32);
}

template <typename Tag, bool reverse>
static long
some_pairs(const char *name)
{
    constexpr npy_uint64 sign = 1ull << 63, inf = 0x7ff0000000000000ull;
    constexpr npy_uint64 edges[] = {0, inf, 1ull << 52, sign, sign | inf};
    std::mt19937_64 draw(7);
    long wrong = 0, pairs = 40000000;
    for (long i = 0; i < pairs; ++i) {
        npy_uint64 a = draw(), b = draw();
        if (i % 4 == 1) {
            b = a + b % 5 - 2;
        }
        if (i % 4 >= 2) {
            a = edges[a % 5] + a / 5 % 5 - 2;
        }
        if (i % 4 == 3) {
            b = edges[b % 5] + b / 5 % 5 - 2;
        }
        wrong += by_value<Tag, reverse>(a, b) != by_key<Tag, reverse>(a, b);
    }
    printf("%s %s: %ld pairs, %ld wrong\n", name,
           reverse ? "descending" : "ascending", pairs, wrong);
    return wrong;
}

int
main()
{
    long wrong = 0;
    wrong += all_words<npy::float_tag, false>("float32");
    wrong += all_words<npy::float_tag, true>("float32");
    wrong += all_words<npy::int_tag, false>("int32");
    wrong += all_words<npy::int_tag, true>("int32");
    wrong += all_words<npy::uint_tag, false>("uint32");
    wrong += all_words<npy::uint_tag, true>("uint32");
    wrong += some_pairs<npy::double_tag, false>("float64");
    wrong += some_pairs<npy::double_tag, true>("float64");
    wrong += some_pairs<npy::long_tag, false>("int64");
    wrong += some_pairs<npy::long_tag, true>("int64");
    wrong += some_pairs<npy::ulong_tag, false>("uint64");
    wrong += some_pairs<npy::ulong_tag, true>("uint64");
    wrong += some_pairs<npy::datetime_tag, false>("datetime64");
    wrong += some_pairs<npy::datetime_tag, true>("datetime64");
    return wrong != 0;
}
