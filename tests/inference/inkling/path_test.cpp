// No model, llama.cpp or device required. The independent order enumerates
// finite negative and then positive binary16 values, with both zero signs.
#include "path.h"

#include <algorithm>
#include <cstdio>

using inkling::Buffer;
static void check(bool ok) {
    if (!ok)
        throw std::logic_error("bad binary16 intervention");
}

template <class Error = std::invalid_argument, class F> static void reject(F f) {
    try {
        f();
    } catch (const Error &) {
        return;
    }
    throw std::logic_error("bad binary16 intervention accepted");
}

int main() {
    // The common 0xffff header must be retained verbatim.
    Buffer a{255, 255, 255, 251, 255, 123}, b{255, 255, 255, 123, 255, 251};
    inkling::Path p(a, b);
    constexpr int last = 2 * 0x7c00 - 1;
    check(p.size() == 2 * last);
    for (int i = 0; i <= last; i++) {
        int h = i < 0x7c00 ? 0xfbff - i : i - 0x7c00;
        Buffer lo = a, hi = a;
        lo[2] = hi[4] = uint8_t(h);
        lo[3] = hi[5] = uint8_t(h >> 8);
        hi[2] = 255;
        hi[3] = 123;
        check(p.at(i) == lo && p.at(2 * last - i) == hi);
    }
    reject<std::out_of_range>([&] { p.at(-1); });
    reject<std::out_of_range>([&] { p.at(p.size() + 1); });
    reject([&] { inkling::Path odd({0}, {0}); });
    reject([&] { inkling::Path short_buffer(a, {}); });
    for (int i = 0; i < 65536; i++) {
        if ((i & 32767) >= 0x7c00) {
            reject([i] { inkling::Path bad({0, 0}, {uint8_t(i), uint8_t(i >> 8)}); });
            reject([i] { inkling::Path bad({uint8_t(i), uint8_t(i >> 8)}, {0, 0}); });
        }
    }
    // Every 16-point decision sequence, including oscillations.
    for (int mask = 0; mask < 65536; mask++) {
        auto f = [mask](int64_t i) {
            check(0 <= i && i <= 15);
            return (mask >> i) & 1;
        };
        if (!f(0) || f(15)) {
            reject([&] { inkling::boundary(15, f); });
        } else {
            int64_t j = inkling::boundary(15, f);
            check(f(j) && !f(j + 1));
        }
    }
    // A 48-slot V path can be longer than the 32-bit index range.
    constexpr int64_t cut = (int64_t(1) << 34) + 7;
    check(inkling::boundary(int64_t(1) << 36, [](int64_t i) { return i <= cut; }) == cut);
    std::puts("Inkling finite half steps and nonmonotone boundary controls passed");
}
