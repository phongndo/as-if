// Walk binary16 payloads in increasing byte-offset order. Both endpoints
// are trusted local states validated by state.py. Only differing halfwords
// are interpreted. No step moves any component outside its two endpoints.
#pragma once

#include <cstdint>
#include <cstdlib>
#include <stdexcept>
#include <vector>

namespace inkling {
using Buffer = std::vector<uint8_t>;

inline int rank(uint16_t h) {
    if ((h & 0x7fff) >= 0x7c00)
        throw std::invalid_argument("nonfinite binary16");
    return h & 0x8000 ? h ^ 0xffff : h ^ 0x8000;
}
inline uint16_t half(int r) { return uint16_t(r ^ (r < 0x8000 ? 0xffff : 0x8000)); }
inline uint16_t word(const Buffer &a, size_t i) { return uint16_t(a[i] | (a[i + 1] << 8)); }

class Path {
    struct Change {
        size_t offset;
        int a, b;
    };
    Buffer start;
    std::vector<Change> changes;
    int64_t length = 0;

  public:
    Path(const Buffer &a, const Buffer &b) : start(a) {
        if (a.size() != b.size() || a.size() % 2 || a.size() > (512u << 20))
            throw std::invalid_argument("binary16 buffer lengths");
        for (size_t i = 0; i < a.size(); i += 2) {
            if (word(a, i) == word(b, i))
                continue;
            Change c{i, rank(word(a, i)), rank(word(b, i))};
            changes.push_back(c);
            length += std::abs(c.b - c.a);
        }
    }
    int64_t size() const { return length; }
    Buffer at(int64_t step) const {
        if (step < 0 || step > length)
            throw std::out_of_range("binary16 path step");
        Buffer out = start;
        for (auto c : changes) {
            if (!step)
                break;
            int d = c.b - c.a;
            int amount = step >= std::abs(d) ? std::abs(d) : int(step);
            uint16_t h = half(c.a + (d < 0 ? -amount : amount));
            out[c.offset] = uint8_t(h);
            out[c.offset + 1] = uint8_t(h >> 8);
            step -= amount;
        }
        return out;
    }
};

// Invariant: predicate(lo) and !predicate(hi). No monotonicity needed.
// Returns a boundary, with no claim about earlier points on the path.
template <typename Predicate> int64_t boundary(int64_t hi, Predicate predicate) {
    if (hi <= 0 || !predicate(0) || predicate(hi))
        throw std::invalid_argument("expected different decisions at endpoints");
    int64_t lo = 0;
    while (lo + 1 < hi) {
        int64_t mid = lo + (hi - lo) / 2;
        if (predicate(mid))
            lo = mid;
        else
            hi = mid;
    }
    return lo;
}
} // namespace inkling
