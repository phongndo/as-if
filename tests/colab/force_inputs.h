// Input words for the one-time linear test and the softened force study.
// Host-side generation only. Keep both the test table and reference
// arithmetic out of the timed kernels.
#pragma once
#include "linear_witness.h"
#include <map>
#include <stdexcept>
#include <vector>

namespace force_inputs {
struct Probe {
    unsigned x, target, first, other;
};

inline std::vector<Probe> probes(bool normals) {
    // Lift a reduced x by powers of four. Include a subnormal only
    // if all shifted-out bits are zero. Its inverse scales by 2^-k.
    constexpr int step = 1 << 23;
    std::map<unsigned, Probe> rows;
    for (auto &entry : linear_witness) {
        for (int k = -75; k <= 63; ++k) {
            int e = int(entry[0] >> 23) + 2 * k;
            if (e > 254 || (normals && e < 1))
                continue;
            unsigned x;
            if (e > 0)
                x = entry[0] + 2 * k * step;
            else {
                unsigned m = step | (entry[0] % step);
                if (e < -22 || (m & ((1u << (1 - e)) - 1)))
                    continue;
                x = m >> (1 - e);
            }
            unsigned g = entry[1] - k * step, y = entry[2] - k * step;
            auto [it, fresh] = rows.emplace(x, Probe{x, y, g, 0});
            if (!fresh) {
                auto &r = it->second;
                if (r.first == g || r.other || r.target != y)
                    throw std::logic_error("bad probe orbit");
                r.other = g;
            }
        }
    }
    std::vector<Probe> out;
    for (auto &p : rows)
        out.push_back(p.second);
    return out;
}

// A 32-bit mixer keeps small consecutive addresses from giving a run
// of nearly identical positions. Repeat the previous position at every
// nonzero multiple of 128, and keep a separate mass per particle.
inline unsigned mix(unsigned x) {
    x ^= x >> 16;
    x *= 0x7feb352d;
    x ^= x >> 15;
    x *= 0x846ca68b;
    return x ^ (x >> 16);
}

inline float component(unsigned seed, unsigned i, unsigned k) {
    if (i && !(i % 128) && k < 3)
        --i;
    const unsigned u = mix(0x9e3779b9u * seed + 4 * i + k);
    int units = k == 3 ? int((u >> 9) + (1 << 23)) : int(u >> 8) - (1 << 23);
    return float(units) * 0x1p-23f;
}
} // namespace force_inputs
