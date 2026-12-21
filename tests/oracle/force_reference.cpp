// Portable CPU reconstruction of direct force words. The independent
// Python replay also checks the raw binary32 inputs. Use explicit FMA,
// widen only for the direct reciprocal root, and check both adjacent
// midpoint inequalities on the sampled path before using each value.
#include "../colab/force_inputs.h"
#include "../colab/root_oracle.h"
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>

namespace {
using namespace force_inputs;
static_assert(std::numeric_limits<float>::is_iec559 && std::numeric_limits<double>::is_iec559 &&
              sizeof(float) == 4 && sizeof(double) == 8);

void check(bool ok, const char *stage) {
    if (!ok) {
        std::fprintf(stderr, "force CPU failed at %s\n", stage);
        std::exit(1);
    }
}

unsigned word(float v) {
    unsigned u;
    std::memcpy(&u, &v, 4);
    return u;
}

float value(unsigned u) {
    float v;
    std::memcpy(&v, &u, 4);
    return v;
}

void controls(bool normals) {
    auto rows = probes(normals);
    unsigned last = 0, n = 0, edge = 0;
    for (auto p : rows) {
        check(last < p.x && root_oracle::valid(p.x, p.target), "probe ordering or root");
        last = p.x;
        for (unsigned seed : {p.first, p.other}) {
            if (!seed)
                continue;
            check(root_oracle::seed(p.x, seed, 10) && !root_oracle::seed(p.x, seed, 7),
                  "unexpected seed bounds");
            float x = value(p.x), g = value(seed);
            float s = x * g, t = std::fma(-s, g, 1.f);
            float r = std::fma(-std::fma(x, g, -s), g, t);
            check(word(std::fma(g, std::fma(0.5f, r, 0x1.4p-48f), g)) + 1 == p.target,
                  "expected one-step deficit");
            check(word(std::fma(g * r, std::fma(t, 0.4375f, 0.5f), g)) == p.target,
                  "nearest correction");
            if (p.x == 0x407ffffe && seed == 0x3effffff) {
                check(word(std::fma(g * r, std::fma(t, 0.375f, 0.5f), g)) + 1 == p.target,
                      "missing 3/8 failure");
                ++edge;
            }
            ++n;
        }
    }
    check(rows.size() == (normals ? 762u : 767u) && n == (normals ? 1143u : 1152u) && edge == 1,
          "probe totals");
}

struct Body {
    float x, y, z, mass;
};
struct Acceleration {
    float x, y, z;
};
static_assert(sizeof(Body) == 16 && sizeof(Acceleration) == 12);

template <bool full> Acceleration sum(const std::vector<Body> &src, unsigned i) {
    Body a = src[i];
    Acceleration result{};
    for (auto b : src) {
        float dx = b.x - a.x, dy = b.y - a.y, dz = b.z - a.z;
        float d = std::fma(dx, dx, std::fma(dy, dy, std::fma(dz, dz, 0x1p-12f)));
        float g = float(1.0 / std::sqrt(double(d)));
        if constexpr (!full)
            check(root_oracle::valid(word(d), word(g)), "single-rounding reference");
        float scale = ((g * g) * g) * b.mass;
        result.x = std::fma(scale, dx, result.x);
        result.y = std::fma(scale, dy, result.y);
        result.z = std::fma(scale, dz, result.z);
    }
    check(std::isfinite(result.x) && std::isfinite(result.y) && std::isfinite(result.z),
          "finite acceleration");
    return result;
}

template <bool full> void write_frame(std::FILE *out, unsigned n, unsigned seed) {
    std::vector<Body> src;
    for (unsigned i = 0; i < n; ++i)
        src.push_back({component(seed, i, 0), component(seed, i, 1), component(seed, i, 2),
                       component(seed, i, 3)});
    const unsigned header[] = {n, seed};
    check(std::fwrite(header, 4, 2, out) == 2, "header");
    check(std::fwrite(src.data(), sizeof(Body), n, out) == n, "inputs");
    if constexpr (full) {
        std::vector<Acceleration> result(n);
        for (unsigned i = 0; i < n; ++i)
            result[i] = sum<true>(src, i);
        check(std::fwrite(result.data(), sizeof(Acceleration), n, out) == n, "outputs");
    } else {
        for (unsigned i : {0u, 1u, 2u, 31u, 32u, 63u, 127u, 128u, 129u, 255u, 256u, 257u, n / 2 - 1,
                           n / 2, n - 2, n - 1}) {
            auto v = sum<false>(src, i);
            check(std::fwrite(&v, sizeof v, 1, out) == 1, "sample");
        }
    }
    check(!std::fflush(out), "flush");
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 3 || (std::strcmp(argv[1], "--sample") && std::strcmp(argv[1], "--full")))
        return 2;
    bool full = !std::strcmp(argv[1], "--full");
    check(std::fegetround() == FE_TONEAREST, "rounding mode");
    controls(false);
    controls(true);
    std::puts(
        "Linear probes rejected 1152 forbidden pairs from 767 inputs and 1143 from 762 normals");
    auto *out = std::fopen(argv[2], "wb");
    check(out != nullptr, "open");
    for (unsigned seed : {11u, 29u, 47u})
        for (unsigned n : {4096u, 20480u, 40960u}) {
            if (full)
                write_frame<true>(out, n, seed);
            else
                write_frame<false>(out, n, seed);
        }
    check(!std::fclose(out), "close");
    std::printf("Direct force CPU %s complete\n", full ? "full" : "sample");
}
