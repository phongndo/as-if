// Shared T4 experiment. See benchmarks/direct-cuda-plan.md.
#include "direct_root.cuh"
#include "pilot.cuh"
#include "root_oracle.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstring>
#include <random>
#include <vector>

namespace {
using namespace pilot;
using namespace asif_direct;
constexpr int threads = 256, parallel = 1 << 18, stride = 1 << 23;

enum Arm { Native, Late, Fast, Linear, Wide, Staged, G, GN, Number };
constexpr const char *names[Number] = {"native", "late",   "normal", "linear",
                                       "wide",   "staged", "g",      "gn"};
enum Task { Four, One, Map, Mixed, Unit };
constexpr const char *tasks[] = {"four", "one", "map", "mixed", "unit"};

template <Arm arm> __device__ __forceinline__ float evaluate(float x) {
    if constexpr (arm == Native)
        return __frsqrt_rn(x);
    if constexpr (arm == Late)
        return root<>(x);
    if constexpr (arm == Fast)
        return root<true>(x);
    if constexpr (arm == Wide)
        return __double2float_rn(__drcp_rn(__dsqrt_rn((double)x)));
    if constexpr (arm == Staged)
        return __frcp_rn(__fsqrt_rn(x));
    if constexpr (arm == G)
        return estimate<false>(x);
    if constexpr (arm == GN)
        return estimate<true>(x);
    // Empirical candidate. The PTX estimate bound alone is insufficient.
    float g = estimate<false>(x);
    float s = __fmul_rn(x, g);
    float t = __fmaf_rn(-s, g, 1.0f);
    float e = __fmaf_rn(x, g, -s);
    float r = __fmaf_rn(-e, g, t);
    return __fmaf_rn(g, __fmaf_rn(0.5f, r, 0x1.4p-48f), g);
}

template <Arm arm> __global__ void pointwise(const float *x, float *y) {
    unsigned i = threadIdx.x + blockDim.x * blockIdx.x;
    y[i] = evaluate<arm>(x[i]);
}

template <Arm arm, int lanes> __global__ void chain(const float *x, float *y) {
    unsigned i = threadIdx.x + blockDim.x * blockIdx.x;
    float v[lanes];
#pragma unroll
    for (int j = 0; j < lanes; j++)
        v[j] = x[i + j * parallel];
#pragma unroll 1
    for (int k = 0; k < 256 / lanes; k++) {
#pragma unroll
        for (int j = 0; j < lanes; j++)
            v[j] = evaluate<arm>(v[j]);
    }
#pragma unroll
    for (int j = 0; j < lanes; j++)
        y[i + j * parallel] = v[j];
}

template <Arm arm> __global__ void normalize(const float *x, float *y, int n) {
    int i = threadIdx.x + blockDim.x * blockIdx.x;
    float a = x[i], b = x[i + n], c = x[i + 2 * n];
    float t = __fadd_rn(__fmul_rn(a, a), __fmul_rn(b, b));
    float z = evaluate<arm>(__fadd_rn(t, __fmul_rn(c, c)));
    y[i] = __fmul_rn(a, z);
    y[i + n] = __fmul_rn(b, z);
    y[i + 2 * n] = __fmul_rn(c, z);
}

template <Arm arm> void launch(Task task, int n, const float *x, float *y) {
    if constexpr (arm <= Wide) {
        if (task == Four)
            return chain<arm, 4><<<parallel / threads, threads>>>(x, y);
        if (task == One)
            return chain<arm, 1><<<parallel / threads, threads>>>(x, y);
        if (task == Unit)
            return normalize<arm><<<n / threads, threads>>>(x, y, n);
    }
    pointwise<arm><<<n / threads, threads>>>(x, y);
}
using Launch = void (*)(Task, int, const float *, float *);
constexpr Launch run[Number] = {launch<Native>, launch<Late>,   launch<Fast>, launch<Linear>,
                                launch<Wide>,   launch<Staged>, launch<G>,    launch<GN>};

__global__ void generate(float *x, unsigned base) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    // Index zero in the subnormal partition is outside the experiment.
    unsigned w = base + i;
    x[i] = __uint_as_float(w ? w : 1);
}

struct Counts {
    unsigned seen, wrong, first, tight;
};

__global__ void inspect(const float *x, const float *y, unsigned base, Counts *c, bool is_seed,
                        bool mutate) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned w = base + i, result = __float_as_uint(y[i]) ^ unsigned(mutate);
    bool active = w != 0 && __float_as_uint(x[i]) == w;
    bool bad =
        active && !(is_seed ? root_oracle::seed(w, result, 10) : root_oracle::valid(w, result));
    bool loose = active && is_seed && !root_oracle::seed(w, result, 7);
    int n = __syncthreads_count(active);
    int m = __syncthreads_count(bad);
    int t = __syncthreads_count(loose);
    if (!threadIdx.x) {
        atomicAdd(&c->seen, (unsigned)n);
        if (m)
            atomicAdd(&c->wrong, (unsigned)m);
        if (t)
            atomicAdd(&c->tight, (unsigned)t);
    }
    unsigned mask = __ballot_sync(0xffffffffu, bad);
    if (mask && (threadIdx.x % 32) == 0)
        atomicMin(&c->first, w + __ffs(mask) - 1);
}

__global__ void mutations(const unsigned *a, unsigned *out) {
    float x = __uint_as_float(a[0]), g = __uint_as_float(a[1]);
    out[0] = __float_as_uint(finish(x, g));
    out[1] = __float_as_uint(finish<false>(x, g));
    x = __uint_as_float(a[2]);
    g = __uint_as_float(a[3]);
    out[2] = __float_as_uint(finish(x, g));
    out[3] = unsigned(root_oracle::seed(a[0], a[1], 10)) +
             2 * unsigned(root_oracle::seed(a[2], a[3], 10));
}

void controls() {
    unsigned values[] = {0x407ffffe, 0x3effffff, 0x403a18e3, 0x3f16209d}, out[4]{};
    Device<unsigned> src(4), dst(4);
    src.upload(values);
    GPU(cudaMemset(dst.p, 0xff, 16));
    mutations<<<1, 1>>>(src.p, dst.p);
    dst.download(out);
    CHECK(out[0] == 0x3f000001 && out[1] == 0x3f000000 && out[2] == 0x3f16209f && out[3] == 1);
    CHECK(root_oracle::valid(values[0], out[0]) && !root_oracle::valid(values[0], out[1]));
    CHECK(root_oracle::valid(values[2], 0x3f16209e) && !root_oracle::valid(values[2], out[2]));
    std::printf("forced %08x %08x %08x %u\n", out[0], out[1], out[2], out[3]);
}

using Status = std::array<unsigned long long, Number>;

Status census() {
    Device<float> src(stride), dst(stride);
    Device<Counts> counts(1);
    Status errors{}, tested{};
    std::FILE *log = std::fopen("direct-check.csv", "wx");
    CHECK(log && std::fprintf(log, "exponent,arm,seen,wrong,first,outside_tight\n") > 0);
    for (unsigned e = 0; e < 255; e++) {
        const unsigned base = e * stride;
        GPU(cudaMemset(src.p, 0xff, 4 * stride));
        generate<<<stride / threads, threads>>>(src.p, base);
        GPU(cudaGetLastError());
        for (int k = 0; k < Number; k++) {
            Arm a = static_cast<Arm>(k);
            if (!e && (a == Fast || a == GN))
                continue;
            GPU(cudaMemset(dst.p, 0xff, 4 * stride));
            run[a](Map, stride, src.p, dst.p);
            GPU(cudaGetLastError());
            auto test = [&](bool change) {
                Counts c{0, 0, 0xffffffffu, 0};
                counts.upload(&c);
                inspect<<<stride / threads, threads>>>(src.p, dst.p, base, counts.p,
                                                       a == G || a == GN, change);
                counts.download(&c);
                CHECK(c.seen == stride - (e == 0) && c.wrong <= c.seen && c.tight <= c.seen);
                CHECK(c.wrong ? c.first >= base && c.first < base + stride && c.first > 0
                              : c.first == 0xffffffffu);
                return c;
            };
            Counts c = test(false);
            if (e == 127 && a == Native) {
                Counts rejected = test(true);
                CHECK(rejected.wrong == stride && rejected.first == base);
                std::printf("mutated %u rejected\n", rejected.wrong);
            }
            errors[a] += c.wrong;
            tested[a] += c.seen;
            CHECK(std::fprintf(log, "%u,%s,%u,%u,%08x,%u\n", e, names[a], c.seen, c.wrong, c.first,
                               c.tight) > 0);
        }
        if (e % 32 == 0) {
            CHECK(!std::fflush(log));
            std::printf("exponent %u complete\n", e);
        }
    }
    CHECK(!std::fclose(log));
    for (int k = 0; k < Number; k++) {
        std::printf("census %s n=%llu wrong=%llu\n", names[k], tested[k], errors[k]);
        CHECK(tested[k] == (k == Fast || k == GN ? 0x7f000000u : 0x7f7fffffu));
    }
    CHECK(!errors[Native] && !errors[Late] && !errors[Fast] && !errors[G] && !errors[GN] &&
          errors[Staged]);
    return errors;
}

void trial(std::FILE *f, Task task, unsigned seed, const Status &bad) {
    int n = task == One ? parallel : task == Four ? 4 * parallel : task == Unit ? 1 << 21 : 1 << 24;
    int total = task == Unit ? 3 * n : n;
    int work = (task == One || task == Four) ? 256 * parallel : n;
    std::vector<Arm> arms = {Native, Late};
    if (task != Mixed)
        arms.push_back(Fast);
    if (!bad[Linear])
        arms.push_back(Linear);
    if (!bad[Wide])
        arms.push_back(Wide);
    std::vector<float> input(total), reference(total), result(total);
    std::mt19937 rng(seed);
    for (int i = 0; i < total; i++) {
        unsigned w = 0x3f000000u | (rng() & 0xffffffu);
        if (task == Mixed && !(i % 1024))
            w = 1 + rng() % 0x7fffffu;
        if (task == Unit)
            w |= rng() & 0x80000000u;
        std::memcpy(&input[i], &w, 4);
    }
    Device<float> src(total), dst(total);
    src.upload(input.data());
    GPU(cudaMemset(dst.p, 0xff, total * 4));
    run[Native](task, n, src.p, dst.p);
    dst.download(reference.data());
    for (float v : reference)
        CHECK(std::isfinite(v) && v != 0);
    for (auto a : arms) {
        GPU(cudaMemset(dst.p, 0xff, total * 4));
        run[a](task, n, src.p, dst.p);
        dst.download(result.data());
        CHECK(!std::memcmp(reference.data(), result.data(), 4 * total));
    }
    std::printf("checked %s seed=%u arms=%zu outputs=%d work=%d\n", tasks[task], seed, arms.size(),
                total, work);
    cudaEvent_t start, stop;
    GPU(cudaEventCreate(&start));
    GPU(cudaEventCreate(&stop));
    std::mt19937 order(seed + 100 * int(task));
    for (int block = -5; block < 30; block++) {
        std::shuffle(arms.begin(), arms.end(), order);
        int slot = 0;
        for (auto a : arms) {
            GPU(cudaEventRecord(start));
            run[a](task, n, src.p, dst.p);
            GPU(cudaEventRecord(stop));
            GPU(cudaEventSynchronize(stop));
            float ms;
            GPU(cudaEventElapsedTime(&ms, start, stop));
            CHECK(std::isfinite(ms) && ms > 0);
            CHECK(std::fprintf(f, "%s,%u,%d,%d,%s,%d,%.9g\n", tasks[task], seed, block, slot++,
                               names[a], work, ms) > 0);
        }
    }
    GPU(cudaEventDestroy(start));
    GPU(cudaEventDestroy(stop));
    CHECK(!std::fflush(f));
}

} // namespace

int main() {
    identify();
    controls();
    Status errors = census();
    std::FILE *f = std::fopen("direct-times.csv", "wx");
    CHECK(f && std::fprintf(f, "task,seed,block,slot,arm,items,ms\n") > 0);
    for (unsigned seed : {11u, 29u, 47u})
        for (Task task : {Four, One, Map, Mixed, Unit})
            trial(f, task, seed, errors);
    CHECK(!std::fclose(f));
    std::puts("direct complete");
}
