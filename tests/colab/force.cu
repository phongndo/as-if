// Device qualification and timed tiled force experiment.
// The protocol and scope are in benchmarks/force-cuda-plan.md.
#include "direct_nearest.cuh"
#include "force_inputs.h"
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
using force_inputs::Probe;

constexpr unsigned stride = 1u << 23;
static_assert(sizeof(float4) == 16 && sizeof(float3) == 12);

struct Timer {
    cudaEvent_t start, stop;
    Timer() {
        GPU(cudaEventCreate(&start));
        GPU(cudaEventCreate(&stop));
    }
    ~Timer() {
        GPU(cudaEventDestroy(start));
        GPU(cudaEventDestroy(stop));
    }
    template <class F> float time(F launch) {
        GPU(cudaEventRecord(start));
        launch();
        GPU(cudaEventRecord(stop));
        GPU(cudaEventSynchronize(stop));
        float ms;
        GPU(cudaEventElapsedTime(&ms, start, stop));
        CHECK(std::isfinite(ms) && ms > 0);
        return ms;
    }
};

// A qualification launch only writes one status word per test. Return
// zero on failure, including bad preconditions, so that poisoned (zero)
// storage cannot give approval after an incomplete launch. The caller
// also checks the actual seed against the lifted forbidden list.
template <bool normal, int substitute>
__global__ void qualify(const Probe *rows, unsigned n, unsigned *seeds) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n)
        return;
    Probe p = rows[i];
    float x = __uint_as_float(p.x);
    float g = estimate<normal>(x);
    if constexpr (substitute)
        g = __uint_as_float(substitute == 2 && p.other ? p.other : p.first);
    unsigned w = __float_as_uint(g);
    bool ok = __float_as_uint(linear(x, g)) == p.target && root_oracle::seed(p.x, w, 10);
    seeds[i] = ok ? w : 0;
}

// Check forced input/estimate pairs using the same device corrections
// as the force path. No per-element guard appears in the timed kernel.
__global__ void synthetic(const Probe *rows, unsigned n, unsigned *counts) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n)
        return;
    Probe p = rows[i];
    float x = __uint_as_float(p.x);
    unsigned valid = 0;
    for (unsigned g : {p.first, p.other}) {
        if (!g)
            continue;
        float y = __uint_as_float(g);
        valid += root_oracle::seed(p.x, g, 10) && root_oracle::valid(p.x, p.target) &&
                 __float_as_uint(linear(x, y)) + 1 == p.target &&
                 __float_as_uint(finish(x, y)) == p.target &&
                 __float_as_uint(parallel(x, y)) == p.target;
        if (p.x == 0x407ffffe && g == 0x3effffff &&
            __float_as_uint(parallel<false>(x, y)) + 1 == p.target)
            atomicAdd(counts + 1, 1u);
    }
    if (valid)
        atomicAdd(counts, valid);
}

template <bool normal> void probe(std::FILE *f) {
    auto rows = force_inputs::probes(normal);
    unsigned n = rows.size();
    CHECK(n == (normal ? 762u : 767u));
    Device<Probe> d(n);
    Device<unsigned> seeds(n), counts(2);
    d.upload(rows.data());
    auto launch = [&] {
        qualify<normal, 0><<<(n + 127) / 128, 128>>>(d.p, n, seeds.p);
        GPU(cudaGetLastError());
    };
    GPU(cudaMemset(seeds.p, 0, 4 * n));
    launch();
    std::vector<unsigned> reference(n), result(n);
    seeds.download(reference.data());
    for (unsigned i = 0; i < n; ++i) {
        auto p = rows[i];
        unsigned g = reference[i];
        CHECK(g != p.first && g != p.other && root_oracle::seed(p.x, g, 10));
        CHECK(std::fprintf(f, "seed,%d,%08x,%08x,%08x,%08x,%08x\n", normal, p.x, p.target, p.first,
                           p.other, g) > 0);
    }
    GPU(cudaMemset(counts.p, 0, 8));
    synthetic<<<(n + 127) / 128, 128>>>(d.p, n, counts.p);
    GPU(cudaGetLastError());
    unsigned hits[2];
    counts.download(hits);
    CHECK(hits[0] == (normal ? 1143u : 1152u) && hits[1] == 1);
    for (int test = 1; test <= 2; ++test) {
        GPU(cudaMemset(seeds.p, 0xff, 4 * n));
        if (test == 1)
            qualify<normal, 1><<<(n + 127) / 128, 128>>>(d.p, n, seeds.p);
        else
            qualify<normal, 2><<<(n + 127) / 128, 128>>>(d.p, n, seeds.p);
        GPU(cudaGetLastError());
        seeds.download(result.data());
        for (unsigned v : result)
            CHECK(!v);
    }
    Timer timer;
    for (int block = -5; block < 30; ++block) {
        GPU(cudaMemset(seeds.p, 0, 4 * n));
        float ms = timer.time(launch);
        seeds.download(result.data());
        CHECK(result == reference);
        CHECK(std::fprintf(f, "probe,%d,%d,%.9g\n", normal, block, ms) > 0);
    }
    CHECK(!std::fflush(f));
    std::printf("qualified normal=%d inputs=%u forced=%u standard_failure=%u\n", normal, n, hits[0],
                hits[1]);
}

__global__ void collect(unsigned first, uint4 *out) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    float x = __uint_as_float(first + i);
    float g = estimate<true>(x);
    out[i] = make_uint4(__float_as_uint(g), __float_as_uint(linear(x, g)),
                        __float_as_uint(parallel(x, g)), __float_as_uint(finish(x, g)));
}

struct Counts {
    unsigned n, seed, shortcut, nearest, upward, forced;
};

__global__ void inspect(unsigned first, const uint4 *out, Counts *status) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned x = first + i;
    uint4 r = out[i];
    unsigned n = __syncthreads_count(true);
    unsigned a = __syncthreads_count(!root_oracle::seed(x, r.x, 10));
    unsigned b = __syncthreads_count(!root_oracle::valid(x, r.y));
    unsigned c = __syncthreads_count(!root_oracle::valid(x, r.z));
    unsigned d = __syncthreads_count(!root_oracle::valid(x, r.w));
    unsigned e = 0;
    if (first == 0x3f800000)
        e = __syncthreads_count(!root_oracle::valid(x, r.z ^ 1u));
    if (!threadIdx.x) {
        atomicAdd(&status->n, n);
        atomicAdd(&status->seed, a);
        atomicAdd(&status->shortcut, b);
        atomicAdd(&status->nearest, c);
        atomicAdd(&status->upward, d);
        atomicAdd(&status->forced, e);
    }
}

void census(std::FILE *f) {
    Device<Counts> counters(1);
    Device<uint4> results(stride);
    unsigned long long total = 0;
    for (unsigned e = 1; e <= 254; ++e) {
        GPU(cudaMemset(results.p, 0xff, stride * sizeof(uint4)));
        GPU(cudaMemset(counters.p, 0, sizeof(Counts)));
        collect<<<stride / 256, 256>>>(e * stride, results.p);
        GPU(cudaGetLastError());
        inspect<<<stride / 256, 256>>>(e * stride, results.p, counters.p);
        GPU(cudaGetLastError());
        Counts c;
        counters.download(&c);
        CHECK(std::fprintf(f, "exponent,%u,%u,%u,%u,%u,%u,%u\n", e, c.n, c.seed, c.shortcut,
                           c.nearest, c.upward, c.forced) > 0);
        CHECK(!std::fflush(f));
        CHECK(c.n == stride && !c.seed && !c.shortcut && !c.nearest && !c.upward);
        CHECK(c.forced == (e == 127 ? stride : 0));
        total += c.n;
    }
    CHECK(total == 254ull * stride);
    std::printf("normal census %llu controls %u\n", total, stride);
}

enum Arm { Native, Late, Normal, Nearest, Linear, Wide, Raw, Number };
constexpr const char *names[Number] = {"native", "late", "normal", "nearest",
                                       "linear", "wide", "raw"};

template <Arm arm> __device__ __forceinline__ float inverse(float d) {
    if constexpr (arm == Native)
        return __frsqrt_rn(d);
    if constexpr (arm == Late)
        return root<false>(d);
    if constexpr (arm == Normal)
        return root<true>(d);
    if constexpr (arm == Nearest)
        return parallel(d, estimate<true>(d));
    if constexpr (arm == Linear)
        return linear(d, estimate<true>(d));
    if constexpr (arm == Wide)
        return __double2float_rn(__drcp_rn(__dsqrt_rn(double(d))));
    return estimate<true>(d);
}

template <Arm arm, int size, int unroll>
__global__ void force(const float4 *__restrict__ input, float3 *__restrict__ output, int n) {
    __shared__ float4 tile[size];
    int i = blockIdx.x * size + threadIdx.x;
    float4 a = input[i];
    float3 sum = make_float3(0, 0, 0);
    for (int start = 0; start < n; start += size) {
        tile[threadIdx.x] = input[start + threadIdx.x];
        __syncthreads();
#pragma unroll unroll
        for (int j = 0; j < size; ++j) {
            float4 b = tile[j];
            float x = __fsub_rn(b.x, a.x);
            float y = __fsub_rn(b.y, a.y);
            float z = __fsub_rn(b.z, a.z);
            float d = __fmaf_rn(z, z, 0x1p-12f);
            d = __fmaf_rn(y, y, d);
            d = __fmaf_rn(x, x, d);
            float r = inverse<arm>(d);
            float s = __fmul_rn(b.w, __fmul_rn(r, __fmul_rn(r, r)));
            sum.x = __fmaf_rn(x, s, sum.x);
            sum.y = __fmaf_rn(y, s, sum.y);
            sum.z = __fmaf_rn(z, s, sum.z);
        }
        __syncthreads();
    }
    output[i] = sum;
}

template <int size, int unroll>
void trials(std::FILE *times, std::FILE *vectors, int n, unsigned seed) {
    CHECK(n > 0 && n % size == 0);
    std::vector<float4> input(n);
    using force_inputs::component;
    for (unsigned i = 0; i < unsigned(n); ++i)
        input[i] = make_float4(component(seed, i, 0), component(seed, i, 1), component(seed, i, 2),
                               component(seed, i, 3));
    Device<float4> src(n);
    Device<float3> dst(n);
    src.upload(input.data());
    std::vector<float3> expected(n), observed(n);
    const unsigned header[] = {unsigned(n), size, unroll, seed};
    CHECK(std::fwrite(header, sizeof(unsigned), 4, vectors) == 4);
    CHECK(std::fwrite(input.data(), sizeof(float4), n, vectors) == unsigned(n));

    using Kernel = void (*)(const float4 *, float3 *, int);
    const Kernel run[] = {force<Native, size, unroll>, force<Late, size, unroll>,
                          force<Normal, size, unroll>, force<Nearest, size, unroll>,
                          force<Linear, size, unroll>, force<Wide, size, unroll>,
                          force<Raw, size, unroll>};
    std::array<int, Number> order{};
    const size_t bytes = n * sizeof(float3);
    for (int arm = 0; arm < Number; ++arm) {
        order[arm] = arm;
        GPU(cudaMemset(dst.p, 0xff, bytes));
        run[arm]<<<n / size, size>>>(src.p, dst.p, n);
        GPU(cudaGetLastError());
        dst.download(observed.data());
        for (auto v : observed)
            CHECK(std::isfinite(v.x) && std::isfinite(v.y) && std::isfinite(v.z));
        if (arm == Native)
            expected = observed;
        if (arm != Raw)
            CHECK(!std::memcmp(observed.data(), expected.data(), bytes));
        if (arm == Native || arm == Raw)
            CHECK(std::fwrite(observed.data(), sizeof(float3), n, vectors) == unsigned(n));
    }
    CHECK(!std::fflush(vectors));
    std::printf("checked n=%d tile=%d unroll=%d seed=%u words=%d exact=6 raw=1\n", n, size, unroll,
                seed, n * 3);
    Timer timer;
    std::mt19937 rng(seed + n + 17 * size);
    for (int block = -5; block < 30; ++block) {
        std::shuffle(order.begin(), order.end(), rng);
        int slot = 0;
        for (int arm : order) {
            float ms = timer.time([&] {
                run[arm]<<<n / size, size>>>(src.p, dst.p, n);
                GPU(cudaGetLastError());
            });
            CHECK(std::fprintf(times, "%dx%d,%u,%d,%d,%s,%llu,%.9g\n", n, size, seed, block, slot++,
                               names[arm], (unsigned long long)n * n, ms) > 0);
        }
    }
    CHECK(!std::fflush(times));
}

} // namespace

int main() {
    identify();
    std::FILE *checks = std::fopen("force-check.csv", "wx");
    CHECK(checks);
    probe<false>(checks);
    probe<true>(checks);
    census(checks);
    CHECK(!std::fclose(checks));
    std::FILE *times = std::fopen("force-times.csv", "wx");
    std::FILE *vectors = std::fopen("force-vectors.bin", "wbx");
    CHECK(times && vectors);
    CHECK(std::fputs("task,seed,block,slot,arm,items,ms\n", times) >= 0);
    for (unsigned s : {11u, 29u, 47u}) {
        trials<128, 4>(times, vectors, 4096, s);
        trials<128, 4>(times, vectors, 20480, s);
        trials<128, 4>(times, vectors, 40960, s);
        trials<256, 8>(times, vectors, 20480, s);
    }
    CHECK(!std::fclose(times));
    CHECK(!std::fclose(vectors));
    std::puts("force complete");
}
