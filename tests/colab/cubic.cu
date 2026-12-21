// Validation and exploratory timing. See benchmarks/cuda-root-plan.md.
#include "pilot.cuh"
#include "cubic.cuh"
#include <algorithm>
#include <cmath>
#include <cstring>
#include <random>
#include <vector>

namespace {
using namespace pilot;
using namespace asif_cubic;
using U64 = unsigned long long;
constexpr int threads = 256;

enum Arm { Source, Explicit, Guarded, Short, Final, Divide, Reciprocal, Cubic, Reference };
enum Task { Four, One, Map, Mixed, Unit, Inv };
const char *arm_name[] = {"source", "explicit", "guarded",    "short",
                          "final",  "divide",   "reciprocal", "cubic"};
const char *task_name[] = {"four", "one", "map", "mixed", "unit", "inv"};

template <Arm arm> __device__ __forceinline__ float apply(float x) {
    if constexpr (arm == Source)
        return 1.0f / sqrtf(x);
    if constexpr (arm == Explicit)
        return __frcp_rn(__fsqrt_rn(x));
    if constexpr (arm == Guarded)
        return staged<true>(x);
    if constexpr (arm == Short)
        return staged<false>(x);
    if constexpr (arm == Final)
        return staged_only(x);
    if constexpr (arm == Divide)
        return 1.0f / x;
    if constexpr (arm == Reciprocal)
        return __frcp_rn(x);
    if constexpr (arm == Cubic)
        return inverse(x);
    return __fdiv_rn(1.0f, __fsqrt_rn(x));
}

enum Index {
    Count,
    Common,
    Guards,
    Seed,
    Root,
    UnguardedRoot,
    Original,
    Intrinsic,
    Both,
    Reduced,
    Last,
    InvSource,
    InvIntrinsic,
    InvCubic,
    Changed,
    Size
};
const char *test_name[] = {"count",      "common", "guards",     "seed",    "root",
                           "short_root", "source", "explicit",   "guarded", "short",
                           "final",      "divide", "reciprocal", "cubic",   "mutation"};
struct Counters {
    U64 n[Size];
    unsigned first[Size];
};

__device__ __forceinline__ void hit(Counters *c, int index, unsigned w, bool bad) {
    if (bad) {
        atomicAdd(c->n + index, 1ULL);
        atomicMin(c->first + index, w);
    }
}
__device__ __forceinline__ bool diff(float a, float b) {
    return __float_as_uint(a) != __float_as_uint(b);
}
__global__ void census(unsigned start, Counters *c) {
    unsigned w = start + blockIdx.x * blockDim.x + threadIdx.x;
    float x = __uint_as_float(w);
    unsigned active = __syncthreads_count(common(w));
    unsigned guarded = __syncthreads_count(common(w) && danger(w));
    if (!threadIdx.x) {
        atomicAdd(c->n + Count, (U64)blockDim.x);
        if (active)
            atomicAdd(c->n + Common, (U64)active);
        if (guarded)
            atomicAdd(c->n + Guards, (U64)guarded);
    }
    float y = __fsqrt_rn(x);
    float z = __fdiv_rn(1.0f, y);
    if (common(w)) {
        float r = estimate(x);
        // r*r is exact in binary64. Conservative symmetric bound on
        // |x r² - 1| implies |r sqrt(x)-1| < 2.15u, including FP64 rounding.
        double e = fabs((double)r * (double)r * (double)x - 1.0);
        hit(c, Seed, w, !(r > 0 && e < 4.29999 * 0x1p-24));
        bool wrong = diff(short_root(x, r), y);
        hit(c, Root, w, wrong && !danger(w));
        hit(c, UnguardedRoot, w, wrong);
        float d = __fmaf_rn(-y, r, 1.0f);
        hit(c, Changed, w, diff(__fmaf_rn(r, __fmaf_rn(d, d, d), r), z));
    }
    hit(c, Original, w, diff(apply<Source>(x), z));
    hit(c, Intrinsic, w, diff(apply<Explicit>(x), z));
    hit(c, Both, w, diff(apply<Guarded>(x), z));
    hit(c, Reduced, w, diff(apply<Short>(x), z));
    hit(c, Last, w, diff(apply<Final>(x), z));
    float v = __fdiv_rn(1.0f, x);
    hit(c, InvSource, w, diff(apply<Divide>(x), v));
    hit(c, InvIntrinsic, w, diff(apply<Reciprocal>(x), v));
    hit(c, InvCubic, w, diff(apply<Cubic>(x), v));
}

// Force dangerous seeds even on devices which never emit them.
struct Pair {
    unsigned x, r;
};
__global__ void forced(const Pair *p, unsigned *o) {
    unsigned i = threadIdx.x;
    float x = __uint_as_float(p[i].x), r = __uint_as_float(p[i].r);
    float y = __fsqrt_rn(x), s = short_root(x, r);
    float d = __fmaf_rn(-y, r, 1.0f);
    float e = __fmaf_ru(-y, r, 1.0f);
    auto dst = o + 8 * i;
    dst[0] = __float_as_uint(estimate(x));
    dst[1] = __float_as_uint(y);
    dst[2] = __float_as_uint(s);
    dst[3] = __float_as_uint(finish(y, r));
    dst[4] = __float_as_uint(finish(s, r));
    dst[5] = __float_as_uint(__fmaf_rn(r, __fmaf_ru(d, d, d), r));
    dst[6] = __float_as_uint(__fmaf_rn(r, __fmaf_rn(e, e, e), r));
    dst[7] = __float_as_uint(finish(x, r));
}

bool check_all() {
    const Pair probes[] = {{0x3fa97bef, 0x3f5e797e}, {0x3ffc114a, 0x3f366d09},
                           {0x406e9372, 0x3f049780}, {0x3f9fb52d, 0x3f652ecd},
                           {0x407fffff, 0x3f000000}, {0x3fc100c1, 0x3f29c79f},
                           {0x3fc100c1, 0x3f29c7a2}};
    constexpr int np = sizeof(probes) / sizeof(probes[0]);
    Device<Pair> pairs(np);
    Device<unsigned> words(8 * np);
    pairs.upload(probes);
    forced<<<1, np>>>(pairs.p, words.p);
    unsigned data[np * 8];
    words.download(data);
    for (int i = 0; i < np; i++) {
        std::printf("forced %08x %08x", probes[i].x, probes[i].r);
        for (int j = 0; j < 8; j++)
            std::printf(" %08x", data[8 * i + j]);
        std::puts("");
    }
    CHECK(data[3] != data[4] && data[11] != data[12] && data[19] == data[20]);
    CHECK(data[27] != data[29] && data[35] != data[38]);
    CHECK(data[47] == 0x3f29c7a1 && data[55] == 0x3f29c7a1);
    Counters counts{};
    for (auto &i : counts.first)
        i = 0xffffffffu;
    Device<Counters> c(1);
    c.upload(&counts);
    for (unsigned chunk = 0; chunk < 256; chunk++) {
        census<<<65536, threads>>>(chunk << 24, c.p);
        GPU(cudaGetLastError());
        if (chunk % 32 == 31) {
            c.download(&counts);
            CHECK(counts.n[Count] == (U64(chunk) + 1) * (1ULL << 24));
            std::printf("progress %u %llu\n", chunk, counts.n[Count]);
        }
    }
    bool pass = true;
    for (int i = 0; i < Size; i++) {
        std::printf("census %s %llu %08x\n", test_name[i], counts.n[i], counts.first[i]);
        if (i >= Seed && i != Changed && i != UnguardedRoot && i != Reduced && counts.n[i])
            pass = false;
    }
    CHECK(pass && counts.n[Common] == 0x73000000ULL && counts.n[Guards] == 345);
    return counts.n[Reduced] == 0 && counts.n[UnguardedRoot] == 0;
}

constexpr int parallel = 1 << 18;
template <Arm arm, int lanes> __global__ void chain(const float *x, float *y) {
    const int i = blockDim.x * blockIdx.x + threadIdx.x;
    float a[lanes];
#pragma unroll
    for (int j = 0; j < lanes; j++)
        a[j] = x[i + j * parallel];
#pragma unroll 1
    for (int k = 0; k < 256 / lanes; k++) {
#pragma unroll
        for (int j = 0; j < lanes; j++)
            a[j] = apply<arm>(a[j]);
    }
#pragma unroll
    for (int j = 0; j < lanes; j++)
        y[i + j * parallel] = a[j];
}

template <Arm arm> __global__ void pointwise(const float *x, float *y) {
    const unsigned i = blockDim.x * blockIdx.x + threadIdx.x;
    y[i] = apply<arm>(x[i]);
}

template <Arm arm> __global__ void normalize(const float *x, float *y, int n) {
    const int i = blockDim.x * blockIdx.x + threadIdx.x;
    float a = x[i], b = x[i + n], c = x[i + 2 * n];
    float s = __fadd_rn(__fadd_rn(__fmul_rn(a, a), __fmul_rn(b, b)), __fmul_rn(c, c));
    float r = apply<arm>(s);
    y[i] = __fmul_rn(a, r);
    y[i + n] = __fmul_rn(b, r);
    y[i + 2 * n] = __fmul_rn(c, r);
}

template <Arm arm> void launch(Task task, int n, const float *x, float *y) {
    if (task == Four || task == Inv)
        chain<arm, 4><<<parallel / threads, threads>>>(x, y);
    else if (task == One)
        chain<arm, 1><<<parallel / threads, threads>>>(x, y);
    else if (task == Unit)
        normalize<arm><<<n / threads, threads>>>(x, y, n);
    else
        pointwise<arm><<<n / threads, threads>>>(x, y);
}
using Launch = void (*)(Task, int, const float *, float *);
const Launch funcs[] = {launch<Source>,     launch<Explicit>, launch<Guarded>,
                        launch<Short>,      launch<Final>,    launch<Divide>,
                        launch<Reciprocal>, launch<Cubic>,    launch<Reference>};

void study(std::FILE *log, Task task, unsigned seed, bool good) {
    int n = task == Unit                   ? 1 << 21
            : task == Map || task == Mixed ? 1 << 24
            : task == One                  ? parallel
                                           : 4 * parallel;
    int total = task == Unit ? 3 * n : n;
    int work = (task == Four || task == One || task == Inv) ? parallel * 256 : n;
    CHECK(n % threads == 0);
    std::vector<Arm> arms = {Source, Explicit, Guarded, Final};
    if (good)
        arms.push_back(Short);
    if (task == Inv)
        arms = {Divide, Reciprocal, Cubic};
    Arm reference = task == Inv ? Divide : Reference;
    std::mt19937 rng(seed);
    std::vector<float> x(total), y(total), expected(total);
    for (int i = 0; i < total; i++) {
        unsigned u = 0x3f000000u | (rng() & 0xffffff);
        if (task == Mixed && !(i % 1024))
            u = 1 + (rng() % 0x7fffff);
        if (task == Unit || task == Inv)
            u |= rng() & 0x80000000;
        std::memcpy(&x[i], &u, 4);
    }
    Device<float> src(total), dst(total);
    src.upload(x.data());
    GPU(cudaMemset(dst.p, 0xaa, 4 * total));
    funcs[reference](task, n, src.p, dst.p);
    dst.download(expected.data());
    for (float v : expected)
        CHECK(std::isfinite(v) && v != 0.0f);
    for (auto arm : arms) {
        GPU(cudaMemset(dst.p, 0x55, 4 * total));
        funcs[arm](task, n, src.p, dst.p);
        dst.download(y.data());
        CHECK(std::memcmp(expected.data(), y.data(), 4 * total) == 0);
    }
    cudaEvent_t start, stop;
    GPU(cudaEventCreate(&start));
    GPU(cudaEventCreate(&stop));
    std::printf("checked task=%s seed=%u arms=%zu outputs=%d work=%d\n", task_name[task], seed,
                arms.size(), total, work);
    std::mt19937 order(seed + 100 * int(task));
    for (int block = -5; block < 30; block++) {
        std::shuffle(arms.begin(), arms.end(), order);
        int slot = 0;
        for (auto arm : arms) {
            GPU(cudaEventRecord(start));
            funcs[arm](task, n, src.p, dst.p);
            GPU(cudaEventRecord(stop));
            GPU(cudaEventSynchronize(stop));
            float ms;
            GPU(cudaEventElapsedTime(&ms, start, stop));
            CHECK(std::isfinite(ms) && ms > 0);
            CHECK(std::fprintf(log, "%s,%u,%d,%d,%s,%d,%.9g\n", task_name[task], seed, block,
                               slot++, arm_name[arm], work, ms) > 0);
        }
    }
    GPU(cudaEventDestroy(start));
    GPU(cudaEventDestroy(stop));
    src.download(y.data());
    CHECK(std::memcmp(x.data(), y.data(), 4 * total) == 0);
    CHECK(!std::fflush(log));
}
} // namespace

int main() {
    identify();
    bool good = check_all();
    std::printf("short_eligible %d\n", int(good));
    auto *f = std::fopen("cubic.csv", "wb");
    CHECK(f && std::fprintf(f, "task,seed,block,slot,arm,items,ms\n") > 0);
    for (unsigned seed : {11, 29, 47})
        for (Task t : {Four, One, Map, Mixed, Unit, Inv})
            study(f, t, seed, good);
    CHECK(!std::fclose(f));
    std::puts("cubic complete");
}
