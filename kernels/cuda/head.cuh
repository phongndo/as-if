#ifndef ASIF_CUDA_HEAD_CUH
#define ASIF_CUDA_HEAD_CUH

#include "head.h"

// Fixed-width packed projection. Only use after head_pack and head_query
// have accepted all the inputs. All arrays are nonoverlapping, in row
// order, on a little-endian host and device. The caller owns their lifetime.
namespace asif_head {
constexpr int width = 4096;
constexpr int threads = 128;
constexpr int max_rows = 151936;

struct Row {
    HeadRow info;
    int sum;
};

struct Result {
    HeadScore value;
    int id;
    int visited;
};

// One signed matrix product with two columns per query. For each code,
// v = 256 hi + lo + 128. The low column is centered to use signed bytes
// in both columns. Its bias is restored from a precomputed row sum.
static inline void split(const HeadQuery &q, int8_t *planes) {
    for (int k = 0; k < width; ++k) {
        int lo = uint16_t(q.code[k]) & 255;
        planes[k] = int8_t((int(q.code[k]) - lo) / 256);
        planes[k + width] = int8_t(lo - 128);
    }
}

#ifdef ASIF_HEAD_HOST
#define HEAD_HD static inline
#else
#define HEAD_HD __host__ __device__ __forceinline__
#endif

HEAD_HD Result merge(Result a, Result b) {
    if (!a.visited) return b;
    if (!b.visited) return a;
    Result best = (a.value > b.value || (a.value == b.value && a.id < b.id)) ? a : b;
    best.visited = a.visited + b.visited;
    return best;
}

HEAD_HD void endpoints(Row row, const HeadQuery &q, int hi, int lo, HeadScore &lower,
                       HeadScore &upper) {
    // Each byte column sum and all partial sums fit in signed int32.
    // Widen BEFORE multiplication by 256. A complete int8 x int16 dot
    // need not fit in signed int32.
    int64_t dot = int64_t(hi) * 256 + lo + 128 * row.sum;
    HeadScore mid = HeadScore(dot) * row.info.scale * q.scale;
    HeadScore err =
        HeadScore(row.info.residual) * q.norm + HeadScore(row.info.reconstruction) * q.residual;
    lower = mid - err;
    upper = mid + err;
}

// Magnitude at most 1, accepted lattice words only. e >= 79 if nonzero.
HEAD_HD int64_t weight(uint16_t word) {
    if (!(word & 32767)) return 0;
    int exponent = (word >> 7) & 255;
    int64_t m = (int64_t(128 + (word & 127)) << (exponent - 79)) >> 7;
    return word >> 15 ? -m : m;
}

#undef HEAD_HD

#ifndef ASIF_HEAD_HOST
constexpr unsigned full = 0xffffffffu;

// Each block of four full warps covers four rows of a single query.
// The high and low columns are reduced separately until the final lane.
__global__ void packed(const int *u, const int *v, int rows, int *out) {
    int i = blockIdx.x * (threads / 32) + threadIdx.x / 32;
    int j = 2 * blockIdx.y;
    if (i >= rows) return;
    int hi = 0, lo = 0;
    int lane = threadIdx.x % 32;
    for (int k = lane; k < width / 4; k += 32) {
        int a = u[i * (width / 4) + k];
        hi = __dp4a(a, v[j * (width / 4) + k], hi);
        lo = __dp4a(a, v[(j + 1) * (width / 4) + k], lo);
    }
    for (int delta = 16; delta; delta /= 2) {
        hi += __shfl_down_sync(full, hi, delta);
        lo += __shfl_down_sync(full, lo, delta);
    }
    if (!lane) {
        out[j * rows + i] = hi;
        out[(j + 1) * rows + i] = lo;
    }
}

// Sum the same exact integer products for the full and selective paths.
// Each warp that enters this function calls it with a common row.
__device__ __forceinline__ HeadScore exact_dot(const uint16_t *w, const HeadQuery &q) {
    HeadScore s = 0;
    for (int k = threadIdx.x % 32; k < width; k += 32)
        s += HeadScore(weight(w[k])) * q.x[k];
    // Shuffle the two limbs of a signed partial sum. Reconstruct via
    // unsigned shifts, including for negative two's-complement values.
    for (int delta = 16; delta; delta /= 2) {
        using Limb = unsigned long long;
        Limb lo = __shfl_down_sync(full, Limb(s), delta);
        Limb hi = __shfl_down_sync(full, Limb(HeadSquare(s) >> 64), delta);
        s += HeadScore((HeadSquare(hi) << 64) | lo);
    }
    return s;
}

__global__ void all_scores(const uint16_t *w, const HeadQuery *q, int rows, HeadScore *exact) {
    int i = blockIdx.x * (threads / 32) + threadIdx.x / 32;
    int j = blockIdx.y;
    if (i >= rows) return;
    HeadScore score = exact_dot(w + i * width, q[j]);
    if (!(threadIdx.x % 32)) exact[j * rows + i] = score;
}

__device__ __forceinline__ Result reduce_block(Result a) {
    __shared__ Result parts[threads];
    unsigned lane = threadIdx.x;
    parts[lane] = a;
    __syncthreads();
    for (int stride = threads / 2; stride; stride /= 2) {
        if (lane < stride) parts[lane] = merge(parts[lane], parts[lane + stride]);
        __syncthreads();
    }
    return parts[0];
}

__global__ void intervals(const int *dots, const Row *meta, const HeadQuery *q, int rows,
                          HeadScore *lower, HeadScore *upper, Result *tiles) {
    int i = blockIdx.x * threads + threadIdx.x;
    int j = blockIdx.y;
    Result r{};
    if (i < rows) {
        int t = j * rows + i, h = 2 * j * rows + i;
        HeadScore lo, hi;
        endpoints(meta[i], q[j], dots[h], dots[h + rows], lo, hi);
        lower[t] = lo;
        upper[t] = hi;
        r = Result{lo, i, 1};
    }
    Result best = reduce_block(r);
    if (!threadIdx.x) tiles[j * gridDim.x + blockIdx.x] = best;
}

__global__ void finish(const Result *tiles, int count, Result *best) {
    int j = blockIdx.x;
    Result local{};
    for (int i = threadIdx.x; i < count; i += threads)
        local = merge(local, tiles[j * count + i]);
    Result winner = reduce_block(local);
    if (!threadIdx.x) best[j] = winner;
}

// Every true maximizer has an upper bound >= max(lower). Use ballot
// masks within each warp so the number of survivors need not be guessed.
// Equality is retained even if the row only ties the floor.
__global__ void refine(const uint16_t *w, const HeadQuery *q, int rows, const HeadScore *upper,
                       const Result *floors, Result *tiles, unsigned *visits) {
    int j = blockIdx.y;
    int i = blockIdx.x * threads + threadIdx.x;
    int lane = threadIdx.x % 32;
    bool live = i < rows && upper[j * rows + i] >= floors[j].value;
    unsigned mask = __ballot_sync(full, live);
    Result local{};
    while (mask) {
        int id = i - lane + __ffs(mask) - 1;
        HeadScore score = exact_dot(w + id * width, q[j]);
        if (!lane) {
            if (visits) atomicAdd(visits + j * rows + id, 1u);
            local = merge(local, Result{score, id, 1});
        }
        mask &= mask - 1;
    }
    Result best = reduce_block(local);
    if (!threadIdx.x) tiles[j * gridDim.x + blockIdx.x] = best;
}

#endif
} // namespace asif_head
#endif
