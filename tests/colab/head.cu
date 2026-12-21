/* Offline experiment for a 4096-wide projection, little-endian inputs.
 * Compile with -DASIF_HEAD_HOST for the CPU byte-plane control. The
 * controller has to approve the complete data before any timing starts. */
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <random>
#include <vector>
#ifndef ASIF_HEAD_HOST
#include <cuda_runtime.h>
#include <cublas_v2.h>
#endif
#include "head.cuh"

namespace {
using namespace asif_head;
using std::vector;
using Clock = std::chrono::steady_clock;

void require(bool ok, int line) {
    if (!ok) {
        std::fprintf(stderr, "projection failed at line %d\n", line);
        std::exit(1);
    }
}
#define CHECK(v) require((v), __LINE__)

double elapsed(Clock::time_point begin) {
    return std::chrono::duration<double, std::milli>(Clock::now() - begin).count();
}

template <class T> void read(std::ifstream &f, T *p, size_t n) {
    CHECK(bool(f.read(reinterpret_cast<char *>(p), n * sizeof(T))));
}

struct Inputs {
    int rows, count;
    vector<uint16_t> raw, x;
    vector<int8_t> u, v;
    vector<Row> meta;
    vector<HeadQuery> queries;

    Inputs(const char *weights, const char *frame) {
        auto t = Clock::now();
        uint32_t one = 1;
        CHECK(*reinterpret_cast<uint8_t *>(&one) && sizeof(int) == 4 && sizeof(HeadScore) == 16);
        std::ifstream w(weights, std::ios::binary), f(frame, std::ios::binary);
        uint64_t start;
        int n;
        read(f, &start, 1);
        read(f, &rows, 1);
        read(f, &n, 1);
        read(f, &count, 1);
        CHECK(start <= INT64_MAX && n == width && rows > 0 && rows <= max_rows && rows % 4 == 0 &&
              count > 0 && count <= 16);
        raw.resize(rows * width);
        x.resize(count * width);
        CHECK(bool(w.seekg(start)));
        read(w, raw.data(), raw.size());
        read(f, x.data(), x.size());
        CHECK(f.peek() == EOF && !f.bad());
        std::printf("input %d %d %d ms=%.5f\n", rows, n, count, elapsed(t));
        t = Clock::now();
        u.resize(raw.size());
        meta.resize(rows);
        for (int i = 0; i < rows; ++i) {
            int8_t *s = u.data() + i * width;
            CHECK(head_pack(raw.data() + i * width, width, s, &meta[i].info));
            int sum = 0;
            for (int k = 0; k < width; ++k)
                sum += s[k];
            meta[i].sum = sum;
        }
        std::printf("pack_w ms=%.5f\n", elapsed(t));
        t = Clock::now();
        queries.resize(count);
        v.resize(2 * x.size());
        for (int j = 0; j < count; ++j) {
            CHECK(head_query(x.data() + j * width, width, &queries[j]));
            split(queries[j], v.data() + 2 * j * width);
        }
        std::printf("pack_x ms=%.5f\n", elapsed(t));
    }
};

struct Values {
    vector<HeadScore> lo, hi, exact;
    explicit Values(int n) : lo(n), hi(n), exact(n) {}

    vector<Result> verify(int rows, int count) const {
        vector<Result> expected(count);
        for (int j = 0; j < count; ++j) {
            int base = j * rows;
            HeadScore floor = *std::max_element(lo.begin() + base, lo.begin() + base + rows);
            int top = base, live = 0;
            for (int i = base; i < base + rows; ++i) {
                CHECK(lo[i] <= exact[i] && exact[i] <= hi[i]);
                if (exact[i] > exact[top]) top = i;
                live += hi[i] >= floor;
            }
            CHECK(0 < live && live <= rows && hi[top] >= floor);
            expected[j] = Result{exact[top], top - base, live};
            std::printf("choice %d %d %d\n", j, top - base, live);
        }
        return expected;
    }

    void write(const char *path, int rows, int count) const {
        std::ofstream f(path, std::ios::binary | std::ios::trunc);
        for (int j = 0; j < count; ++j)
            for (auto a : {&lo, &hi, &exact})
                f.write(reinterpret_cast<const char *>(a->data() + j * rows), 16 * rows);
        f.close();
        CHECK(bool(f));
        std::printf("ready %d %d\n", rows, count);
        CHECK(!std::fflush(stdout));
        char ack[4];
        CHECK(std::fgets(ack, sizeof(ack), stdin) && !std::strcmp(ack, "ok\n"));
    }
};

#ifdef ASIF_HEAD_HOST
void run(const Inputs &a, const char *path) {
    Values values(a.rows * a.count);
    for (int j = 0; j < a.count; ++j) {
        const HeadQuery &q = a.queries[j];
        auto b = a.v.data() + 2 * j * width;
        for (int i = 0; i < a.rows; ++i) {
            int hi = 0, lo = 0, p = i + j * a.rows;
            HeadScore exact = 0;
            for (int k = 0; k < width; ++k) {
                int w = a.u[i * width + k];
                hi += w * b[k];
                lo += w * b[k + width];
                exact += HeadScore(weight(a.raw[i * width + k])) * q.x[k];
            }
            endpoints(a.meta[i], q, hi, lo, values.lo[p], values.hi[p]);
            values.exact[p] = exact;
        }
    }
    values.verify(a.rows, a.count);
    values.write(path, a.rows, a.count);
}
#else

#define GPU(op)                                                                                    \
    do {                                                                                           \
        cudaError_t e_ = (op);                                                                     \
        if (e_ != cudaSuccess) {                                                                   \
            std::fprintf(stderr, "%s\n", cudaGetErrorString(e_));                                  \
            CHECK(false);                                                                          \
        }                                                                                          \
    } while (0)
#define BLAS(op)                                                                                   \
    do {                                                                                           \
        cublasStatus_t b_ = (op);                                                                  \
        if (b_ != CUBLAS_STATUS_SUCCESS) {                                                         \
            std::fprintf(stderr, "cuBLAS status %d\n", int(b_));                                   \
            CHECK(false);                                                                          \
        }                                                                                          \
    } while (0)

size_t allocated = 0;

template <class T> struct Buffer {
    T *p;
    size_t bytes;
    explicit Buffer(size_t n) : bytes(n * sizeof(T)) {
        GPU(cudaMalloc(reinterpret_cast<void **>(&p), bytes));
        allocated += bytes;
    }
    Buffer(const Buffer &) = delete;
    ~Buffer() { GPU(cudaFree(p)); }
    void fill() { GPU(cudaMemset(p, 0xa5, bytes)); }
    template <class U> void send(const vector<U> &v) {
        CHECK(bytes == v.size() * sizeof(U));
        GPU(cudaMemcpy(p, v.data(), bytes, cudaMemcpyHostToDevice));
    }
    void get(vector<T> &v) const {
        CHECK(v.size() * sizeof(T) <= bytes);
        GPU(cudaMemcpy(v.data(), p, v.size() * sizeof(T), cudaMemcpyDeviceToHost));
    }
};

__global__ void widen(const uint16_t *bf, float *wide, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) wide[i] = __uint_as_float(unsigned(bf[i]) << 16);
}

// Use a monotone unsigned key (identifying both zeros) for finite scores.
// The larger 64-bit key picks the smaller row on a tie.
using Key = unsigned long long;
__global__ void fp_top(const float *scores, int rows, Key *top) {
    unsigned i = blockIdx.x * threads + threadIdx.x;
    int j = blockIdx.y;
    Key key = 0;
    if (i < unsigned(rows)) {
        unsigned a = __float_as_uint(scores[j * rows + i]);
        if (!(a << 1)) a = 0;
        unsigned rank = (a >> 31) ? ~a : a ^ 0x80000000u;
        key = (Key(rank) << 32) | (~i);
    }
    for (int d = 16; d; d /= 2) {
        Key other = __shfl_down_sync(full, key, d);
        if (other > key) key = other;
    }
    if (!(threadIdx.x % 32)) atomicMax(top + j, key);
}

__global__ void dense_max(const HeadScore *scores, int rows, Result *parts) {
    int i = blockIdx.x * threads + threadIdx.x;
    int j = blockIdx.y;
    Result r{};
    if (i < rows) r = Result{scores[j * rows + i], i, 1};
    Result best = reduce_block(r);
    if (!threadIdx.x) parts[j * gridDim.x + blockIdx.x] = best;
}

enum Method { Direct, Bytes, Gemm, FP32 };
const char *names[] = {"dense", "dp4a", "integer", "sgemm"};

struct Trial {
    const int rows, tiles, count;
    Buffer<uint16_t> w, x;
    Buffer<int> u, v, dots;
    Buffer<Row> meta;
    Buffer<HeadQuery> q;
    Buffer<HeadScore> lo, hi, exact;
    Buffer<Result> parts, floors, winner;
    Buffer<float> fw, fx, scores;
    Buffer<Key> top;
    cublasHandle_t handle;
    cudaEvent_t begin, end;

    explicit Trial(const Inputs &a)
        : rows(a.rows), tiles((rows + threads - 1) / threads), count(a.count), w(a.raw.size()),
          x(a.x.size()), u(a.u.size() / 4), v(a.v.size() / 4), dots(2 * rows * count), meta(rows),
          q(count), lo(rows * count), hi(rows * count), exact(rows * count), parts(tiles * count),
          floors(count), winner(count), fw(a.raw.size()), fx(a.x.size()), scores(rows * count),
          top(count) {
        BLAS(cublasCreate(&handle));
        BLAS(cublasSetMathMode(handle, CUBLAS_DEFAULT_MATH));
        int version;
        BLAS(cublasGetVersion(handle, &version));
        GPU(cudaEventCreate(&begin));
        GPU(cudaEventCreate(&end));
        auto t = Clock::now();
        w.send(a.raw);
        x.send(a.x);
        u.send(a.u);
        v.send(a.v);
        meta.send(a.meta);
        q.send(a.queries);
        GPU(cudaDeviceSynchronize());
        std::printf("cublas %d allocated %zu upload_ms %.5f\n", version, allocated, elapsed(t));
        t = Clock::now();
        widen<<<(rows * width + 255) / 256, 256>>>(w.p, fw.p, rows * width);
        widen<<<(count * width + 255) / 256, 256>>>(x.p, fx.p, count * width);
        GPU(cudaDeviceSynchronize());
        std::printf("widen_ms %.5f\n", elapsed(t));
    }
    ~Trial() {
        BLAS(cublasDestroy(handle));
        GPU(cudaEventDestroy(begin));
        GPU(cudaEventDestroy(end));
    }

    void launch(Method op, int n) {
        dim3 warps((rows + threads / 32 - 1) / (threads / 32), n), grid(tiles, n);
        if (op == Direct) {
            all_scores<<<warps, threads>>>(w.p, q.p, rows, exact.p);
            dense_max<<<grid, threads>>>(exact.p, rows, parts.p);
        } else if (op == FP32) {
            const float one = 1, zero = 0;
            BLAS(cublasSgemm(handle, CUBLAS_OP_T, CUBLAS_OP_N, rows, n, width, &one, fw.p, width,
                             fx.p, width, &zero, scores.p, rows));
            GPU(cudaMemsetAsync(top.p, 0, n * sizeof(Key)));
            fp_top<<<grid, threads>>>(scores.p, rows, top.p);
            return;
        } else {
            if (op == Bytes)
                packed<<<warps, threads>>>(u.p, v.p, rows, dots.p);
            else {
                const int one = 1, zero = 0;
                BLAS(cublasGemmEx(handle, CUBLAS_OP_T, CUBLAS_OP_N, rows, 2 * n, width, &one, u.p,
                                  CUDA_R_8I, width, v.p, CUDA_R_8I, width, &zero, dots.p,
                                  CUDA_R_32I, rows, CUBLAS_COMPUTE_32I,
                                  CUBLAS_GEMM_DEFAULT_TENSOR_OP));
            }
            intervals<<<grid, threads>>>(dots.p, meta.p, q.p, rows, lo.p, hi.p, parts.p);
            finish<<<n, threads>>>(parts.p, tiles, floors.p);
            refine<<<grid, threads>>>(w.p, q.p, rows, hi.p, floors.p, parts.p);
        }
        finish<<<n, threads>>>(parts.p, tiles, winner.p);
    }

    void poison() {
        dots.fill();
        lo.fill();
        hi.fill();
        exact.fill();
        parts.fill();
        floors.fill();
        scores.fill();
        top.fill();
        winner.fill();
    }

    vector<Result> read_ids(int n) {
        vector<Result> v(n);
        winner.get(v);
        return v;
    }

    static void verify_ids(const vector<Result> &v, const vector<Result> &wanted, int visits) {
        CHECK(v.size() == wanted.size());
        for (size_t i = 0; i < v.size(); ++i)
            CHECK(v[i].id == wanted[i].id && v[i].value == wanted[i].value &&
                  v[i].visited == (visits ? visits : wanted[i].visited));
    }

    vector<Key> validate(int n, const char *path, vector<Result> &wanted) {
        Values out(rows * n);
        vector<HeadScore> tmp(rows * n);
        poison();
        launch(Direct, n);
        GPU(cudaDeviceSynchronize());
        auto start = Clock::now();
        auto dense = read_ids(n);
        exact.get(out.exact);
        double readback = elapsed(start);

        poison();
        launch(Bytes, n);
        GPU(cudaDeviceSynchronize());
        start = Clock::now();
        lo.get(out.lo);
        hi.get(out.hi);
        auto bytes = read_ids(n);
        readback += elapsed(start);
        wanted = out.verify(rows, n);
        verify_ids(dense, wanted, rows);
        verify_ids(bytes, wanted, 0);

        poison();
        launch(Gemm, n);
        GPU(cudaDeviceSynchronize());
        lo.get(tmp);
        CHECK(tmp == out.lo);
        hi.get(tmp);
        CHECK(tmp == out.hi);
        verify_ids(read_ids(n), wanted, 0);
        std::printf("dense_and_dp4a_readback_ms %.5f\n", readback);

        poison();
        launch(FP32, n);
        GPU(cudaDeviceSynchronize());
        vector<float> fp(n * rows);
        vector<Key> keys(n);
        scores.get(fp);
        top.get(keys);
        for (int j = 0; j < n; ++j) {
            int start_index = j * rows;
            int id = 0;
            for (int i = 0; i < rows; ++i) {
                CHECK(std::isfinite(fp[start_index + i]));
                if (fp[start_index + i] > fp[start_index + id]) id = i;
            }
            CHECK(unsigned(~keys[j]) == unsigned(id));
            std::printf("sgemm %d winner %d exact %d\n", j, id, wanted[j].id);
        }
        out.write(path, rows, n);
        return keys;
    }

    void time(int n, int seed, int block, int order, Method op, FILE *file,
              const vector<Result> &wanted, const vector<Key> &keys) {
        // Invalidate answers between trials. Validation above additionally
        // overwrites intermediates before each algorithm. Do not time this.
        winner.fill();
        top.fill();
        GPU(cudaDeviceSynchronize());
        GPU(cudaEventRecord(begin));
        auto start = Clock::now();
        launch(op, n);
        double dispatch = elapsed(start);
        GPU(cudaEventRecord(end));
        GPU(cudaEventSynchronize(end));
        double wall = elapsed(start);
        float device;
        GPU(cudaEventElapsedTime(&device, begin, end));
        auto copy = Clock::now();
        if (op == FP32) {
            vector<Key> observed(n);
            top.get(observed);
            CHECK(observed == keys);
        } else
            verify_ids(read_ids(n), wanted, op == Direct ? rows : 0);
        double verify = elapsed(copy);
        CHECK(device > 0 && std::isfinite(device));
        CHECK(std::fprintf(file, "%d,%d,%d,%d,%s,%.8f,%.8f,%.8f,%.8f\n", n, seed, block, order,
                           names[op], device, dispatch, wall, verify) > 0);
    }

    void measure(int n, const char *path, FILE *file) {
        vector<Result> wanted;
        vector<Key> keys = validate(n, path, wanted);
        if (!file) return;
        for (int seed : {4173, 28144, 63019}) {
            std::mt19937 rng(seed);
            for (int b = -2; b < 30; ++b) {
                Method order[] = {Direct, Bytes, Gemm, FP32};
                std::shuffle(order, order + 4, rng);
                for (int k = 0; k < 4; ++k)
                    time(n, seed, b, k, order[k], file, wanted, keys);
                CHECK(!std::fflush(file));
            }
            std::printf("measured %d %d\n", n, seed);
            CHECK(!std::fflush(stdout));
        }
    }
};

void run(const Inputs &a, const char *path) {
    cudaDeviceProp info;
    int version, driver;
    GPU(cudaGetDeviceProperties(&info, 0));
    GPU(cudaRuntimeGetVersion(&version));
    GPU(cudaDriverGetVersion(&driver));
    std::printf("device %s sm%d%d SMs %d memory %zu runtime %d driver %d\n", info.name, info.major,
                info.minor, info.multiProcessorCount, info.totalGlobalMem, version, driver);
    CHECK(info.warpSize == 32 && info.major == 7 && info.minor == 5);
    Trial trial(a);
    if (a.count == 16 && a.rows == max_rows) {
        FILE *f = std::fopen("projection.csv", "wb");
        CHECK(f &&
              std::fputs(
                  "queries,seed,block,order,method,device_ms,submit_ms,sync_ms,read_verify_ms\n",
                  f) >= 0);
        trial.measure(1, path, f);
        trial.measure(a.count, path, f);
        CHECK(!std::fclose(f));
    } else
        trial.measure(a.count, path, nullptr);
}
#endif
} // namespace

int main(int argc, char **argv) {
    CHECK(argc == 4);
    Inputs a(argv[1], argv[2]);
    run(a, argv[3]);
    CHECK(!std::fflush(stdout));
    return 0;
}
