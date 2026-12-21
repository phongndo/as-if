// Qwen3-8B output shape, synthetic BF16 row weights widened to FP32.
// Write raw scores even on a numerical prediction failure.
#include "pilot.cuh"
#include <cublas_v2.h>
#include <algorithm>
#include <cstring>
#include <vector>

namespace {
using namespace pilot;
constexpr int width = 4096, rows = 151936, period = 8190;
struct Probe {
    uint16_t index[4], value[4];
    uint32_t one, many;
};
static_assert(sizeof(Probe) == 24);
#define BLAS(x) CHECK((x) == CUBLAS_STATUS_SUCCESS)

float bits(uint32_t u) {
    float v;
    std::memcpy(&v, &u, 4);
    return v;
}

Probe fixture(const std::vector<Probe> &data, int epoch, int row) {
    if (epoch == 2) {
        if (row == 0)
            return data[period - 2];
        if (row == 1)
            return {{0}, {0x3300}, 0x33000000, 0x33000000};
        return {};
    }
    return data[(row + 17 * epoch) % period];
}
} // namespace

int main() {
    identify();
    std::vector<Probe> data(period);
    auto *f = std::fopen("probes.bin", "rb");
    CHECK(f && std::fread(data.data(), sizeof(Probe), period, f) == period);
    CHECK(std::fgetc(f) == EOF && !std::ferror(f) && std::fclose(f) == 0);
    cublasHandle_t h;
    BLAS(cublasCreate(&h));
    BLAS(cublasSetMathMode(h, CUBLAS_DEFAULT_MATH));
    cublasMath_t mode;
    int version;
    BLAS(cublasGetMathMode(h, &mode));
    BLAS(cublasGetVersion(h, &version));
    CHECK(mode == CUBLAS_DEFAULT_MATH);
    std::printf("sgemm TN %d %d cuBLAS=%d mode=%d\n", rows, width, version, int(mode));
    Device<float> w(size_t(rows) * width), x(16 * width), out(rows * 16);
    std::vector<float> matrix(w.n), ones(x.n, 1.0f), y(out.n);
    x.upload(ones.data());
    auto *log = std::fopen("scores.bin", "wb");
    CHECK(log);
    bool correct = true;
    for (int phase = 0; phase < 3; phase++) {
        std::fill(matrix.begin(), matrix.end(), 0.0f);
        for (int row = 0; row < rows; row++) {
            auto probe = fixture(data, phase, row);
            for (int i = 0; i < 4; i++) {
                auto j = probe.index[i];
                CHECK(j < width);
                if (!probe.value[i])
                    continue;
                auto &dest = matrix[size_t(row) * width + j];
                CHECK(dest == 0.0f);
                dest = bits(uint32_t(probe.value[i]) << 16);
            }
        }
        w.upload(matrix.data());
        for (int q : {1, 16}) {
            const float one = 1, zero = 0;
            GPU(cudaMemset(out.p, 0xff, out.n * sizeof(float)));
            BLAS(cublasSgemm(h, CUBLAS_OP_T, CUBLAS_OP_N, rows, q, width, &one, w.p, width, x.p,
                             width, &zero, out.p, rows));
            GPU(cudaDeviceSynchronize());
            out.download(y.data());
            CHECK(std::fwrite(y.data(), 4, rows * q, log) == size_t(rows * q) &&
                  std::fflush(log) == 0);
            int wrong = 0;
            for (int j = 0; j < q; j++) {
                auto first = y.begin() + j * rows;
                for (int i = 0; i < rows; i++) {
                    auto v = fixture(data, phase, i);
                    uint32_t got;
                    std::memcpy(&got, &y[j * rows + i], 4);
                    auto expected = q == 1 ? v.one : v.many;
                    if (got != expected && ++wrong <= 3)
                        std::printf("sparse_error %d %d %d %d %08x %08x\n", phase, q, j, i, got,
                                    expected);
                }
                if (phase == 2) {
                    int winner = int(std::max_element(first, first + rows) - first);
                    std::printf("winner q=%d col=%d row=%d\n", q, j, winner);
                    correct &= winner == (q == 1 ? 0 : 1);
                }
            }
            std::printf("sparse phase=%d q=%d words=%d wrong=%d\n", phase, q, q * rows, wrong);
            correct &= wrong == 0;
        }
    }
    CHECK(std::fclose(log) == 0);
    BLAS(cublasDestroy(h));
    CHECK(correct);
}
