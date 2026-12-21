#ifndef ASIF_PILOT_CUH
#define ASIF_PILOT_CUH
#include <cstddef>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>

namespace pilot {
inline void check(bool ok, int line) {
    if (!ok) {
        std::fprintf(stderr, "pilot check failed at line %d\n", line);
        std::exit(1);
    }
}
#define CHECK(x) pilot::check(bool(x), __LINE__)
#define GPU(x)                                                                                     \
    do {                                                                                           \
        auto e = (x);                                                                              \
        if (e != cudaSuccess) {                                                                    \
            std::fprintf(stderr, "%s\n", cudaGetErrorString(e));                                   \
            CHECK(false);                                                                          \
        }                                                                                          \
    } while (0)

template <typename T> struct Device {
    T *p;
    size_t n;
    explicit Device(size_t count) : p(nullptr), n(count) {
        GPU(cudaMalloc(reinterpret_cast<void **>(&p), n * sizeof(T)));
    }
    ~Device() { GPU(cudaFree(p)); }
    Device(const Device &) = delete;
    Device &operator=(const Device &) = delete;
    void upload(const T *src) { GPU(cudaMemcpy(p, src, n * sizeof(T), cudaMemcpyHostToDevice)); }
    void download(T *out) { GPU(cudaMemcpy(out, p, n * sizeof(T), cudaMemcpyDeviceToHost)); }
};

inline void identify() {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    cudaDeviceProp prop{};
    int runtime, driver;
    GPU(cudaGetDeviceProperties(&prop, 0));
    GPU(cudaRuntimeGetVersion(&runtime));
    GPU(cudaDriverGetVersion(&driver));
    std::printf("pilot name=%s arch=%d.%d sm=%d memory=%zu warp=%d runtime=%d driver_api=%d\n",
                prop.name, prop.major, prop.minor, prop.multiProcessorCount, prop.totalGlobalMem,
                prop.warpSize, runtime, driver);
    CHECK(prop.major == 7 && prop.minor == 5 && prop.warpSize == 32);
}
} // namespace pilot
#endif
