/* Use the actual model kernel. Send every result word to an integer oracle. */
#define main smol_unused_main
#include "asif_smol_cuda.cu"
#undef main
#include <vector>

int main(int argc, char **argv) {
    if (argc != 3 || strcmp(argv[1], "--sparse")) return 2;
    const unsigned d = (unsigned)atoi(argv[2]);
    if (d != 32 && d != 64 && d != 96 && d != 576) return 2;
    const unsigned rows = d == 64 ? 5 : 4096;
    const size_t n = (size_t)rows * d;
    std::vector<float> x(n, 0), w(d, 1), out(n, -1);
    if (d == 64) {
        x[0] = 1;
        x[32] = host_u2f(0x3f800801);
        x[d] = host_u2f(1);
        x[2*d] = host_u2f(0x80000001);
        x[3*d] = host_u2f(0x80000000);
        x[4*d] = host_u2f(0x7fffff);
    } else {
        for (unsigned i = 0; i < rows; ++i) x[i*d] = (i + 1) / 128.0f;
    }
#ifdef ASIF_HOST_ONLY
    host_rmsnorm32(out.data(), x.data(), w.data(), rows, d, 1e-5f);
#else
    int driver, runtime;
    CUDA_OK(cudaDriverGetVersion(&driver));
    CUDA_OK(cudaRuntimeGetVersion(&runtime));
    fprintf(stderr, "CUDA driver API=%d runtime=%d\n", driver, runtime);
    float *dx, *dw, *dy;
    CUDA_OK(cudaMalloc(&dx, n * 4));
    CUDA_OK(cudaMalloc(&dy, n * 4));
    CUDA_OK(cudaMalloc(&dw, d * 4));
    CUDA_OK(cudaMemcpy(dx, x.data(), n * 4, cudaMemcpyHostToDevice));
    CUDA_OK(cudaMemcpy(dw, w.data(), d * 4, cudaMemcpyHostToDevice));
    CUDA_OK(cudaMemset(dy, 0xff, n * 4));
    k_smol_rmsnorm32<<<rows, 32>>>(dy, dx, dw, rows, d, 1e-5f);
    CUDA_OK(cudaGetLastError());
    CUDA_OK(cudaDeviceSynchronize());
    CUDA_OK(cudaMemcpy(out.data(), dy, n * 4, cudaMemcpyDeviceToHost));
    CUDA_OK(cudaFree(dx));
    CUDA_OK(cudaFree(dw));
    CUDA_OK(cudaFree(dy));
#endif
    return fwrite(out.data(), 4, n, stdout) == n && !fflush(stdout) ? 0 : 1;
}
