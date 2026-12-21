// Synthetic RMSNorm probe. k ones and n-k zeros give exact square sums,
// even with binary32 FMA and any ordinary reduction tree. Powers of two
// also give an exactly representable mean. Include real layer widths.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ggml-alloc.h>
#include <ggml-backend.h>
#include <vector>

#define CHECK(p)                                                                                   \
    do {                                                                                           \
        if (!(p)) {                                                                                \
            std::fprintf(stderr, "check failed at %d: %s\n", __LINE__, #p);                        \
            std::exit(2);                                                                          \
        }                                                                                          \
    } while (0)
static uint32_t word(float x) {
    uint32_t w;
    std::memcpy(&w, &x, 4);
    return w;
}
static void test(ggml_backend_t backend, const char *name, int n, float eps, bool reverse) {
    auto *ctx = ggml_init({2 << 20, nullptr, true});
    CHECK(ctx);
    auto *x = ggml_new_tensor_2d(ctx, GGML_TYPE_F32, n, n);
    auto *y = ggml_rms_norm(ctx, x, eps);
    auto *graph = ggml_new_graph(ctx);
    ggml_build_forward_expand(graph, y);
    CHECK(ggml_backend_supports_op(backend, y));
    auto buf = ggml_backend_alloc_ctx_tensors(ctx, backend);
    CHECK(buf);
    size_t size = size_t(n) * n;
    std::vector<float> input(size, 0.f), output(size), copy(size);
    for (int i = 0; i < n; i++) {
        int k = reverse ? n - i : i + 1;
        int j = reverse ? n - k : 0;
        std::fill_n(input.data() + i * n + j, k, 1.f);
    }
    auto bytes = size * 4;
    CHECK(ggml_nbytes(x) == bytes && ggml_nbytes(y) == bytes && x->data != y->data);
    ggml_backend_tensor_set(x, input.data(), 0, bytes);
    std::memset(output.data(), 0xff, bytes);
    ggml_backend_tensor_set(y, output.data(), 0, bytes);
    CHECK(ggml_backend_graph_compute(backend, graph) == GGML_STATUS_SUCCESS);
    ggml_backend_synchronize(backend);
    ggml_backend_tensor_get(x, copy.data(), 0, bytes);
    ggml_backend_tensor_get(y, output.data(), 0, bytes);
    CHECK(!std::memcmp(input.data(), copy.data(), bytes));
    for (int i = 0; i < n; i++) {
        int k = reverse ? n - i : i + 1;
        float s = output[i * n + (reverse ? n - 1 : 0)];
        CHECK(s > 0 && std::isfinite(s));
        for (int j = 0; j < n; j++) {
            CHECK(word(output[i * n + j]) == (input[i * n + j] ? word(s) : 0));
        }
        std::printf("rms %s %d %d %08x %d %08x\n", name, n, k, word(eps), int(reverse), word(s));
    }
    ggml_backend_buffer_free(buf);
    ggml_free(ctx);
}
int main() {
    static_assert(sizeof(float) == 4);
    ggml_backend_load_all();
    for (auto name : {"CPU", "MTL0"}) {
        auto dev = ggml_backend_dev_by_name(name);
        CHECK(dev);
        auto backend = ggml_backend_dev_init(dev, nullptr);
        CHECK(backend);
        std::printf("device %s %s %s\n", name, ggml_backend_dev_description(dev),
                    ggml_backend_name(backend));
        for (int n : {1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2304}) {
            for (float eps : {0.f, 1e-6f})
                for (bool reverse : {false, true})
                    test(backend, name, n, eps, reverse);
        }
        ggml_backend_free(backend);
    }
    std::puts("complete");
}
