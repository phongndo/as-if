// Compare the internal scale test and every public output using
// independent streams. In-place rows end at the same guard page.
#include "mean_io.h"
#include "observed_scale.h"

int main(void) {
    environment();
    const uint32_t max_n = 65536;
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && sizeof(float) == 4 && sizeof(double) == 8);
    size_t bytes = (((max_n + 1) * 4 + page - 1) / page) * page;
    float *input = prepare(bytes, page), *output = prepare(bytes, page);
#if !AS_IF_MEAN_X86
    puts("portable");
#elif defined(__AVX512F__)
    puts("avx512");
#else
    puts("avx2");
#endif
    uint32_t probes = read32();
    require(probes);
    for (uint32_t i = 0; i < probes; ++i) {
        double t;
        float eps;
        uint32_t n = read32();
        require(fread(&t, 8, 1, stdin) == 1);
        require(fread(&eps, 4, 1, stdin) == 1);
        float out = -1.0f;
        uint32_t hit = as_if_try_scale(t, n, n ? 1.0 / (double)n : 0, eps, &out);
        emit(&hit, 4);
        emit(&out, 4);
    }
    uint32_t cases = read32();
    require(cases);
    for (uint32_t i = 0; i < cases; ++i) {
        uint32_t n = read32(), rows = read32();
        float eps;
        require(!rows || n <= max_n / rows);
        require(fread(&eps, 4, 1, stdin) == 1);
        size_t len = n * rows;
        float *x = input - len, *y = output - len;
        x[-1] = y[-1] = -17.0f;
        if (len) require(fread(x, 4, len, stdin) == len && fread(y, 4, len, stdin) == len);
        as_if_rms_observed(x, y, n, rows, eps);
        if (len) {
            emit(x, len * 4);
            emit(y, len * 4);
        }
        as_if_rms_observed(x, x, n, rows, eps);
        if (len) emit(x, len * 4);
        require(x[-1] == -17.0f && y[-1] == -17.0f);
    }
    require(getc(stdin) == EOF && !ferror(stdin));
    require(!munmap((unsigned char *)input - bytes, bytes + page));
    require(!munmap((unsigned char *)output - bytes, bytes + page));
    emit(&cases, 4);
    environment();
    return fflush(stdout) || ferror(stdout);
}
