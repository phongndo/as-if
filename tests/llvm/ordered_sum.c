// These loops are also inputs to the benchmark. No hints to the compiler.
typedef __SIZE_TYPE__ size_t;

float row_sum(const float *x, unsigned n) {
    double s = 0;
    for (unsigned i = 0; i < n; i++) s += x[i];
    return (float)s;
}

float dot32(const float *x, const float *y, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; i++) s += x[i] * y[i];
    return (float)s;
}

float dot64(const float *x, const float *y, int n) {
    double s = 0;
    for (int i = 0; i < n; i++) s += (double)x[i] * (double)y[i];
    return (float)s;
}

void rows64(const float *x, const float *y, float *out, unsigned m, unsigned n) {
    for (unsigned j = 0; j < m; ++j, x += n) {
        double s = 0;
        for (unsigned i = 0; i < n; i++) s += (double)x[i] * (double)y[i];
        out[j] = (float)s;
    }
}

// The width comes from a tensor descriptor. The frontend may mask
// off the unused high bits after checking the signed loop bound.
float extent_sum(const float *x, const unsigned long long *width) {
    const int n = (int)*width;
    double s = 0;
    for (int i = 0; i < n; ++i) s += x[i];
    return (float)s;
}
