// Ordinary input programs. The compiler alone selects the fast path.
typedef __SIZE_TYPE__ size_t;

float square_sum(const float *x, size_t n) {
    double s = 0;
    for (size_t i = 0; i < n; ++i) s += (double)(x[i] * x[i]);
    return (float)s;
}

float square_mean(const float *x, unsigned n) {
    double s = 0;
    for (unsigned i = 0; i < n; ++i) s += (double)(x[i] * x[i]);
    return (float)(s / n);
}

void normalize_rows(const float *restrict x, float *restrict y, unsigned n, unsigned rows, float eps) {
    for (unsigned r = 0; r < rows; ++r, x += n, y += n) {
        double s = 0;
        for (unsigned i = 0; i < n; ++i) s += (double)(x[i] * x[i]);
        float a = 1.0f / __builtin_sqrtf((float)(s / n) + eps);
        for (unsigned i = 0; i < n; ++i) y[i] = x[i] * a;
    }
}
