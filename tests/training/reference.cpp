// Independent specification for the fixed scientific experiment and
// variable-size training probes. No kernel headers or native libm results.
// Stream little-endian binary32 planes, in the order given in main.
#include <mpfr.h>

#include <algorithm>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string_view>
#include <utility>
#include <vector>

using Plane = std::vector<float>;
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float) == 4);
static_assert(std::endian::native == std::endian::little);

[[noreturn]] static void fail(const char *msg) {
    std::fprintf(stderr, "%s\n", msg);
    std::exit(1);
}

// MPFR's exponent is that of a significand in [1/2,1). At precision
// 24, emin = -148 sets the quantum to 2^-149. Carry the ternary value
// through subnormalization to avoid rounding twice.
class Binary32 {
    mpfr_t a, b, c, out;
    static constexpr auto rn = MPFR_RNDN;

    static void load(mpfr_ptr p, float x) {
        if (mpfr_set_flt(p, x, rn) != 0 || !mpfr_number_p(p))
            fail("nonfinite operand or inexact input");
    }
    float result(int ternary) {
        mpfr_subnormalize(out, ternary, rn);
        if (!mpfr_number_p(out)) fail("nonfinite result outside test domain");
        return mpfr_get_flt(out, rn);
    }

public:
    Binary32() {
        if (mpfr_set_emin(-148) || mpfr_set_emax(128)) fail("MPFR exponent range");
        mpfr_inits2(24, a, b, c, out, (mpfr_ptr)nullptr);
    }
    ~Binary32() { mpfr_clears(a, b, c, out, (mpfr_ptr)nullptr); }
    Binary32(const Binary32 &) = delete;
    Binary32 &operator=(const Binary32 &) = delete;

    float add(float x, float y) {
        load(a, x);
        load(b, y);
        return result(mpfr_add(out, a, b, rn));
    }
    float mul(float x, float y) {
        load(a, x);
        load(b, y);
        return result(mpfr_mul(out, a, b, rn));
    }
    float reciprocal(float x) {
        load(a, x);
        return result(mpfr_ui_div(out, 1, a, rn));
    }
    float rsqrt(float x) {
        load(a, x);
        return result(mpfr_rec_sqrt(out, a, rn));
    }
    float cospi(float x) {
        load(a, x);
        return result(mpfr_cospi(out, a, rn));
    }
    float sinpi(float x) {
        load(a, x);
        return result(mpfr_sinpi(out, a, rn));
    }
    float power(float x) {
        load(a, x);
        return result(mpfr_exp2(out, a, rn));
    }
    float product_error(float x, float y, float p) {
        load(a, x);
        load(b, y);
        load(c, -p);
        return result(mpfr_fma(out, a, b, c, rn));
    }
    float sum_error(float x, float y, float s) {
        load(a, x);
        load(b, y);
        load(c, -s);
        mpfr_ptr terms[] = {a, b, c};
        return result(mpfr_sum(out, terms, 3, rn));
    }
} fp;

static void emit(const Plane &x) {
    if (std::fwrite(x.data(), sizeof(float), x.size(), stdout) != x.size())
        fail("failed to write output");
}

static Plane input(int n) {
    Plane a(n);
    if (std::fread(a.data(), sizeof(float), n, stdin) != a.size())
        fail("short input");
    for (float x : a)
        if (!std::isfinite(x)) fail("expected finite input");
    return a;
}

struct Sequence {
    uint32_t state;
    float next(int scale = 23) {
        state = 1664525u * state + 1013904223u;
        // Exact integer conversion and exact power of two.
        return std::ldexp(float(int(state >> 8) - (1 << 23)), -scale);
    }
};

// Each residual here is a *single* rounding of the exact error.
// In particular this does not implement TwoSum by chained differences.
template <typename Left, typename Right>
static float dot(int size, Left left, Right right) {
    float total = 0, correction = 0;
    for (int i = 0; i < size; ++i) {
        const float x = left(i), y = right(i);
        const float p = fp.mul(x, y);
        const float t = fp.add(total, p);
        const float e = fp.product_error(x, y, p);
        const float q = fp.sum_error(total, p, t);
        correction = fp.add(correction, fp.add(q, e));
        total = t;
    }
    return fp.add(total, correction);
}

using Complex = std::pair<float, float>;
using Signal = std::vector<Complex>;

// Recursive decimation in time, no bit-reversal pass.
static Signal fft(const Complex *x, int stride, int n) {
    if (n == 1) return {*x};
    const int h = n / 2;
    auto a = fft(x, 2 * stride, h);
    auto b = fft(x + stride, 2 * stride, h);
    Signal y(n);
    for (int i = 0; i < h; ++i) {
        const float angle = -float(i) / float(h);
        const float c = fp.cospi(angle), s = fp.sinpi(angle);
        const auto [r, t] = b[i];
        const float u = fp.add(fp.mul(c, r), -fp.mul(s, t));
        const float v = fp.add(fp.mul(c, t), fp.mul(s, r));
        y[i] = {fp.add(a[i].first, u), fp.add(a[i].second, v)};
        y[i + h] = {fp.add(a[i].first, -u), fp.add(a[i].second, -v)};
    }
    return y;
}

static void spectrum() {
    Sequence rng{0x1024f00d};
    Signal x(1024);
    for (auto &z : x) z = {rng.next(), rng.next()};
    Signal y = fft(x.data(), 1, 1024);
    Plane real, imag, psd;
    for (auto [r, t] : y) {
        real.push_back(r);
        imag.push_back(t);
        psd.push_back(fp.add(fp.mul(r, r), fp.mul(t, t)));
    }
    emit(real);
    emit(imag);
    emit(psd);
}

static auto row(const Plane &a, int start) {
    return [&a, start](int k) { return a[start + k]; };
}

static auto column(const Plane &a, int start, int cols) {
    return [&a, start, cols](int k) { return a[start + k * cols]; };
}

// Left-looking row construction and forward solve in one traversal.
static void solve() {
    constexpr int n = 64;
    Sequence rng{0xc01e5640};
    Plane u(n * 8), l(n * n), inverse(n), y(n), x(n);
    for (int i = 0; i < n; ++i) {
        float rhs = rng.next();
        for (int k = 0; k < 8; ++k) u[i * 8 + k] = rng.next(24);
        for (int j = 0; j <= i; ++j) {
            float gram = dot(8, row(u, 8 * i), row(u, 8 * j));
            float a = fp.mul(0.25f, gram);
            if (i == j) a = fp.add(8, a);
            float diff = fp.add(a, -dot(j, row(l, n * i), row(l, n * j)));
            if (i == j) inverse[i] = fp.rsqrt(diff);
            l[i * n + j] = fp.mul(diff, inverse[j]);
        }
        y[i] = fp.mul(inverse[i], fp.add(rhs, -dot(i, row(l, n * i), row(y, 0))));
    }
    for (int i = n - 1; i >= 0; --i) {
        float d = dot(n - 1 - i, column(l, n * (i + 1) + i, n), row(x, i + 1));
        x[i] = fp.mul(inverse[i], fp.add(y[i], -d));
    }
    emit(l);
    emit(x);
}

static void attention(const Plane &q, const Plane &k, const Plane &v, const Plane &dy, int n) {
    constexpr int d = 64;
    const float score_scale = std::bit_cast<float>(uint32_t(0x3e38aa3b));
    Plane p(n * n), y(n * d), ds(n * n), dq(n * d), dk(n * d), dv(n * d), delta(n);
    for (int i = 0; i < n; ++i) {
        Plane w(i + 1);
        for (int j = 0; j <= i; ++j)
            w[j] = fp.mul(score_scale, dot(d, row(q, i * d), row(k, j * d)));
        float peak = *std::max_element(w.begin(), w.end());
        float sum = 0;
        for (float &t : w) {
            t = fp.power(fp.add(t, -peak));
            sum = fp.add(sum, t);
        }
        float inv = fp.reciprocal(sum);
        for (int j = 0; j <= i; ++j) p[i * n + j] = fp.mul(inv, w[j]);
        for (int h = 0; h < d; ++h)
            y[i * d + h] = dot(i + 1, row(p, i * n), column(v, h, d));
        delta[i] = dot(d, row(y, i * d), row(dy, i * d));
        for (int j = 0; j <= i; ++j) {
            float dp = dot(d, row(dy, i * d), row(v, j * d));
            ds[i * n + j] = fp.mul(0.125f, fp.mul(p[i * n + j], fp.add(dp, -delta[i])));
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int h = 0; h < d; ++h) {
            dq[i * d + h] = dot(i + 1, row(ds, i * n), column(k, h, d));
            dk[i * d + h] = dot(n - i, column(ds, i * n + i, n), column(q, i * d + h, d));
            dv[i * d + h] = dot(n - i, column(p, i * n + i, n), column(dy, i * d + h, d));
        }
    }
    for (auto plane : {&p, &y, &ds, &dq, &dk, &dv, &delta}) emit(*plane);
}

static void gemm(const Plane &a, const Plane &b, int m, int k, int n) {
    Plane c(m * n);
    for (int j = 0; j < n; ++j)
        for (int i = 0; i < m; ++i)
            c[i * n + j] = dot(k, row(a, i * k), column(b, j, n));
    emit(c);
}

static int dim(std::string_view s) {
    int n;
    auto end = s.data() + s.size();
    auto r = std::from_chars(s.data(), end, n);
    if (r.ec != std::errc{} || r.ptr != end || n < 1 || n > 4096)
        fail("expected dimension 1..4096");
    return n;
}

int main(int argc, char **argv) {
    if (argc == 1) {
        spectrum();
        solve();
        Sequence weights{0xf1a54b2d};
        Plane q(4096), k(4096), v(4096), dy(4096);
        for (int i = 0; i < 4096; ++i)
            for (auto a : {&q, &k, &v, &dy}) (*a)[i] = weights.next(24);
        for (auto a : {&q, &k, &v, &dy}) emit(*a);
        attention(q, k, v, dy, 64);
        Sequence matrices{0xd0726e33};
        Plane a(4096), b(4096);
        for (int i = 0; i < 4096; ++i) {
            a[i] = matrices.next();
            b[i] = matrices.next();
        }
        gemm(a, b, 64, 64, 64);
    } else if (argc == 3 && std::string_view(argv[1]) == "attention") {
        int n = dim(argv[2]);
        Plane q = input(n * 64), k = input(n * 64), v = input(n * 64), dy = input(n * 64);
        attention(q, k, v, dy, n);
    } else if (argc == 5 && std::string_view(argv[1]) == "gemm") {
        int m = dim(argv[2]), k = dim(argv[3]), n = dim(argv[4]);
        Plane a = input(m * k), b = input(k * n);
        gemm(a, b, m, k, n);
    } else {
        fail("use no arguments, attention T, or gemm M K N");
    }
    if (argc != 1 && (std::getc(stdin) != EOF || std::ferror(stdin))) fail("bad input length");
    return std::fflush(stdout) != 0;
}
