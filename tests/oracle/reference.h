#pragma once
#include "ball.h"
#include <cmath>
#include <optional>

namespace reference {
enum Function {
#define FUNCTION(name) F_##name,
#include "functions.inc"
#undef FUNCTION
  Count
};
constexpr const char *names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};

// These constants solve E[SELU(Z)] = 0 and E[SELU(Z)^2] = 1 for
// standard normal Z. Do not seed the oracle with rounded coefficients.
inline Ball selu(const Ball &x, bool negative) {
  // A shard visits millions of arguments. Reuse only bounds computed
  // for the current refinement precision, including after a retry.
  static thread_local slong cached = 0;
  static thread_local Ball alpha, scale;
  if (cached != precision) {
    auto sqrt = unary<arb_sqrt>;
    auto exp = unary<arb_exp>;
    auto erfc = unary<arb_hypgeom_erfc>;
    Ball m = exp(0.5) * erfc(1 / sqrt(2));
    alpha = sqrt(2 / pi()) / (1 - m);
    scale = sqrt(2 / (1 + alpha * alpha * (exp(2) * erfc(sqrt(2)) - 2 * m + 1)));
    cached = precision;
  }
  return scale * (negative ? alpha * unary<arb_expm1>(x) : x);
}

inline Ball real(Function f, double d) {
  Ball x(d), a(std::abs(d));
  int sign = d < 0 ? -1 : 1;
  auto exp = unary<arb_exp>;
  auto expm1 = unary<arb_expm1>;
  auto log = unary<arb_log>;
  auto log1p = unary<arb_log1p>;
  auto sqrt = unary<arb_sqrt>;
  auto erfc = unary<arb_hypgeom_erfc>;
  auto tanh = unary<arb_tanh>;
  auto cosh = unary<arb_cosh>;
  auto atan = unary<arb_atan>;
  auto cdf = [&](const Ball &z) { return erfc(-z / sqrt(2)) / 2; };
  auto softplus = [&](const Ball &z) { return log1p(exp(z)); };
#ifndef AS_IF_LOG_POWER_CONTROL
  // At a midpoint exp(x log b) can straddle the tie indefinitely.
  // These bounded integer powers are exact at the initial 96 bits:
  // 2^n needs just one bit, 2^n - 1 needs |n|, and 10^28 < 2^94.
  if ((f == F_exp2f || f == F_exp2m1f) &&
      std::abs(d) <= (f == F_exp2f ? 1075 : 96) && d == std::trunc(d)) {
    Ball p(1);
    arb_mul_2exp_si(p.v, p.v, slong(d));
    return f == F_exp2f ? p : p - 1;
  }
  if ((f == F_exp10f || f == F_exp10m1f) && d >= 0 && d <= 28 &&
      d == std::trunc(d)) {
    Ball p, ten(10);
    arb_pow_ui(p.v, ten.v, ulong(d), precision);
    return f == F_exp10f ? p : p - 1;
  }
#endif
  switch (f) {
  case F_exp2f:
    return exp(x * log(2));
  case F_log2f:
    return log(x) / log(2);
  case F_sinf:
    return unary<arb_sin>(x);
  case F_cosf:
    return unary<arb_cos>(x);
  case F_tanhf:
    return tanh(x);
  case F_erff:
    return unary<arb_hypgeom_erf>(x);
  case F_sigmoidf:
    return 1 / (1 + exp(-x));
  case F_siluf:
    return x / (1 + exp(-x));
  case F_geluf:
    return x * cdf(x);
  case F_expf:
    return exp(x);
  case F_logf:
    return log(x);
  case F_atanf:
    return atan(x);
  case F_asinf:
    return unary<arb_asin>(x);
  case F_acosf:
    return unary<arb_acos>(x);
  case F_sinhf:
    return unary<arb_sinh>(x);
  case F_coshf:
    return cosh(x);
  case F_asinhf:
    return unary<arb_asinh>(x);
  case F_atanhf:
    return unary<arb_atanh>(x);
  case F_expm1f:
    return expm1(x);
  case F_log1pf:
    return log1p(x);
  case F_exp10f:
    return exp(x * log(10));
  case F_log10f:
    return log(x) / log(10);
  case F_acoshf:
    return unary<arb_acosh>(x);
  case F_tanf:
    return unary<arb_tan>(x);
  case F_erfcf:
    return erfc(x);
  case F_sinpif:
    return unary<arb_sin_pi>(x);
  case F_cospif:
    return unary<arb_cos_pi>(x);
  case F_tanpif:
    return unary<arb_tan_pi>(x);
  case F_cbrtf:
    return sign * cubeRoot(a);
  case F_rsqrtf:
    return 1 / sqrt(x);
  case F_exp2m1f:
    return expm1(x * log(2));
  case F_log2p1f:
    return log1p(x) / log(2);
  case F_exp10m1f:
    return expm1(x * log(10));
  case F_log10p1f:
    return log1p(x) / log(10);
  case F_asinpif:
    return unary<arb_asin>(x) / pi();
  case F_acospif:
    return unary<arb_acos>(x) / pi();
  case F_atanpif:
    return atan(x) / pi();
  case F_softplusf:
    return softplus(x);
  case F_logsigmoidf:
    return -softplus(-x);
  case F_mishf:
    return x * tanh(softplus(x));
  case F_normcdff:
    return cdf(x);
  case F_erfcxf:
    return exp(x * x) * erfc(x);
  case F_erfinvf:
    return unary<arb_hypgeom_erfinv>(x);
  case F_normcdfinvf:
    return -sqrt(2) * unary<arb_hypgeom_erfcinv>(x * 2);
  case F_rcbrtf:
    return sign / cubeRoot(a);
  case F_erfcinvf:
    return unary<arb_hypgeom_erfcinv>(x);
  case F_tgammaf:
    return unary<arb_gamma>(x);
  case F_lgammaf: {
    Ball g = unary<arb_gamma>(x);
    arb_abs(g.v, g.v);
    return log(g);
  }
  case F_j0f:
    return binary<arb_hypgeom_bessel_j>(0, a);
  case F_j1f:
    return sign * binary<arb_hypgeom_bessel_j>(1, a);
  case F_y0f:
    return binary<arb_hypgeom_bessel_y>(0, x);
  case F_y1f:
    return binary<arb_hypgeom_bessel_y>(1, x);
  case F_i0f:
    return binary<arb_hypgeom_bessel_i>(0, a);
  case F_i1f:
    return sign * binary<arb_hypgeom_bessel_i>(1, a);
  case F_i0ef:
    return binary<arb_hypgeom_bessel_i_scaled>(0, a);
  case F_i1ef:
    return sign * binary<arb_hypgeom_bessel_i_scaled>(1, a);
  case F_k0f:
    return binary<arb_hypgeom_bessel_k>(0, x);
  case F_k1f:
    return binary<arb_hypgeom_bessel_k>(1, x);
  case F_k0ef:
    return binary<arb_hypgeom_bessel_k_scaled>(0, x);
  case F_k1ef:
    return binary<arb_hypgeom_bessel_k_scaled>(1, x);
  case F_sincf:
    return unary<arb_sinc_pi>(x);
  case F_logitf:
    return log(x / (1 - x));
  case F_log1mexpf:
    return log1p(-exp(-x));
  case F_digammaf:
    return unary<arb_digamma>(x);
  case F_trigammaf: {
    if (d > 0)
      return trigamma(x);
    Ball s = unary<arb_sin_pi>(x);
    return pi() * pi() / (s * s) - trigamma(1 - x);
  }
  case F_logndtrf: {
    if (d > 0)
      return log1p(-cdf(-x));
    if (d > -1024)
      return log(cdf(x));
    // Integrating the normal tail by parts bounds Phi(-a) between
    // phi(a)/(a + 1/a) and phi(a)/a. Avoid exp(-a^2/2) here.
    Ball upper = -x * x / 2 - log(2 * pi()) / 2 - log(a);
    Ball z = 1 / (x * x);
    Ball result;
    if (precision == 96) {
      Ball lower = upper - log1p(z);
      arb_union(result.v, lower.v, upper.v, precision);
      return result;
    }
    // Refine the analytic width as well as the arithmetic. See
    // docs/math-audit.md for the signed integral remainder. For even n
    // the partial sums of degrees n-1 and n bracket a Phi(-a) / phi(a).
    Ball sum(1), term(1);
    const slong n = precision / 48;
    for (slong k = 1; k <= n; ++k) {
      term = term * (1 - 2*k) * z;
      sum = sum + term;
    }
    Ball lower = sum - term;
    arb_union(result.v, lower.v, sum.v, precision);
    return upper + log(result);
  }
  case F_exprelf:
    return expm1(x) / x;
  case F_logerfcf:
    return log(erfc(x));
  case F_lambert_w0f:
    return lambertW(x);
  case F_cloglogf:
    return log(-log1p(-x));
  case F_invcloglogf:
    return -expm1(-exp(x));
  case F_softsignf:
    return x / (1 + a);
  case F_e1f:
    return binary<arb_hypgeom_expint>(1, x);
  case F_e1ef:
    return exp(x) * binary<arb_hypgeom_expint>(1, x);
  case F_eluf:
    return d < 0 ? expm1(x) : x;
  case F_seluf:
    return selu(x, d < 0);
  case F_invsoftplusf:
    return log(expm1(x));
  case F_exp_neg_sqf:
    return exp(-x * x);
  case F_gelu_tanhf: {
    Ball t = sqrt(2 / pi()) * (x + (44715 * x * x * x) / 1000000);
    return x / (1 + exp(-2 * t));
  }
  case F_logcoshf:
    return log(cosh(x));
  case F_dawsnf:
    return sqrt(pi()) * exp(-x * x) * unary<arb_hypgeom_erfi>(x) / 2;
  case F_rsqrt1pf:
    return 1 / sqrt(1 + x);
  case F_sqrt1pm1f:
    return sqrt(1 + x) - 1;
  case F_hypot1f:
    return sqrt(1 + x * x);
  case F_log1p_div_xf:
    return log1p(x) / x;
  case F_tanh_over_xf:
    return tanh(x) / x;
  case F_atan_over_xf:
    return atan(x) / x;
  case F_sinh_over_xf:
    return unary<arb_sinh>(x) / x;
  case F_sigmoid_derivf:
    return 1 / (2 + 2 * cosh(x));
  case F_tanh_derivf:
    return 1 / (cosh(x) * cosh(x));
  case F_coshm1f:
    return cosh(x) - 1;
  case F_lorentz_gammaf:
    return 1 / sqrt(1 - x * x);
  case F_norm_pdf_f:
    return exp(-x * x / 2) / sqrt(2 * pi());
  case F_log_norm_pdf_f:
    return -(x * x + log(2 * pi())) / 2;
  case F_cauchy_cdff:
    return 0.5 + atan(x) / pi();
  case F_cauchy_pdff:
    return 1 / (pi() * (1 + x * x));
  case F_log_cauchy_pdff:
    return -log(pi() * (1 + x * x));
  case F_laplace_cdff:
    return d < 0 ? exp(x) / 2 : 1 - exp(-x) / 2;
  case F_gumbel_cdff:
    return exp(-exp(-x));
  case F_sechf:
    return 1 / cosh(x);
  default:
    std::abort();
  }
}
} // namespace reference
