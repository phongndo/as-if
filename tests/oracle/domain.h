#pragma once
#include "reference.h"

namespace reference {
// Continuous extensions and binary32 conventions where the real expression
// has no value or loses a zero sign. NaNs are compared by class.
inline float infinity(Function f, bool neg) {
  float inf = INFINITY;
  float s = neg ? -1 : 1;
  switch (f) {
  case F_exp2f:
  case F_expf:
  case F_exp10f:
  case F_softplusf:
  case F_exprelf:
    return neg ? 0 : inf;
  case F_sinf:
  case F_cosf:
  case F_tanf:
  case F_asinf:
  case F_acosf:
  case F_atanhf:
  case F_sinpif:
  case F_cospif:
  case F_tanpif:
  case F_asinpif:
  case F_acospif:
  case F_erfinvf:
  case F_normcdfinvf:
  case F_erfcinvf:
  case F_logitf:
  case F_cloglogf:
  case F_lorentz_gammaf:
    return NAN;
  case F_log2f:
  case F_logf:
  case F_log10f:
  case F_acoshf:
  case F_log1pf:
  case F_log2p1f:
  case F_log10p1f:
  case F_tgammaf:
  case F_digammaf:
  case F_lambert_w0f:
  case F_invsoftplusf:
  case F_sqrt1pm1f:
    return neg ? NAN : inf;
  case F_tanhf:
  case F_erff:
  case F_softsignf:
    return s;
  case F_sigmoidf:
  case F_normcdff:
  case F_invcloglogf:
  case F_cauchy_cdff:
  case F_laplace_cdff:
  case F_gumbel_cdff:
    return neg ? 0 : 1;
  case F_siluf:
  case F_geluf:
  case F_mishf:
  case F_gelu_tanhf:
    return neg ? -0.f : inf;
  case F_atanf:
    return s * 0x1.921fb6p0f;
  case F_atanpif:
    return s * 0.5f;
  case F_sinhf:
  case F_asinhf:
  case F_cbrtf:
  case F_i1f:
    return s * inf;
  case F_coshf:
  case F_lgammaf:
  case F_i0f:
  case F_logcoshf:
  case F_hypot1f:
  case F_sinh_over_xf:
  case F_coshm1f:
    return inf;
  case F_expm1f:
  case F_exp2m1f:
  case F_exp10m1f:
  case F_eluf:
    return neg ? -1 : inf;
  case F_erfcf:
    return neg ? 2 : 0;
  case F_rsqrtf:
  case F_y0f:
  case F_y1f:
  case F_k0f:
  case F_k1f:
  case F_k0ef:
  case F_k1ef:
  case F_trigammaf:
  case F_e1f:
  case F_e1ef:
  case F_rsqrt1pf:
  case F_log1p_div_xf:
    return neg ? NAN : 0;
  case F_logsigmoidf:
  case F_logndtrf:
    return neg ? -inf : -0.f;
  case F_erfcxf:
    return neg ? inf : 0;
  case F_rcbrtf:
  case F_j1f:
  case F_i1ef:
  case F_dawsnf:
    return s * 0.f;
  case F_j0f:
  case F_i0ef:
  case F_sincf:
  case F_exp_neg_sqf:
  case F_tanh_over_xf:
  case F_atan_over_xf:
  case F_sigmoid_derivf:
  case F_tanh_derivf:
  case F_norm_pdf_f:
  case F_cauchy_pdff:
  case F_sechf:
    return 0;
  case F_log1mexpf:
    return neg ? NAN : -0.f;
  case F_logerfcf:
    return neg ? 0x1.62e43p-1f : -inf;
  case F_seluf:
    return neg ? -0x1.c212ccp0f : inf;
  case F_log_norm_pdf_f:
  case F_log_cauchy_pdff:
    return -inf;
  case Count:
    std::abort();
  }
  std::abort();
}

inline std::optional<float> special(Function f, double x) {
  if (std::isnan(x))
    return NAN;
  if (std::isinf(x))
    return infinity(f, x < 0);
  const double a = std::abs(x);
  const float signedInf = std::signbit(x) ? -INFINITY : INFINITY;
  if (x == 0) {
    switch (f) {
    case F_sinf:
    case F_tanhf:
    case F_erff:
    case F_siluf:
    case F_geluf:
    case F_atanf:
    case F_asinf:
    case F_sinhf:
    case F_asinhf:
    case F_atanhf:
    case F_expm1f:
    case F_log1pf:
    case F_tanf:
    case F_sinpif:
    case F_tanpif:
    case F_cbrtf:
    case F_exp2m1f:
    case F_log2p1f:
    case F_exp10m1f:
    case F_log10p1f:
    case F_asinpif:
    case F_atanpif:
    case F_mishf:
    case F_erfinvf:
    case F_j1f:
    case F_i1f:
    case F_i1ef:
    case F_lambert_w0f:
    case F_softsignf:
    case F_eluf:
    case F_seluf:
    case F_gelu_tanhf:
    case F_dawsnf:
    case F_sqrt1pm1f:
      return float(x);
    case F_rsqrtf:
    case F_rcbrtf:
    case F_tgammaf:
      return signedInf;
    case F_digammaf:
      return -signedInf;
    case F_sincf:
    case F_exprelf:
    case F_log1p_div_xf:
    case F_tanh_over_xf:
    case F_atan_over_xf:
    case F_sinh_over_xf:
      return 1;
    case F_logerfcf:
    case F_logcoshf:
    case F_coshm1f:
      return 0;
    default:
      break;
    }
  }
  switch (f) {
  case F_log2f:
  case F_logf:
  case F_log10f:
  case F_y0f:
  case F_y1f:
  case F_log1mexpf:
  case F_invsoftplusf:
    if (x < 0)
      return NAN;
    if (x == 0)
      return -INFINITY;
    break;
  case F_rsqrtf:
  case F_k0f:
  case F_k1f:
  case F_k0ef:
  case F_k1ef:
  case F_e1f:
  case F_e1ef:
    if (x < 0)
      return NAN;
    if (x == 0)
      return INFINITY;
    break;
  case F_asinf:
  case F_acosf:
  case F_asinpif:
  case F_acospif:
    if (a > 1)
      return NAN;
    break;
  case F_atanhf:
  case F_erfinvf:
  case F_lorentz_gammaf:
    if (a > 1)
      return NAN;
    if (a == 1)
      return f == F_lorentz_gammaf ? INFINITY : signedInf;
    break;
  case F_log1pf:
  case F_log2p1f:
  case F_log10p1f:
  case F_sqrt1pm1f:
  case F_rsqrt1pf:
  case F_log1p_div_xf:
    if (x < -1)
      return NAN;
    if (x == -1 && f != F_sqrt1pm1f)
      return f == F_rsqrt1pf || f == F_log1p_div_xf ? INFINITY : -INFINITY;
    break;
  case F_acoshf:
    if (x < 1)
      return NAN;
    break;
  case F_sinpif:
  case F_sincf:
    if (std::trunc(x) == x)
      return f == F_sincf ? 0.f : std::copysign(0.f, float(x));
    break;
  case F_tanpif:
    if (std::trunc(2 * a) == 2 * a) {
      bool odd = std::fmod(a, 2) >= 1;
      float v = std::trunc(a) == a ? 0.f : INFINITY;
      return (x < 0) != odd ? -v : v;
    }
    break;
  case F_normcdfinvf:
  case F_cloglogf:
  case F_logitf:
    if (x < 0 || x > 1)
      return NAN;
    if (x == 0)
      return -INFINITY;
    if (x == 1)
      return INFINITY;
    if (x == 0.5 && f != F_cloglogf)
      return 0;
    break;
  case F_erfcinvf:
    if (x < 0 || x > 2)
      return NAN;
    if (x == 0)
      return INFINITY;
    if (x == 1)
      return 0;
    if (x == 2)
      return -INFINITY;
    break;
  case F_tgammaf:
  case F_digammaf:
  case F_lgammaf:
  case F_trigammaf:
    if (x <= 0 && std::trunc(x) == x)
      return f == F_lgammaf || f == F_trigammaf ? INFINITY : NAN;
    if (f == F_lgammaf && (x == 1 || x == 2))
      return 0;
    break;
  case F_lambert_w0f:
    // -1/e is strictly between the adjacent binary32 values bracketing this
    // double.
    if (x < -0.36787944117144233)
      return NAN;
    break;
  case F_exp2f:
    if (x == -150)
      return 0; // exact half of the smallest subnormal
    break;
  case F_normcdff:
  case F_geluf:
  case F_logndtrf:
    // a Phi(-a) < phi(a) for a > 0. For a >= 32 even 2 phi(a)
    // is smaller than 2^-150. Also -log(1-t) <= 2t for 0 <= t <= 1/2.
    if (a >= 32) {
      if (f == F_normcdff)
        return x < 0 ? 0 : 1;
      if (f == F_geluf)
        return x < 0 ? -0.f : float(x);
      if (x > 0)
        return -0.f;
    }
    break;
  case F_invcloglogf:
  case F_gumbel_cdff:
    // Avoid a doubly exponential exponent. exp(-256) < 2^-150,
    // 1-exp(-t) <= t for t >= 0, exp(256) > 256.
    if (a >= 256)
      return x < 0 ? 0 : 1;
    break;
  default:
    break;
  }
  return std::nullopt;
}
} // namespace reference
