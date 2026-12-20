// Exact elimination of expf/exp, exp2f/exp2, logf/log, log2f/log2 in IEEE-754
// comparisons against constant thresholds (AsIf/Optimizations/MonotoneCompare.lean).
//
// By MonotoneCompare.{mono_ordLt_iff, mono_ordLe_iff, mono_ordGt_iff,
// mono_ordGe_iff}, any monotone IEEE-754 function on domain [dMin, +Inf]
// collapses every ordered/unordered comparison `F(x) <cmp> C` to exact
// preimage rank cuts on `x` (1 fcmp for exp/exp2 and for log/log2 `>`/`>=`;
// 2 fcmps for log/log2 `<`/`<=` to preserve NaN on negative inputs).
//
// Cuts are found by exact binary search over the IEEE-754 ordered rank using
// self-contained 106-bit double-double range-reduced exp/log with a strict
// certified separation check (|F_dd(x) - midpoint| > 2^-75 * |midpoint|).
// Any threshold whose boundary falls within the uncertainty band is refused.
#ifndef AS_IF_LLVM_EXPLOG_H
#define AS_IF_LLVM_EXPLOG_H

#include "MathContract.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include <cassert>
#include <cmath>
#include <cstdint>
#include <optional>
#include <utility>

namespace asif {
using namespace llvm;

enum class ExpLogKind { Exp, Exp2, Log, Log2 };

namespace explog_detail {

// Double-double (106-bit significand) using hardware FMA for exact TwoProd.
struct DD {
  double hi, lo;
};

static inline DD quickTwoSum(double a, double b) {
  double s = a + b;
  double e = b - (s - a);
  return {s, e};
}

static inline DD twoSum(double a, double b) {
  double s = a + b;
  double bb = s - a;
  double e = (a - (s - bb)) + (b - bb);
  return {s, e};
}

static inline DD twoProd(double a, double b) {
  double p = a * b;
  double e = std::fma(a, b, -p);
  return {p, e};
}

static inline DD ddAdd(DD a, DD b) {
  DD s = twoSum(a.hi, b.hi);
  DD t = twoSum(a.lo, b.lo);
  s.lo += t.hi;
  s = quickTwoSum(s.hi, s.lo);
  s.lo += t.lo;
  return quickTwoSum(s.hi, s.lo);
}

static inline DD ddSub(DD a, DD b) { return ddAdd(a, {-b.hi, -b.lo}); }

static inline DD ddMul(DD a, DD b) {
  DD p = twoProd(a.hi, b.hi);
  p.lo = std::fma(a.hi, b.lo, std::fma(a.lo, b.hi, p.lo));
  return quickTwoSum(p.hi, p.lo);
}

static inline DD ddDiv(DD a, DD b) {
  double q1 = a.hi / b.hi;
  DD r = ddSub(a, ddMul(b, {q1, 0.0}));
  double q2 = r.hi / b.hi;
  r = ddSub(r, ddMul(b, {q2, 0.0}));
  double q3 = r.hi / b.hi;
  DD s = quickTwoSum(q1, q2);
  return ddAdd(s, {q3, 0.0});
}

// Certified 106-bit constants (error < 2^-109).
static constexpr DD LN2_DD = {0x1.62e42fefa39efp-1, 0x1.abc9e3b39803fp-56};
static constexpr DD INV_LN2_DD = {0x1.71547652b82fep+0, 0x1.777d0ffda0d24p-56};

// Scaled double-double representing mant * 2^exp2, with |mant.hi| in [1, 2)
// unless zero (isZero = true).
struct ScaledDD {
  DD mant;
  int64_t exp2;
  bool isZero;
};

static inline ScaledDD normalizeDD(DD v, int64_t extraExp = 0) {
  if (v.hi == 0.0 && v.lo == 0.0)
    return {{0.0, 0.0}, 0, true};
  int e = 0;
  double mhi = std::frexp(v.hi, &e); // |mhi| in [0.5, 1)
  // Scale by 2^(1 - e) so |mant.hi| in [1.0, 2.0).
  int shift = 1 - e;
  double hi = std::ldexp(v.hi, shift);
  double lo = std::ldexp(v.lo, shift);
  (void)mhi;
  DD n = quickTwoSum(hi, lo);
  // Handle rare carry to +-2.0 after rounding normalization.
  if (std::fabs(n.hi) >= 2.0) {
    n.hi *= 0.5;
    n.lo *= 0.5;
    return {n, extraExp + static_cast<int64_t>(e), false};
  }
  return {n, extraExp + static_cast<int64_t>(e - 1), false};
}

// Evaluate exp(x) as ScaledDD = mant * 2^exp2 with relative error < 2^-98.
// Caller handles extreme |x| >= 2000 directly via overflow/underflow bounds.
static inline ScaledDD ddExp(double x) {
  if (x == 0.0)
    return {{1.0, 0.0}, 0, false};
  double kf = std::rint(x * INV_LN2_DD.hi);
  int64_t k = static_cast<int64_t>(kf);
  // r = x - k * LN2_DD, |r| <= ln(2)/2 < 0.35
  DD r = ddSub({x, 0.0}, ddMul({kf, 0.0}, LN2_DD));
  // 22-term Taylor series: (0.35)^23 / 23! < 2^-109
  DD sum = {1.0, 0.0};
  DD term = {1.0, 0.0};
  for (int n = 1; n <= 22; ++n) {
    term = ddDiv(ddMul(term, r), {static_cast<double>(n), 0.0});
    sum = ddAdd(sum, term);
  }
  return normalizeDD(sum, k);
}

// Evaluate exp2(x) as ScaledDD with relative error < 2^-98 (exact on integers).
static inline ScaledDD ddExp2(double x) {
  double kf = std::rint(x);
  int64_t k = static_cast<int64_t>(kf);
  double f = x - kf; // exact by Sterbenz / integer subtraction, |f| <= 0.5
  if (f == 0.0)
    return {{1.0, 0.0}, k, false};
  // r = f * ln(2), |r| <= ln(2)/2 < 0.35
  DD r = ddMul({f, 0.0}, LN2_DD);
  DD sum = {1.0, 0.0};
  DD term = {1.0, 0.0};
  for (int n = 1; n <= 22; ++n) {
    term = ddDiv(ddMul(term, r), {static_cast<double>(n), 0.0});
    sum = ddAdd(sum, term);
  }
  return normalizeDD(sum, k);
}

// Evaluate ln(x) for finite x > 0 as ScaledDD with relative error < 2^-96.
static inline ScaledDD ddLog(double x) {
  assert(x > 0.0 && std::isfinite(x));
  if (x == 1.0)
    return {{0.0, 0.0}, 0, true};
  int e = 0;
  double m = std::frexp(x, &e); // m in [0.5, 1)
  if (m < 0.7071067811865475244) {
    m *= 2.0;
    e -= 1;
  }
  // m in [sqrt(0.5), sqrt(2)], so |t| = |(m-1)/(m+1)| <= 0.1716
  // Both m - 1 and m + 1 are exact in DD.
  DD num = twoSum(m, -1.0);
  DD den = twoSum(m, 1.0);
  DD t = ddDiv(num, den);
  DD t2 = ddMul(t, t);
  // ln(m) = 2 * t * sum_{k=0}^{18} t^(2k) / (2k+1); error < 2^-105
  DD pow = t;
  DD acc = t;
  for (int k = 1; k <= 18; ++k) {
    pow = ddMul(pow, t2);
    acc = ddAdd(acc, ddDiv(pow, {static_cast<double>(2 * k + 1), 0.0}));
  }
  DD lnm = {2.0 * acc.hi, 2.0 * acc.lo};
  DD res = ddAdd(ddMul({static_cast<double>(e), 0.0}, LN2_DD), lnm);
  return normalizeDD(res, 0);
}

// Evaluate log2(x) for finite x > 0 as ScaledDD (exact on powers of 2).
static inline ScaledDD ddLog2(double x) {
  assert(x > 0.0 && std::isfinite(x));
  int e = 0;
  double m = std::frexp(x, &e);
  if (m == 0.5)
    return normalizeDD({static_cast<double>(e - 1), 0.0}, 0);
  ScaledDD lnx = ddLog(x);
  if (lnx.isZero)
    return lnx;
  return normalizeDD(ddMul(lnx.mant, INV_LN2_DD), lnx.exp2);
}

// Compare two ScaledDD values:
//   -1 if a < b (certified), +1 if a > b (certified), 0 if within safety margin.
static inline int compareScaledCertified(ScaledDD a, ScaledDD b) {
  if (a.isZero && b.isZero)
    return 0;
  if (a.isZero)
    return b.mant.hi > 0.0 ? -1 : 1;
  if (b.isZero)
    return a.mant.hi > 0.0 ? 1 : -1;
  bool aNeg = a.mant.hi < 0.0;
  bool bNeg = b.mant.hi < 0.0;
  if (aNeg != bNeg)
    return aNeg ? -1 : 1;
  // Same sign: compare magnitudes
  int sign = aNeg ? -1 : 1;
  if (a.exp2 != b.exp2) {
    if (a.exp2 > b.exp2 + 1)
      return sign;
    if (b.exp2 > a.exp2 + 1)
      return -sign;
    // Adjacent exponents (e.g. 1.999... * 2^e vs 1.000... * 2^(e+1))
    DD am = a.mant, bm = b.mant;
    if (a.exp2 > b.exp2) {
      am = {am.hi * 2.0, am.lo * 2.0};
    } else {
      bm = {bm.hi * 2.0, bm.lo * 2.0};
    }
    DD diff = ddSub(am, bm);
    double ad = std::fabs(diff.hi);
    if (ad <= 0x1.0p-75)
      return 0;
    return diff.hi > 0.0 ? 1 : -1;
  }
  DD diff = ddSub(a.mant, b.mant);
  double ad = std::fabs(diff.hi);
  if (ad <= 0x1.0p-75)
    return 0;
  return diff.hi > 0.0 ? 1 : -1;
}

// Exact midpoint between two adjacent nonnegative finite values of format Sem,
// or overflow/underflow boundary, represented as ScaledDD.
struct MidpointSpec {
  ScaledDD mid;
  bool wantBelowOrEq; // true if <= mid counts as satisfying predicate
  bool alwaysTrue = false;
  bool alwaysFalse = false;
  bool onlyNegInf = false; // true iff only F(x) == -Inf satisfies
};

static inline ScaledDD exactGridPoint(const fltSemantics &Sem, bool Neg,
                                      uint64_t Mag) {
  if (Mag == 0)
    return {{0.0, 0.0}, 0, true};
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t ExpField = Mag >> P;
  uint64_t Frac = Mag & ((1ULL << P) - 1ULL);
  if (ExpField == 0) {
    // Subnormal: Frac * 2^(1 - Bias - P)
    int64_t e = 1 - Bias - static_cast<int64_t>(P);
    double val = static_cast<double>(Frac);
    if (Neg)
      val = -val;
    return normalizeDD({val, 0.0}, e);
  }
  int64_t e = static_cast<int64_t>(ExpField) - Bias;
  // (1 + Frac * 2^-P) * 2^e
  double mant = 1.0 + std::ldexp(static_cast<double>(Frac), -static_cast<int>(P));
  if (Neg)
    mant = -mant;
  return normalizeDD({mant, 0.0}, e);
}

// Exact midpoint (g(Neg, Mag) + g(Neg, Mag+1)) / 2 for finite Mag < InfBits.
// When Mag == InfBits - 1, this is the exact IEEE-754 overflow threshold
// (2 - 2^-(P+1)) * 2^Bias.
static inline ScaledDD exactMidAbove(const fltSemantics &Sem, bool Neg,
                                     uint64_t Mag) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t ExpField = Mag >> P;
  uint64_t Frac = Mag & ((1ULL << P) - 1ULL);
  if (ExpField == 0) {
    // Value is (Frac + 0.5) * 2^(1 - Bias - P) = (2*Frac + 1) * 2^(-Bias - P).
    // 2*Frac + 1 has at most 53 bits (exact in double!).
    int64_t e = -Bias - static_cast<int64_t>(P);
    double val = static_cast<double>(2ULL * Frac + 1ULL);
    if (Neg)
      val = -val;
    return normalizeDD({val, 0.0}, e);
  }
  int64_t e = static_cast<int64_t>(ExpField) - Bias;
  // Value is (1 + (Frac + 0.5) * 2^-P) * 2^e = (1 + Frac*2^-P + 2^-(P+1)) * 2^e.
  // Exact in DD (54 bits <= 106 bits)!
  double hi = 1.0 + std::ldexp(static_cast<double>(Frac), -static_cast<int>(P));
  double lo = std::ldexp(1.0, -static_cast<int>(P + 1));
  DD m = quickTwoSum(hi, lo);
  if (Neg) {
    m.hi = -m.hi;
    m.lo = -m.lo;
  }
  return normalizeDD(m, e);
}

// Build MidpointSpec for `RN(F(x)) < C` (wantLe=false) or `RN(F(x)) <= C` (wantLe=true).
static inline MidpointSpec buildMidpoint(const APFloat &C, bool wantLe) {
  assert(!C.isNaN());
  const fltSemantics &Sem = C.getSemantics();
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t SignMask = IsF32 ? 0x80000000ULL : 0x8000000000000000ULL;
  uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;

  if (C.isInfinity()) {
    if (C.isNegative()) {
      // < -Inf is impossible; <= -Inf holds iff F(x) == -Inf (or underflows to -Inf).
      if (!wantLe)
        return {{{0, 0}, 0, true}, false, false, true, false};
      return {exactMidAbove(Sem, true, InfBits - 1), /*wantBelowOrEq=*/true,
              false, false, false};
    }
    // +Inf: <= +Inf is always true (for in-domain x); < +Inf iff not overflowing to +Inf.
    if (wantLe)
      return {{{0, 0}, 0, true}, false, true, false, false};
    // Largest finite has odd significand -> >= OVF rounds to +Inf, < OVF stays finite.
    return {exactMidAbove(Sem, false, InfBits - 1), /*wantBelowOrEq=*/false,
            false, false, false};
  }

  uint64_t Raw = C.bitcastToAPInt().getZExtValue();
  uint64_t Mag = Raw & ~SignMask;
  bool Neg = C.isNegative();

  if (Mag == 0) {
    // C is +-0.0 (even significand 0):
    // < 0  <=> F(x) < -2^-(Q+1) (strict, because -2^-(Q+1) ties to even 0)
    // <= 0 <=> F(x) <= +2^-(Q+1) (inclusive, because +2^-(Q+1) ties to even 0)
    if (!wantLe)
      return {exactMidAbove(Sem, true, 0), /*wantBelowOrEq=*/false, false, false, false};
    return {exactMidAbove(Sem, false, 0), /*wantBelowOrEq=*/true, false, false, false};
  }

  bool Even = (Mag & 1ULL) == 0;
  if (!Neg) {
    if (!wantLe) {
      // RN(v) < +Mag  <=>  v < mid(Mag-1, Mag) if Even else v <= mid(Mag-1, Mag)
      return {exactMidAbove(Sem, false, Mag - 1), !Even, false, false, false};
    }
    // RN(v) <= +Mag <=> v <= mid(Mag, Mag+1) if Even else v < mid(Mag, Mag+1)
    return {exactMidAbove(Sem, false, Mag), Even, false, false, false};
  }
  // Negative finite C = -Mag (Mag >= 1):
  if (!wantLe) {
    // RN(v) < -Mag  <=>  v < -mid(Mag, Mag+1) if Even else v <= -mid(Mag, Mag+1)
    return {exactMidAbove(Sem, true, Mag), !Even, false, false, false};
  }
  // RN(v) <= -Mag <=> v <= -mid(Mag-1, Mag) if Even else v < -mid(Mag-1, Mag)
  return {exactMidAbove(Sem, true, Mag - 1), Even, false, false, false};
}

// Convert ordered rank r in [1, 2*InfBits + 1] to (Neg, Mag) and double value.
static inline double rankToDouble(const fltSemantics &Sem, uint64_t R,
                                  bool &NegOut, uint64_t &MagOut) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;
  uint64_t ZeroRank = InfBits + 1;
  if (R < ZeroRank) {
    NegOut = true;
    MagOut = ZeroRank - R;
  } else {
    NegOut = false;
    MagOut = R - ZeroRank;
  }
  if (MagOut == InfBits)
    return NegOut ? -INFINITY : INFINITY;
  if (IsF32) {
    uint32_t bits = static_cast<uint32_t>((NegOut ? 0x80000000U : 0U) | MagOut);
    float f;
    std::memcpy(&f, &bits, 4);
    return static_cast<double>(f);
  }
  uint64_t bits = (NegOut ? 0x8000000000000000ULL : 0ULL) | MagOut;
  double d;
  std::memcpy(&d, &bits, 8);
  return d;
}

static inline APFloat rankToAPFloat(const fltSemantics &Sem, uint64_t R) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned W = IsF32 ? 32u : 64u;
  bool Neg = false;
  uint64_t Mag = 0;
  (void)rankToDouble(Sem, R, Neg, Mag);
  uint64_t SignBit = Neg ? (1ULL << (W - 1)) : 0ULL;
  return APFloat(Sem, APInt(W, SignBit | Mag));
}

// Certified evaluation of whether rank R satisfies MidpointSpec M for Kind.
// Returns std::nullopt if the boundary falls inside the uncertainty margin.
static inline std::optional<bool> evalAtRank(const fltSemantics &Sem,
                                             ExpLogKind Kind, uint64_t R,
                                             const MidpointSpec &M) {
  if (M.alwaysTrue)
    return true;
  if (M.alwaysFalse)
    return false;
  bool Neg = false;
  uint64_t Mag = 0;
  double x = rankToDouble(Sem, R, Neg, Mag);

  if (Kind == ExpLogKind::Exp || Kind == ExpLogKind::Exp2) {
    // Handle +-Inf and extreme finite exponents directly.
    if (std::isinf(x)) {
      if (x < 0.0) {
        // exp(-Inf) = +0.0
        int cmp = compareScaledCertified({{0.0, 0.0}, 0, true}, M.mid);
        if (cmp == 0)
          return M.wantBelowOrEq;
        return cmp < 0;
      }
      // exp(+Inf) = +Inf > any finite midpoint
      return false;
    }
    if (x > 2000.0)
      return false; // exp(x) > 2^2000 >> any finite midpoint
    if (x < -2000.0) {
      // 0 < exp(x) < 2^-2000: positive, below every positive midpoint >= 2^-1075
      if (M.mid.isZero || M.mid.mant.hi < 0.0)
        return false;
      return true;
    }
    if (Kind == ExpLogKind::Exp && std::fabs(x) < 0x1.0p-40 &&
        !M.mid.isZero && M.mid.mant.hi > 0.0 &&
        (M.mid.exp2 == 0 || M.mid.exp2 == -1)) {
      // Near x = 0, compare expm1(x) = x + x^2/2 + x^3/6 against (M - 1)
      // directly so cancellation around 1.0 never loses precision (resolves
      // e.g. exp(-2^-54) = 1 - 2^-54 + 2^-109 > 1 - 2^-54 cleanly).
      DD mScaled = (M.mid.exp2 == 0)
                       ? M.mid.mant
                       : DD{M.mid.mant.hi * 0.5, M.mid.mant.lo * 0.5};
      DD dm = ddSub(mScaled, {1.0, 0.0});
      if (std::fabs(dm.hi) < 0x1.0p-35) {
        if (x == 0.0) {
          int cmp = compareScaledCertified({{0.0, 0.0}, 0, true}, normalizeDD(dm));
          if (cmp == 0)
            return M.wantBelowOrEq;
          return cmp < 0;
        }
        // expm1(x) = x * (1 + x/2 + x^2/6): compare (x - dm) + x^2/2 + x^3/6.
        DD dx = ddSub({x, 0.0}, dm);
        DD x2 = twoProd(x, x);
        DD halfX2 = {x2.hi * 0.5, x2.lo * 0.5};
        DD tot = ddAdd(dx, halfX2);
        // For |x| < 2^-40, |x^3/6| < 2^-122; if |tot.hi| > 2^-115 * max(|x|, 2^-60)
        // the sign is certified.
        double scale = std::fmax(std::fabs(x), 0x1.0p-60);
        if (std::fabs(tot.hi) > scale * 0x1.0p-75 ||
            (dx.hi == 0.0 && dx.lo == 0.0 && x != 0.0)) {
          // When x == dm exactly and x != 0, exp(x) > 1 + x strictly by convexity.
          if (dx.hi == 0.0 && dx.lo == 0.0)
            return false;
          return tot.hi < 0.0;
        }
        return std::nullopt;
      }
    }
    ScaledDD fx = (Kind == ExpLogKind::Exp) ? ddExp(x) : ddExp2(x);
    int cmp = compareScaledCertified(fx, M.mid);
    if (cmp == 0)
      return std::nullopt; // too close to midpoint -> refuse cleanly
    return cmp < 0;
  }

  // Log / Log2 on domain x >= +0.0
  if (x == 0.0)
    return true; // log(+0) = -Inf < any finite midpoint
  if (std::isinf(x))
    return false; // log(+Inf) = +Inf > any finite midpoint
  ScaledDD fx = (Kind == ExpLogKind::Log) ? ddLog(x) : ddLog2(x);
  int cmp = compareScaledCertified(fx, M.mid);
  if (cmp == 0)
    return std::nullopt; // too close to midpoint -> refuse cleanly
  return cmp < 0;
}

// Compute inclusive upper-bound APFloat for `RN(F(x)) < C` (wantLe=false) or
// `<= C` (wantLe=true). Returns std::nullopt for "refuse transform", or
// std::optional<Edge> where inner nullopt means "empty (always false)".
static inline std::optional<std::optional<APFloat>>
searchCut(const fltSemantics &Sem, ExpLogKind Kind, const APFloat &C,
          bool wantLe) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;
  uint64_t ZeroRank = InfBits + 1;
  uint64_t TopRank = 2 * InfBits + 1;
  bool NonnegDom = (Kind == ExpLogKind::Log || Kind == ExpLogKind::Log2);
  uint64_t DMin = NonnegDom ? ZeroRank : 1ULL;

  MidpointSpec M = buildMidpoint(C, wantLe);
  if (M.alwaysFalse)
    return std::optional<APFloat>(std::nullopt);
  if (M.alwaysTrue)
    return std::optional<APFloat>(APFloat::getInf(Sem, /*Negative=*/false));

  // Binary search for first rank in [DMin, TopRank + 1] where predicate is false.
  uint64_t Lo = DMin;
  uint64_t Hi = TopRank + 1;
  while (Lo < Hi) {
    uint64_t Mid = Lo + (Hi - Lo) / 2;
    auto sat = evalAtRank(Sem, Kind, Mid, M);
    if (!sat)
      return std::nullopt; // uncertain boundary -> refuse transform
    if (*sat)
      Lo = Mid + 1;
    else
      Hi = Mid;
  }
  // All ranks in [DMin, Lo - 1] satisfy the predicate.
  if (Lo == DMin)
    return std::optional<APFloat>(std::nullopt); // empty set
  return std::optional<APFloat>(rankToAPFloat(Sem, Lo - 1));
}

} // namespace explog_detail

// Match a pure, single-use, non-StrictFP, default-FENV call to
// expf/exp, exp2f/exp2, logf/log, log2f/log2 (or matching LLVM intrinsic).
static inline std::pair<CallInst *, ExpLogKind> matchExpLogCall(Value *V) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!asif::mathFunction(CI) || !CI->hasOneUse() || CI->hasOperandBundles() ||
      CI->isMustTailCall() || CI->isNoBuiltin() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getFastMathFlags().any() ||
      CI->getMetadata(LLVMContext::MD_fpmath))
    return {nullptr, ExpLogKind::Exp};
  if (!CI->doesNotAccessMemory() || !CI->willReturn() || !CI->doesNotThrow())
    return {nullptr, ExpLogKind::Exp};
  if (CI->arg_size() != 1)
    return {nullptr, ExpLogKind::Exp};
  Type *Ty = CI->getType();
  if (!(Ty->isFloatTy() || Ty->isDoubleTy()) ||
      CI->getArgOperand(0)->getType() != Ty)
    return {nullptr, ExpLogKind::Exp};
  if (auto *II = dyn_cast<IntrinsicInst>(CI)) {
    switch (II->getIntrinsicID()) {
    case Intrinsic::exp:  return {CI, ExpLogKind::Exp};
    case Intrinsic::exp2: return {CI, ExpLogKind::Exp2};
    case Intrinsic::log:  return {CI, ExpLogKind::Log};
    case Intrinsic::log2: return {CI, ExpLogKind::Log2};
    default: return {nullptr, ExpLogKind::Exp};
    }
  }
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return {nullptr, ExpLogKind::Exp};
  StringRef Name = Callee->getName();
  if (Ty->isFloatTy()) {
    if (Name == "expf")  return {CI, ExpLogKind::Exp};
    if (Name == "exp2f") return {CI, ExpLogKind::Exp2};
    if (Name == "logf")  return {CI, ExpLogKind::Log};
    if (Name == "log2f") return {CI, ExpLogKind::Log2};
  } else {
    if (Name == "exp")   return {CI, ExpLogKind::Exp};
    if (Name == "exp2")  return {CI, ExpLogKind::Exp2};
    if (Name == "log")   return {CI, ExpLogKind::Log};
    if (Name == "log2")  return {CI, ExpLogKind::Log2};
  }
  return {nullptr, ExpLogKind::Exp};
}

// Compute certified inclusive upper bounds {Strict, Inclusive} on X for
// `F(X) < Y` and `F(X) <= Y`. Returns std::nullopt if refused.
static inline std::optional<
    std::pair<std::optional<APFloat>, std::optional<APFloat>>>
expLogCuts(ExpLogKind Kind, const APFloat &Y) {
  assert(!Y.isNaN());
  const fltSemantics &Sem = Y.getSemantics();
  auto Strict = explog_detail::searchCut(Sem, Kind, Y, /*wantLe=*/false);
  if (!Strict)
    return std::nullopt;
  auto Incl = explog_detail::searchCut(Sem, Kind, Y, /*wantLe=*/true);
  if (!Incl)
    return std::nullopt;
  return std::make_pair(*Strict, *Incl);
}

} // namespace asif

#endif
