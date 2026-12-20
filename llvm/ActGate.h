// Exact elimination of LLM/ML activation gates in IEEE-754 comparisons against
// constant thresholds (AsIf/Optimizations/ActivationGate.lean, MonotoneCompare.lean):
//   - sigmoid(x) = 1 / (1 + exp(-x))  (exact 3-rounding IEEE-754 composition!)
//   - tanh(x)
//   - erf(x)
//
// By ActivationGate.sigmoid_monoSpec and MonotoneCompare, all three activations
// are total monotone non-decreasing on [-Inf, +Inf] and map NaN -> NaN across
// binary32 and binary64. Every ordered/unordered comparison against a constant
// threshold collapses to ONE SINGLE fcmp (or constant boolean when outside range).
//
// Note: 1.0f / (1.0f + expf(-x)) differs from RN(1 / (1 + exp(-x))) on
// 170,681,862 binary32 inputs due to the 3 sequential IEEE-754 roundings.
// Therefore sigmoid cuts are computed by simulating the exact 3-rounding chain
// (certified 106-bit RN(exp(-x)) -> APFloat fadd(1, e) -> APFloat fdiv(1, d)).
#ifndef AS_IF_LLVM_ACTGATE_H
#define AS_IF_LLVM_ACTGATE_H

#include "MathContract.h"
#include "ExpLog.h"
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

enum class ActGateKind { Sigmoid, Tanh, Erf, SiLU };

namespace actgate_detail {
using namespace explog_detail;

// Certified 106-bit constants (error < 5e-34 < 2^-110).
static constexpr DD INV_SQRT_PI_DD = {0x1.20dd750429b6dp-1,
                                      0x1.1ae3a914fed80p-57};
static constexpr DD TWO_OVER_SQRT_PI_DD = {0x1.20dd750429b6dp+0,
                                           0x1.1ae3a914fed80p-56};

// Convert ScaledDD = mant * 2^exp2 (with |exp2| <= 900) to plain DD.
static inline DD scaledToDD(ScaledDD v) {
  if (v.isZero)
    return {0.0, 0.0};
  int e = static_cast<int>(v.exp2);
  return {std::ldexp(v.mant.hi, e), std::ldexp(v.mant.lo, e)};
}

// Certified IEEE-754 round-to-nearest-even of a strictly positive ScaledDD
// into APFloat of format Sem. Returns std::nullopt if v lies within the
// certification margin (2^-75) of any rounding midpoint or overflow/underflow tie.
static inline std::optional<APFloat>
roundPosScaledCertified(const fltSemantics &Sem, ScaledDD v) {
  assert(!v.isZero && v.mant.hi > 0.0);
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned W = IsF32 ? 32u : 64u;
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;

  if (v.exp2 > Bias)
    return APFloat::getInf(Sem, /*Negative=*/false);
  if (v.exp2 < -Bias - static_cast<int64_t>(P) - 2)
    return APFloat::getZero(Sem, /*Negative=*/false);

  // Compute initial candidate magnitude from IEEE-754 conversion of ldexp(hi).
  double approx = std::ldexp(v.mant.hi, static_cast<int>(v.exp2));
  uint64_t candMag = 0;
  if (IsF32) {
    float f = static_cast<float>(approx);
    uint32_t bits = 0;
    std::memcpy(&bits, &f, 4);
    candMag = bits & 0x7fffffffU;
  } else {
    uint64_t bits = 0;
    std::memcpy(&bits, &approx, 8);
    candMag = bits & 0x7fffffffffffffffULL;
  }

  // Verify candMag (or adjust by +-1 ULP if double-rounding shifted a subnormal)
  // against the exact adjacent midpoints with the certified 2^-75 margin.
  for (int attempt = 0; attempt < 3; ++attempt) {
    int cmpLo = 1; // strictly above lower midpoint?
    if (candMag > 0) {
      ScaledDD midLo = exactMidAbove(Sem, /*Neg=*/false, candMag - 1);
      cmpLo = compareScaledCertified(v, midLo);
      if (cmpLo == 0)
        return std::nullopt; // too close to lower midpoint
      if (cmpLo < 0) {
        --candMag;
        continue;
      }
    }
    int cmpHi = -1; // strictly below upper midpoint?
    if (candMag < InfBits) {
      ScaledDD midHi = exactMidAbove(Sem, /*Neg=*/false, candMag);
      cmpHi = compareScaledCertified(v, midHi);
      if (cmpHi == 0)
        return std::nullopt; // too close to upper midpoint
      if (cmpHi > 0) {
        ++candMag;
        continue;
      }
    }
    if (cmpLo > 0 && cmpHi < 0)
      return APFloat(Sem, APInt(W, candMag));
  }
  return std::nullopt;
}

// Certified exact 3-rounding IEEE-754 evaluation of sigmoid(x) = 1/(1+exp(-x))
// at ordered rank R. Returns std::nullopt if exp(-x) lies within 2^-75 of a tie.
static inline std::optional<APFloat>
evalSigmoidExact(const fltSemantics &Sem, uint64_t R) {
  bool Neg = false;
  uint64_t Mag = 0;
  double x = rankToDouble(Sem, R, Neg, Mag);
  double nx = -x;
  if (std::isinf(nx)) {
    return (nx > 0.0) ? APFloat::getZero(Sem, /*Negative=*/false)
                      : APFloat(Sem, 1);
  }
  if (nx > 1000.0)
    return APFloat::getZero(Sem, /*Negative=*/false);
  if (nx < -100.0)
    return APFloat(Sem, 1);

  ScaledDD ex = ddExp(nx);
  auto exF = roundPosScaledCertified(Sem, ex);
  if (!exF)
    return std::nullopt;
  APFloat one(Sem, 1);
  APFloat denom = one;
  denom.add(*exF, APFloat::rmNearestTiesToEven);
  APFloat sig = one;
  sig.divide(denom, APFloat::rmNearestTiesToEven);
  return sig;
}

// Certified exact 3-rounding IEEE-754 evaluation of SiLU(x) = x/(1+exp(-x))
// at ordered rank R for positive thresholds c > 0 (clamps x <= 0 to 0.0 since
// SiLU(x) <= 0 < c for all finite x <= 0 and SiLU(-Inf) = NaN is handled by
// restricting predicates to upper-tail OGT/OGE/ULE/ULT!).
static inline std::optional<APFloat>
evalSiLUExact(const fltSemantics &Sem, uint64_t R) {
  bool Neg = false;
  uint64_t Mag = 0;
  double x = rankToDouble(Sem, R, Neg, Mag);
  if (Neg || x <= 0.0)
    return APFloat::getZero(Sem, /*Negative=*/false);
  if (std::isinf(x))
    return APFloat::getInf(Sem, /*Negative=*/false);
  APFloat xF = rankToAPFloat(Sem, R);
  double nx = -x;
  if (nx < -100.0)
    return xF;
  ScaledDD ex = ddExp(nx);
  auto exF = roundPosScaledCertified(Sem, ex);
  if (!exF)
    return std::nullopt;
  APFloat denom(Sem, 1);
  denom.add(*exF, APFloat::rmNearestTiesToEven);
  APFloat out = xF;
  out.divide(denom, APFloat::rmNearestTiesToEven);
  return out;
}

// Evaluate tanh(x) for finite x as ScaledDD with relative error < 2^-100 across
// the entire binary64 range (including subnormals down to 2^-1074).
static inline ScaledDD ddTanh(double x) {
  if (x == 0.0)
    return {{0.0, 0.0}, 0, true};
  bool neg = x < 0.0;
  double ax = std::fabs(x);
  ScaledDD res;
  if (ax > 40.0) {
    // 1 - tanh(40) = 2/(e^80 + 1) < 2^-114 < 2^-54: strictly below 1, above
    // every binary32/binary64 midpoint < 1.0.
    res = normalizeDD({1.0, -0x1.0p-110}, 0);
  } else if (ax >= 0.25) {
    // tanh(ax) = 1 - 2 / (exp(2*ax) + 1); 2*ax is exact in IEEE-754.
    ScaledDD e2xS = ddExp(2.0 * ax);
    DD e2x = scaledToDD(e2xS);
    DD denom = ddAdd(e2x, {1.0, 0.0});
    DD corr = ddDiv({2.0, 0.0}, denom);
    DD val = ddSub({1.0, 0.0}, corr);
    res = normalizeDD(val, 0);
  } else {
    // 0 < ax < 0.25: factor out ax so subnormals never underflow.
    // expm1(2*ax) = 2*ax * g(2*ax), g(t) = sum_{n=0}^{23} t^n / (n+1)!
    // tanh(ax) = ax * g(2*ax) / (1 + ax * g(2*ax)).
    ScaledDD axS = normalizeDD({ax, 0.0}, 0);
    DD t = {2.0 * ax, 0.0};
    DD g = {1.0, 0.0};
    DD term = {1.0, 0.0};
    for (int n = 1; n <= 23; ++n) {
      term = ddDiv(ddMul(term, t), {static_cast<double>(n + 1), 0.0});
      g = ddAdd(g, term);
    }
    DD axG = ddMul({ax, 0.0}, g);
    DD ratio = ddDiv(g, ddAdd({1.0, 0.0}, axG));
    res = normalizeDD(ddMul(axS.mant, ratio), axS.exp2);
  }
  if (neg && !res.isZero) {
    res.mant.hi = -res.mant.hi;
    res.mant.lo = -res.mant.lo;
  }
  return res;
}

// Evaluate erf(x) for finite x as ScaledDD with relative error < 2^-100 across
// the entire binary64 range (including subnormals down to 2^-1074).
static inline ScaledDD ddErf(double x) {
  if (x == 0.0)
    return {{0.0, 0.0}, 0, true};
  bool neg = x < 0.0;
  double ax = std::fabs(x);
  ScaledDD res;
  if (ax > 9.0) {
    // erfc(9) < e^-81 / (9*sqrt(pi)) < 2^-120 < 2^-54.
    res = normalizeDD({1.0, -0x1.0p-115}, 0);
  } else if (ax <= 3.5) {
    // Non-alternating Kummer series (all positive terms, zero cancellation):
    //   erf(ax) = (2/sqrt(pi)) * ax * exp(-ax^2) * sum_{k=0}^{85} (2*ax^2)^k / (2k+1)!!
    ScaledDD axS = normalizeDD({ax, 0.0}, 0);
    DD x2 = twoProd(ax, ax);
    DD twoX2 = {2.0 * x2.hi, 2.0 * x2.lo};
    DD sum = {1.0, 0.0};
    DD term = {1.0, 0.0};
    for (int k = 1; k <= 85; ++k) {
      term = ddDiv(ddMul(term, twoX2), {static_cast<double>(2 * k + 1), 0.0});
      sum = ddAdd(sum, term);
    }
    // Evaluate exp(-x^2) in DD: exp(-x2.hi) * exp(-x2.lo)
    ScaledDD emx2Hi = ddExp(-x2.hi);
    // |x2.lo| <= 0.5 ulp(12.25) < 2^-49: exp(-x2.lo) = 1 - x2.lo + x2.lo^2/2
    DD lo2 = twoProd(x2.lo, x2.lo);
    DD corrLo = ddAdd(ddSub({1.0, 0.0}, {x2.lo, 0.0}),
                      {0.5 * lo2.hi, 0.5 * lo2.lo});
    DD emx2Mant = ddMul(emx2Hi.mant, corrLo);
    DD prod = ddMul(ddMul(TWO_OVER_SQRT_PI_DD, axS.mant), ddMul(emx2Mant, sum));
    res = normalizeDD(prod, axS.exp2 + emx2Hi.exp2);
  } else {
    // 3.5 < ax <= 9.0: Laplace continued fraction for erfc(ax) (all positive terms):
    //   erfc(ax) = exp(-ax^2) / sqrt(pi) / (ax + cf)
    //   erf(ax)  = 1 - erfc(ax)
    DD x2 = twoProd(ax, ax);
    ScaledDD emx2Hi = ddExp(-x2.hi);
    DD lo2 = twoProd(x2.lo, x2.lo);
    DD corrLo = ddAdd(ddSub({1.0, 0.0}, {x2.lo, 0.0}),
                      {0.5 * lo2.hi, 0.5 * lo2.lo});
    DD emx2 = scaledToDD(normalizeDD(ddMul(emx2Hi.mant, corrLo), emx2Hi.exp2));
    DD cf = {0.0, 0.0};
    DD axDD = {ax, 0.0};
    for (int k = 85; k >= 1; --k) {
      cf = ddDiv({static_cast<double>(k) * 0.5, 0.0}, ddAdd(axDD, cf));
    }
    DD erfcVal = ddDiv(ddMul(emx2, INV_SQRT_PI_DD), ddAdd(axDD, cf));
    res = normalizeDD(ddSub({1.0, 0.0}, erfcVal), 0);
  }
  if (neg && !res.isZero) {
    res.mant.hi = -res.mant.hi;
    res.mant.lo = -res.mant.lo;
  }
  return res;
}

// Compute the tail 1 - tanh(|x|) = 2 / (exp(2*|x|) + 1) as ScaledDD with full
// 100+ bits of relative precision for |x| >= 0.25 (avoids 1 - tail cancellation!).
static inline ScaledDD ddTanhTail(double ax) {
  assert(ax >= 0.25);
  if (ax > 400.0)
    return {{1.0, 0.0}, -1150, false}; // < 2^-1150 << every f64 midpoint tail
  ScaledDD e2x = ddExp(2.0 * ax);
  // e2x + 1 in ScaledDD (e2x.exp2 >= 0 since 2*ax >= 0.5 -> e^{2ax} >= 1.648)
  DD oneScaled = {std::ldexp(1.0, -static_cast<int>(e2x.exp2)), 0.0};
  DD denomMant = ddAdd(e2x.mant, oneScaled);
  DD ratio = ddDiv({2.0, 0.0}, denomMant);
  return normalizeDD(ratio, -e2x.exp2);
}

// Compute erfc(|x|) = 1 - erf(|x|) as ScaledDD with full 105+ bits of relative
// precision for |x| > 3.5 via Laplace's positive continued fraction.
static inline ScaledDD ddErfcTail(double ax) {
  assert(ax > 3.5);
  if (ax > 28.0)
    return {{1.0, 0.0}, -1150, false}; // erfc(28) < 2^-1130 << every f64 tail
  DD x2 = twoProd(ax, ax);
  ScaledDD emx2Hi = ddExp(-x2.hi);
  DD lo2 = twoProd(x2.lo, x2.lo);
  DD corrLo = ddAdd(ddSub({1.0, 0.0}, {x2.lo, 0.0}),
                    {0.5 * lo2.hi, 0.5 * lo2.lo});
  DD emx2Mant = ddMul(emx2Hi.mant, corrLo);
  DD cf = {0.0, 0.0};
  DD axDD = {ax, 0.0};
  for (int k = 85; k >= 1; --k) {
    cf = ddDiv({static_cast<double>(k) * 0.5, 0.0}, ddAdd(axDD, cf));
  }
  DD erfcMant = ddDiv(ddMul(emx2Mant, INV_SQRT_PI_DD), ddAdd(axDD, cf));
  return normalizeDD(erfcMant, emx2Hi.exp2);
}

static inline std::optional<bool> evalActAtRank(const fltSemantics &Sem,
                                                ActGateKind Kind, uint64_t R,
                                                const APFloat &C,
                                                const MidpointSpec &M,
                                                bool wantLe) {
  if (Kind == ActGateKind::Sigmoid || Kind == ActGateKind::SiLU) {
    auto sig = (Kind == ActGateKind::Sigmoid) ? evalSigmoidExact(Sem, R)
                                              : evalSiLUExact(Sem, R);
    if (!sig)
      return std::nullopt;
    APFloat::cmpResult cmp = sig->compare(C);
    if (cmp == APFloat::cmpLessThan)
      return true;
    if (cmp == APFloat::cmpEqual)
      return wantLe;
    return false;
  }

  if (M.alwaysTrue)
    return true;
  if (M.alwaysFalse)
    return false;
  bool Neg = false;
  uint64_t Mag = 0;
  double x = rankToDouble(Sem, R, Neg, Mag);
  if (std::isinf(x)) {
    // tanh(+-Inf) = erf(+-Inf) = +-1.0 exactly
    ScaledDD lim = normalizeDD({x < 0.0 ? -1.0 : 1.0, 0.0}, 0);
    int cmp = compareScaledCertified(lim, M.mid);
    if (cmp == 0)
      return M.wantBelowOrEq;
    return cmp < 0;
  }

  // Tail-direct comparison near +-1.0: avoids losing 54 bits to `1 - tail`
  // cancellation, certifying exact binary64 saturation cuts like tanh(x) < 1.0
  // and erf(x) < 1.0!
  double ax = std::fabs(x);
  bool tailEligible = (Kind == ActGateKind::Tanh && ax >= 0.25) ||
                      (Kind == ActGateKind::Erf && ax > 3.5);
  if (tailEligible && !M.mid.isZero &&
      (M.mid.exp2 == -1 || M.mid.exp2 == 0) &&
      ((x > 0.0 && M.mid.mant.hi > 0.0) ||
       (x < 0.0 && M.mid.mant.hi < 0.0))) {
    DD absMid = scaledToDD(M.mid);
    if (absMid.hi < 0.0) {
      absMid.hi = -absMid.hi;
      absMid.lo = -absMid.lo;
    }
    DD tailDiff = ddSub({1.0, 0.0}, absMid);
    if (absMid.hi >= 0.75 && tailDiff.hi > 0.0) {
      ScaledDD targetTail = normalizeDD(tailDiff, 0);
      ScaledDD fxTail = (Kind == ActGateKind::Tanh) ? ddTanhTail(ax)
                                                    : ddErfcTail(ax);
      int cmp = compareScaledCertified(fxTail, targetTail);
      if (cmp == 0)
        return std::nullopt;
      // For x > 0: f(x) = 1 - tail < mid  <=>  tail > 1 - mid  (cmp > 0)
      // For x < 0: f(x) = -(1 - tail) < -|mid|  <=>  tail < 1 - |mid|  (cmp < 0)
      return (x > 0.0) ? (cmp > 0) : (cmp < 0);
    }
  }

  ScaledDD fx = (Kind == ActGateKind::Tanh) ? ddTanh(x) : ddErf(x);
  int cmp = compareScaledCertified(fx, M.mid);
  if (cmp == 0)
    return std::nullopt;
  return cmp < 0;
}

static inline std::optional<std::optional<APFloat>>
searchActCut(const fltSemantics &Sem, ActGateKind Kind, const APFloat &C,
             bool wantLe) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned P = IsF32 ? 23u : 52u;
  int64_t Bias = IsF32 ? 127 : 1023;
  uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;
  uint64_t TopRank = 2 * InfBits + 1;

  MidpointSpec M = buildMidpoint(C, wantLe);
  if (Kind != ActGateKind::Sigmoid && Kind != ActGateKind::SiLU) {
    if (M.alwaysFalse)
      return std::optional<APFloat>(std::nullopt);
    if (M.alwaysTrue)
      return std::optional<APFloat>(APFloat::getInf(Sem, /*Negative=*/false));
  }

  uint64_t Lo = 1ULL;
  uint64_t Hi = TopRank + 1;
  while (Lo < Hi) {
    uint64_t Mid = Lo + (Hi - Lo) / 2;
    auto sat = evalActAtRank(Sem, Kind, Mid, C, M, wantLe);
    if (!sat)
      return std::nullopt;
    if (*sat)
      Lo = Mid + 1;
    else
      Hi = Mid;
  }
  if (Lo == 1ULL)
    return std::optional<APFloat>(std::nullopt);
  return std::optional<APFloat>(rankToAPFloat(Sem, Lo - 1));
}

static inline std::optional<APFloat> getConstantFP(Value *V) {
  if (auto *CFP = dyn_cast<ConstantFP>(V))
    return CFP->getValueAPF();
  if (auto *C = dyn_cast<Constant>(V))
    if (auto *CFP = dyn_cast_or_null<ConstantFP>(C->getSplatValue()))
      return CFP->getValueAPF();
  return std::nullopt;
}

static inline bool isExactConst(Value *V, double Val, bool CheckNegZero = false) {
  auto C = getConstantFP(V);
  if (!C || C->isNaN() || C->isInfinity())
    return false;
  if (CheckNegZero)
    return C->isZero() && C->isNegative();
  return C->isExactlyValue(Val);
}

static inline bool isPureActCall(CallInst *CI) {
  if (!asif::mathFunction(CI) || !CI->hasOneUse() || CI->hasOperandBundles() ||
      CI->isMustTailCall() || CI->isNoBuiltin() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getFastMathFlags().any() ||
      CI->getMetadata(LLVMContext::MD_fpmath))
    return false;
  if (!CI->doesNotAccessMemory() || !CI->willReturn() || !CI->doesNotThrow())
    return false;
  if (CI->arg_size() != 1)
    return false;
  Type *Ty = CI->getType();
  if (isa<ScalableVectorType>(Ty))
    return false;
  Type *Scalar = Ty->getScalarType();
  return (Scalar->isFloatTy() || Scalar->isDoubleTy()) &&
         CI->getArgOperand(0)->getType() == Ty;
}

static inline bool isExpCall(CallInst *CI) {
  if (!isPureActCall(CI))
    return false;
  if (auto *II = dyn_cast<IntrinsicInst>(CI))
    return II->getIntrinsicID() == Intrinsic::exp;
  Type *Ty = CI->getType();
  if (Ty->isVectorTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  return Ty->isFloatTy() ? (Name == "expf") : (Name == "exp");
}

} // namespace actgate_detail

struct ActGateMatch {
  Instruction *Root = nullptr;
  Value *Input = nullptr;
  ActGateKind Kind = ActGateKind::Sigmoid;
  bool Antitone = false; // true for 1 / (1 + exp(z)) (e.g. 2-class softmax 1/(1+exp(b-a)))
};

// Match a pure, single-use, IEEE-754 activation gate expression:
//   - sigmoid(x) = fdiv 1.0, (fadd 1.0, exp(fneg x))  (and commuted fadd / fsub -0.0, x)
//   - tanhf(x) / tanh(x) / llvm.tanh.*(x)
//   - erff(x) / erf(x)
static inline std::optional<ActGateMatch> matchActGate(Value *V) {
  // 1. Check direct call: tanhf/tanh/llvm.tanh or erff/erf
  if (auto *CI = dyn_cast<CallInst>(V)) {
    if (!actgate_detail::isPureActCall(CI))
      return std::nullopt;
    if (auto *II = dyn_cast<IntrinsicInst>(CI)) {
      if (II->getIntrinsicID() == Intrinsic::tanh)
        return ActGateMatch{CI, CI->getArgOperand(0), ActGateKind::Tanh};
      return std::nullopt;
    }
    Type *Ty = CI->getType();
    if (Ty->isVectorTy())
      return std::nullopt;
    Function *Callee = asif::mathFunction(CI);
    if (!Callee)
      return std::nullopt;
    StringRef Name = Callee->getName();
    if (Ty->isFloatTy()) {
      if (Name == "tanhf")
        return ActGateMatch{CI, CI->getArgOperand(0), ActGateKind::Tanh};
      if (Name == "erff")
        return ActGateMatch{CI, CI->getArgOperand(0), ActGateKind::Erf};
    } else {
      if (Name == "tanh")
        return ActGateMatch{CI, CI->getArgOperand(0), ActGateKind::Tanh};
      if (Name == "erf")
        return ActGateMatch{CI, CI->getArgOperand(0), ActGateKind::Erf};
    }
    return std::nullopt;
  }

  // 2. Check exact 3-rounding IEEE-754 sigmoid (1.0 / (1.0 + exp(-x))) or
  //    SiLU (x / (1.0 + exp(-x)))!
  auto *Div = dyn_cast<BinaryOperator>(V);
  if (!Div || Div->getOpcode() != Instruction::FDiv || !Div->hasOneUse() ||
      Div->getFastMathFlags().any() ||
      Div->getMetadata(LLVMContext::MD_fpmath))
    return std::nullopt;
  Type *Ty = Div->getType();
  if (isa<ScalableVectorType>(Ty))
    return std::nullopt;
  Type *Scalar = Ty->getScalarType();
  if (!(Scalar->isFloatTy() || Scalar->isDoubleTy()))
    return std::nullopt;
  bool IsOneNum = actgate_detail::isExactConst(Div->getOperand(0), 1.0);

  auto *Add = dyn_cast<BinaryOperator>(Div->getOperand(1));
  if (!Add || Add->getOpcode() != Instruction::FAdd || !Add->hasOneUse() ||
      Add->getFastMathFlags().any() ||
      Add->getMetadata(LLVMContext::MD_fpmath))
    return std::nullopt;
  Value *ExpVal = nullptr;
  if (actgate_detail::isExactConst(Add->getOperand(0), 1.0))
    ExpVal = Add->getOperand(1);
  else if (actgate_detail::isExactConst(Add->getOperand(1), 1.0))
    ExpVal = Add->getOperand(0);
  else
    return std::nullopt;

  auto *ExpCall = dyn_cast<CallInst>(ExpVal);
  if (!actgate_detail::isExpCall(ExpCall))
    return std::nullopt;

  Value *Arg = ExpCall->getArgOperand(0);
  Value *X = nullptr;
  if (auto *UO = dyn_cast<UnaryOperator>(Arg)) {
    if (UO->getOpcode() == Instruction::FNeg && UO->hasOneUse() &&
        !UO->getFastMathFlags().any() && !UO->getMetadata(LLVMContext::MD_fpmath))
      X = UO->getOperand(0);
  } else if (auto *Sub = dyn_cast<BinaryOperator>(Arg)) {
    if (Sub->getOpcode() == Instruction::FSub && Sub->hasOneUse() &&
        !Sub->getFastMathFlags().any() && !Sub->getMetadata(LLVMContext::MD_fpmath) &&
        actgate_detail::isExactConst(Sub->getOperand(0), 0.0,
                                     /*CheckNegZero=*/true))
      X = Sub->getOperand(1);
  }
  if (IsOneNum) {
    if (X)
      return ActGateMatch{Div, X, ActGateKind::Sigmoid, /*Antitone=*/false};
    // Antitone inverted sigmoid / 2-class softmax / 2-expert MoE router:
    //   1.0 / (1.0 + exp(z))  (e.g. z = b - a)
    return ActGateMatch{Div, Arg, ActGateKind::Sigmoid, /*Antitone=*/true};
  }
  // Exact 3-rounding IEEE-754 SiLU: x / (1.0 + exp(-x))
  if (X && Div->getOperand(0) == X)
    return ActGateMatch{Div, X, ActGateKind::SiLU, /*Antitone=*/false};
  return std::nullopt;
}

// Compute certified inclusive upper bounds {Strict, Inclusive} on X for
// `Act(X) < Y` and `Act(X) <= Y`. Returns std::nullopt if refused.
static inline std::optional<
    std::pair<std::optional<APFloat>, std::optional<APFloat>>>
actGateCuts(ActGateKind Kind, const APFloat &Y) {
  assert(!Y.isNaN());
  const fltSemantics &Sem = Y.getSemantics();
  auto Strict = actgate_detail::searchActCut(Sem, Kind, Y, /*wantLe=*/false);
  if (!Strict)
    return std::nullopt;
  auto Incl = actgate_detail::searchActCut(Sem, Kind, Y, /*wantLe=*/true);
  if (!Incl)
    return std::nullopt;
  return std::make_pair(*Strict, *Incl);
}

} // namespace asif

#endif
