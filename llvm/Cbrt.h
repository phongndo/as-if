// Exact elimination of cbrtf/cbrt in IEEE-754 comparisons against constant
// thresholds (AsIf/Float/Cbrt.lean, AsIf/Optimizations/CbrtCompare.lean).
//
// Because IEEE-754 cbrt is odd, strictly monotone across all finite values,
// never overflows on finite inputs (Cbrt.mag_lt_inf), maps NaN <-> NaN and
// +-Inf <-> +-Inf, and admits zero halfway ties (Cbrt.no_tie), every ordered
// or unordered comparison `cbrt(x) <cmp> C` collapses with zero rounding
// ambiguity to a direct IEEE-754 comparison on `x` against exact preimage
// bounds computed in 256-bit exact integer arithmetic (APInt).
#ifndef AS_IF_LLVM_CBRT_H
#define AS_IF_LLVM_CBRT_H

#include "MathContract.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Instructions.h"
#include <cassert>
#include <cstdint>
#include <optional>
#include <utility>

namespace asif {
using namespace llvm;

namespace cbrt_detail {

// Compute CbrtCompare.cut(f, K) in [1, infBits] for a nonnegative finite
// magnitude code K < infBits in IEEE binary32 or binary64 using exact
// 256-bit integer arithmetic (zero floating-point rounding).
//
// By Cbrt.no_tie, ((value(K) + value(K+1)) / 2)^3 never equals any float
// grid point, so cut(f, K) = floor_grid(M^3) + 1 (clamped to [1, infBits]).
static inline uint64_t cbrtCutCode(const fltSemantics &Sem, uint64_t K) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  assert(IsF32 || (&Sem == &APFloat::IEEEdouble()));
  const unsigned P = IsF32 ? 23u : 52u;
  const int64_t Bias = IsF32 ? 127 : 1023;
  const int64_t Q = Bias + static_cast<int64_t>(P) - 1;
  const uint64_t InfBits = static_cast<uint64_t>(2 * Bias + 1) << P;
  assert(K < InfBits);

  const uint64_t ExpField = K >> P;
  const uint64_t Frac = K & ((1ULL << P) - 1ULL);
  const uint64_t Mant = (ExpField == 0 ? 0ULL : (1ULL << P)) + Frac;
  const int64_t ShiftM = (ExpField == 0 ? 0 : static_cast<int64_t>(ExpField - 1));

  // Exact integer cube C = (2 * Mant + 1)^3 (at most 162 bits for binary64).
  APInt Base(256, 2 * Mant + 1);
  APInt C = Base * Base * Base;
  const int64_t E = 3 * ShiftM - 3 * Q - 3;
  const int64_t Msb = static_cast<int64_t>(C.getActiveBits() - 1);
  const int64_t UnbiasedExp = E + Msb;

  if (UnbiasedExp > Bias)
    return InfBits;
  if (UnbiasedExp < -Q)
    return 1ULL;

  if (UnbiasedExp >= 1 - Bias) {
    const uint64_t AExp = static_cast<uint64_t>(UnbiasedExp + Bias);
    const int64_t LsbExp = UnbiasedExp - static_cast<int64_t>(P);
    assert(LsbExp > E);
    const uint64_t FloorMant =
        C.lshr(static_cast<unsigned>(LsbExp - E)).getZExtValue();
    const uint64_t FloorCode =
        (AExp << P) | (FloorMant & ((1ULL << P) - 1ULL));
    return FloorCode + 1ULL;
  }

  const int64_t LsbExp = -Q;
  assert(LsbExp > E);
  const uint64_t FloorCode =
      C.lshr(static_cast<unsigned>(LsbExp - E)).getZExtValue();
  return FloorCode + 1ULL;
}

static inline APFloat packCode(const fltSemantics &Sem, bool Neg,
                               uint64_t MagCode) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  unsigned W = IsF32 ? 32u : 64u;
  uint64_t SignBit = Neg ? (1ULL << (W - 1)) : 0ULL;
  return APFloat(Sem, APInt(W, SignBit | MagCode));
}

} // namespace cbrt_detail

// Match a pure, single-use, non-StrictFP, default-FENV call to cbrtf or cbrt.
static inline CallInst *matchCbrtCall(Value *V) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!CI || !CI->hasOneUse() || CI->hasOperandBundles() ||
      CI->isMustTailCall() || CI->isNoBuiltin() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getFastMathFlags().any() ||
      CI->getMetadata(LLVMContext::MD_fpmath))
    return nullptr;
  if (!CI->doesNotAccessMemory() || !CI->willReturn() || !CI->doesNotThrow())
    return nullptr;
  if (CI->arg_size() != 1)
    return nullptr;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return nullptr;
  Type *Ty = CI->getType();
  if (CI->getArgOperand(0)->getType() != Ty)
    return nullptr;
  StringRef Name = Callee->getName();
  if (Ty->isFloatTy() && Name == "cbrtf")
    return CI;
  if (Ty->isDoubleTy() && Name == "cbrt")
    return CI;
  return nullptr;
}

// Compute inclusive upper bounds {Strict, Inclusive} on X for
// `cbrt(X) < Y` and `cbrt(X) <= Y`, respectively.
static inline std::pair<std::optional<APFloat>, std::optional<APFloat>>
cbrtCuts(const APFloat &Y) {
  assert(!Y.isNaN());
  const fltSemantics &Sem = Y.getSemantics();
  if (Y.isInfinity()) {
    if (Y.isNegative())
      return {std::nullopt, APFloat::getInf(Sem, /*Negative=*/true)};
    return {APFloat::getLargest(Sem, /*Negative=*/false),
            APFloat::getInf(Sem, /*Negative=*/false)};
  }
  if (Y.isZero()) {
    return {APFloat::getSmallest(Sem, /*Negative=*/true),
            APFloat::getZero(Sem, /*Negative=*/false)};
  }
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  uint64_t SignMask = IsF32 ? 0x80000000ULL : 0x8000000000000000ULL;
  uint64_t Raw = Y.bitcastToAPInt().getZExtValue();
  uint64_t Mag = Raw & ~SignMask;
  assert(Mag > 0);
  if (!Y.isNegative()) {
    // cbrt(x) < +Mag  <=>  x <= +(cut(Mag - 1) - 1)
    // cbrt(x) <= +Mag <=>  x <= +(cut(Mag) - 1)
    uint64_t CutStrict = cbrt_detail::cbrtCutCode(Sem, Mag - 1) - 1;
    uint64_t CutIncl = cbrt_detail::cbrtCutCode(Sem, Mag) - 1;
    return {cbrt_detail::packCode(Sem, false, CutStrict),
            cbrt_detail::packCode(Sem, false, CutIncl)};
  }
  // cbrt(x) < -Mag  <=>  x <= -(cut(Mag))
  // cbrt(x) <= -Mag <=>  x <= -(cut(Mag - 1))
  uint64_t CutStrict = cbrt_detail::cbrtCutCode(Sem, Mag);
  uint64_t CutIncl = cbrt_detail::cbrtCutCode(Sem, Mag - 1);
  return {cbrt_detail::packCode(Sem, true, CutStrict),
          cbrt_detail::packCode(Sem, true, CutIncl)};
}

} // namespace asif

#endif
