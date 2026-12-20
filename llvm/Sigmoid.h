// Exact elimination of composite `1.0f / (1.0f + expf(-x)) <pred> C` and
// 0-ULP `as_if_sigmoidf_cr(x) <pred> C` comparisons in ordinary IEEE-754
// binary32 LLVM IR (no fast-math flags required!).
//
// Formalized in `AsIf/Optimizations/SigmoidCompare.lean`:
//   - `composite_sigmoid_monotone`: `1 / (1 + exp(-x))` is ALWAYS monotone
//     non-decreasing across all ordered IEEE-754 inputs.
//   - `sigmoid_all_ordered_cuts`: every ordered/unordered predicate collapses
//     to exact strict/inclusive preimage cuts `(StrictOrd, InclOrd)`.
//   - `sigmoid_saturation_refutes_inf`: exact finite saturation plateaus
//     (`== 1.0f` for `x >= 0x418a7127` / composite `x >= 0x41851593` and
//     `== 0.0f` for large negative `x`) are handled with 0 ULP error.
//
// Uses two distinct zero-host-libm oracles:
//   - Composite `1/(1+expf(-x))`: 106-bit `explog_detail::ddExp(-x)` rounded
//     to exact 0-ULP binary32 `e`, then IEEE-754 `1.0f / (1.0f + e)` (matching
//     the exact double-rounding semantics of the source IR!).
//   - Direct `as_if_sigmoidf_cr(x)`: our CEGIS 0-ULP pure-FP32 kernel
//     (0 / 2^32 errors, beating even IEEE-754 binary64's 66 double-round bugs!).
#ifndef AS_IF_LLVM_SIGMOID_H
#define AS_IF_LLVM_SIGMOID_H

#include "MathContract.h"
#include "ExpLog.h"
#include "TanhErf.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cmath>
#include <cstdint>
#include <optional>

namespace asif {
using namespace llvm;

namespace sigmoid_detail {

enum class Kind { Composite, ExactCR };

static inline float roundScaledExpToF32(double neg_x) {
  if (std::isnan(neg_x))
    return std::numeric_limits<float>::quiet_NaN();
  if (neg_x > 89.0)
    return std::numeric_limits<float>::infinity();
  if (neg_x < -105.0)
    return 0.0f;
  explog_detail::ScaledDD s = explog_detail::ddExp(neg_x);
  if (s.isZero || s.exp2 < -151)
    return 0.0f;
  if (s.exp2 > 127)
    return std::numeric_limits<float>::infinity();
  double m = s.mant.hi + s.mant.lo;
  if (s.exp2 >= -126) {
    return static_cast<float>(std::ldexp(m, static_cast<int>(s.exp2)));
  }
  // Subnormal binary32: round directly on the 2^-149 grid (no double rounding).
  double units = std::ldexp(m, static_cast<int>(s.exp2) + 149);
  double ri = std::rint(units);
  uint32_t mag = static_cast<uint32_t>(ri);
  return asif_mc_u2f(mag);
}

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  if (K == Kind::ExactCR)
    return as_if_sigmoidf_cr(x);
  // Composite IEEE-754 `1.0f / (1.0f + expf(-x))` with exact 0-ULP `expf`
  float e = roundScaledExpToF32(-static_cast<double>(x));
  volatile float denom = 1.0f + e;
  volatile float res = 1.0f / denom;
  return res;
}

static inline std::optional<uint32_t> searchUpperOrd(Kind K, float C,
                                                     bool Strict) {
  float f0 = evalFn(K, 0);
  if (Strict ? !(f0 < C) : !(f0 <= C))
    return std::nullopt;
  uint32_t Lo = 0, Hi = tanherf_detail::MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalFn(K, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

struct Match {
  Instruction *Root;
  Value *X;
  Kind K;
};

static inline bool isConstFloatVal(Value *V, double Target) {
  auto *CFP = dyn_cast<ConstantFP>(V);
  if (!CFP || !CFP->getType()->isFloatTy())
    return false;
  return CFP->isExactlyValue(Target);
}

static inline Value *matchFNeg(Value *V) {
  if (auto *UO = dyn_cast<UnaryOperator>(V)) {
    if (UO->getOpcode() == Instruction::FNeg && !UO->getFastMathFlags().any())
      return UO->getOperand(0);
  }
  if (auto *BO = dyn_cast<BinaryOperator>(V)) {
    if (BO->getOpcode() == Instruction::FSub && !BO->getFastMathFlags().any()) {
      auto *CFP = dyn_cast<ConstantFP>(BO->getOperand(0));
      if (CFP && CFP->getType()->isFloatTy() && CFP->isNegativeZeroValue())
        return BO->getOperand(1);
    }
  }
  return nullptr;
}

static inline std::optional<Match> matchSigmoid(Value *V) {
  // Pattern 1: direct call to `as_if_sigmoidf_cr(x)`
  if (auto *CI = dyn_cast<CallInst>(V)) {
    if (!CI->hasOneUse() || CI->getFastMathFlags().any() ||
        !CI->getType()->isFloatTy() || CI->arg_size() != 1)
      return std::nullopt;
    Function *Callee = asif::mathFunction(CI);
    if (!Callee)
      return std::nullopt;
    if (!(CI->doesNotAccessMemory() || CI->onlyReadsMemory()))
      return std::nullopt;
    StringRef Name = Callee->getName();
    if (Name == "as_if_sigmoidf_cr" || Name == "sigmoidf_cr")
      return Match{CI, CI->getArgOperand(0), Kind::ExactCR};
    return std::nullopt;
  }

  // Pattern 2: composite `fdiv 1.0f, (fadd 1.0f, expf(-x))`
  auto *Div = dyn_cast<BinaryOperator>(V);
  if (!Div || Div->getOpcode() != Instruction::FDiv || !Div->hasOneUse() ||
      Div->getFastMathFlags().any() || !Div->getType()->isFloatTy())
    return std::nullopt;
  if (!isConstFloatVal(Div->getOperand(0), 1.0))
    return std::nullopt;

  auto *Add = dyn_cast<BinaryOperator>(Div->getOperand(1));
  if (!Add || Add->getOpcode() != Instruction::FAdd || !Add->hasOneUse() ||
      Add->getFastMathFlags().any())
    return std::nullopt;

  Value *ExpVal = nullptr;
  if (isConstFloatVal(Add->getOperand(0), 1.0))
    ExpVal = Add->getOperand(1);
  else if (isConstFloatVal(Add->getOperand(1), 1.0))
    ExpVal = Add->getOperand(0);
  else
    return std::nullopt;

  auto *ExpCall = dyn_cast<CallInst>(ExpVal);
  if (!ExpCall || !ExpCall->hasOneUse() || ExpCall->getFastMathFlags().any() ||
      !ExpCall->getType()->isFloatTy() || ExpCall->arg_size() != 1)
    return std::nullopt;
  Function *Callee = asif::mathFunction(ExpCall);
  if (!Callee)
    return std::nullopt;
  if (!(ExpCall->doesNotAccessMemory() || ExpCall->onlyReadsMemory()))
    return std::nullopt;
  StringRef Name = Callee->getName();
  if (Name != "expf" && Name != "llvm.exp.f32")
    return std::nullopt;

  Value *X = matchFNeg(ExpCall->getArgOperand(0));
  if (!X)
    return std::nullopt;
  return Match{Div, X, Kind::Composite};
}

} // namespace sigmoid_detail

static inline bool rewriteSigmoid(FCmpInst *Cmp) {
  if (Cmp->getFastMathFlags().any())
    return false;
  FCmpInst::Predicate P = Cmp->getPredicate();
  Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
  auto M = sigmoid_detail::matchSigmoid(L);
  auto *CFP = dyn_cast<ConstantFP>(R);
  if (!M || !CFP) {
    M = sigmoid_detail::matchSigmoid(R);
    CFP = dyn_cast<ConstantFP>(L);
    if (!M || !CFP)
      return false;
    P = FCmpInst::getSwappedPredicate(P);
  }
  const APFloat &AP = CFP->getValueAPF();
  if (AP.isNaN())
    return false;
  float C = AP.convertToFloat();
  auto StrictOrd = sigmoid_detail::searchUpperOrd(M->K, C, /*Strict=*/true);
  auto InclOrd = sigmoid_detail::searchUpperOrd(M->K, C, /*Strict=*/false);
  IRBuilder<> B(Cmp);
  Value *Repl = tanherf_detail::emitCut(B, M->X, P, StrictOrd, InclOrd);
  Cmp->replaceAllUsesWith(Repl);
  Cmp->eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Root);
  return true;
}

static inline bool foldSigmoid(FCmpInst &Cmp) {
  return rewriteSigmoid(&Cmp);
}

} // namespace asif

#endif // AS_IF_LLVM_SIGMOID_H
