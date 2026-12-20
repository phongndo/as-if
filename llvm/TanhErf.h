// Exact elimination of `tanhf(x) <pred> C` and `erff(x) <pred> C` comparisons
// in ordinary IEEE-754 binary32 LLVM IR (no fast-math flags required!).
//
// Uses our CEGIS-synthesized 0-ULP pure-FP32 `as_if_tanhf_cr` / `as_if_erff_cr`
// kernels (`kernels/x86_64/math_core_cr.h`, exhaustively verified 0 / 2^32) as
// the compile-time monotone oracle — zero host libm dependence, exact handling
// of saturation plateaus (`tanhf(x) == 1.0f` iff `x >= 0x41102cb4`,
// `erff(x) == 1.0f` iff `x >= 0x407b3878`), signed zeros, ±Inf, and NaN!
#ifndef AS_IF_LLVM_TANHERF_H
#define AS_IF_LLVM_TANHERF_H

#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#endif
#include "MathContract.h"
#include "../kernels/x86_64/math_core_cr.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <cstring>
#include <optional>

namespace asif {
using namespace llvm;

namespace tanherf_detail {

enum class Kind { Tanh, Erf };

static constexpr uint32_t MAX_ORD = 0xFF000000u; // maps to +Inf (0x7f800000)
static constexpr uint32_t ZERO_ORD = 0x7F800000u;

// Monotone bijection between [0, MAX_ORD] and non-NaN binary32 values
// (-Inf -> 0, -min_sub -> 0x7f7fffff, 0.0 -> 0x7f800000, +Inf -> 0xff000000).
static inline uint32_t ordToBits(uint32_t ord) {
  if (ord < ZERO_ORD)
    return 0xFF800000u - ord;
  return ord - ZERO_ORD;
}

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(ordToBits(ord));
  return (K == Kind::Tanh) ? as_if_tanhf_cr(x) : as_if_erff_cr(x);
}

// Find the largest `ord in [0, MAX_ORD]` such that:
//   Strict=true:  f(ord) <  C
//   Strict=false: f(ord) <= C
// Returns std::nullopt if no ordered input satisfies the condition.
static inline std::optional<uint32_t> searchUpperOrd(Kind K, float C,
                                                     bool Strict) {
  float f0 = evalFn(K, 0);
  if (Strict ? !(f0 < C) : !(f0 <= C))
    return std::nullopt;
  uint32_t Lo = 0, Hi = MAX_ORD;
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

static inline APFloat apfFromOrd(uint32_t ord) {
  return APFloat(APFloat::IEEEsingle(), APInt(32, ordToBits(ord)));
}

struct Match {
  CallInst *Call;
  Value *X;
  Kind K;
};

static inline std::optional<Match> matchCall(Value *V) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!CI || !CI->hasOneUse() || CI->getFastMathFlags().any() ||
      !CI->getType()->isFloatTy())
    return std::nullopt;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee || CI->arg_size() != 1)
    return std::nullopt;
  if (!(CI->doesNotAccessMemory() || CI->onlyReadsMemory()))
    return std::nullopt;
  StringRef Name = Callee->getName();
  if (Name == "tanhf" || Name == "llvm.tanh.f32")
    return Match{CI, CI->getArgOperand(0), Kind::Tanh};
  if (Name == "erff" || Name == "llvm.erf.f32")
    return Match{CI, CI->getArgOperand(0), Kind::Erf};
  return std::nullopt;
}

static inline Constant *boolConst(Type *Ty, bool V) {
  return V ? Constant::getAllOnesValue(Ty) : Constant::getNullValue(Ty);
}

static inline Value *emitCut(IRBuilder<> &B, Value *X, FCmpInst::Predicate P,
                             std::optional<uint32_t> StrictOrd,
                             std::optional<uint32_t> InclOrd) {
  Type *T = X->getType();
  Type *R = B.getInt1Ty();
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");

  Value *Ord = nullptr;
  auto valid = [&]() -> Value * {
    if (!Ord)
      Ord = B.CreateFCmpORD(X, ConstantFP::getZero(T), "asif.ord");
    return Ord;
  };
  auto le = [&](std::optional<uint32_t> K) -> Value * {
    if (!K)
      return boolConst(R, false);
    if (*K == MAX_ORD)
      return valid();
    return B.CreateFCmpOLE(X, ConstantFP::get(T, apfFromOrd(*K)), "asif.le");
  };
  auto gt = [&](std::optional<uint32_t> K) -> Value * {
    if (!K)
      return valid();
    if (*K == MAX_ORD)
      return boolConst(R, false);
    return B.CreateFCmpOGT(X, ConstantFP::get(T, apfFromOrd(*K)), "asif.gt");
  };

  bool Negate = FCmpInst::isUnordered(P);
  if (Negate)
    P = FCmpInst::getInversePredicate(P);

  Value *V = nullptr;
  switch (P) {
  case FCmpInst::FCMP_FALSE: V = boolConst(R, false); break;
  case FCmpInst::FCMP_TRUE:  V = boolConst(R, true);  break;
  case FCmpInst::FCMP_ORD:   V = valid(); break;
  case FCmpInst::FCMP_OLT:   V = le(StrictOrd); break;
  case FCmpInst::FCMP_OLE:   V = le(InclOrd); break;
  case FCmpInst::FCMP_OGT:   V = gt(InclOrd); break;
  case FCmpInst::FCMP_OGE:   V = gt(StrictOrd); break;
  case FCmpInst::FCMP_OEQ: {
    if (StrictOrd == InclOrd)
      V = boolConst(R, false);
    else if (!StrictOrd)
      V = le(InclOrd);
    else if (InclOrd && *InclOrd == MAX_ORD)
      V = gt(StrictOrd);
    else
      V = B.CreateAnd(gt(StrictOrd), le(InclOrd), "asif.eq");
    break;
  }
  case FCmpInst::FCMP_ONE: {
    if (StrictOrd == InclOrd)
      V = valid();
    else if (!StrictOrd)
      V = gt(InclOrd);
    else if (InclOrd && *InclOrd == MAX_ORD)
      V = le(StrictOrd);
    else
      V = B.CreateOr(le(StrictOrd), gt(InclOrd), "asif.ne");
    break;
  }
  default:
    llvm_unreachable("expected ordered predicate");
  }
  return Negate ? B.CreateNot(V, "asif.not") : V;
}

} // namespace tanherf_detail

static inline bool rewriteTanhErf(FCmpInst *Cmp) {
  if (Cmp->getFastMathFlags().any())
    return false;
  FCmpInst::Predicate P = Cmp->getPredicate();
  Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
  auto M = tanherf_detail::matchCall(L);
  auto *CFP = dyn_cast<ConstantFP>(R);
  if (!M || !CFP) {
    M = tanherf_detail::matchCall(R);
    CFP = dyn_cast<ConstantFP>(L);
    if (!M || !CFP)
      return false;
    P = FCmpInst::getSwappedPredicate(P);
  }
  const APFloat &AP = CFP->getValueAPF();
  if (AP.isNaN())
    return false;
  float C = AP.convertToFloat();
  auto StrictOrd = tanherf_detail::searchUpperOrd(M->K, C, /*Strict=*/true);
  auto InclOrd = tanherf_detail::searchUpperOrd(M->K, C, /*Strict=*/false);
  IRBuilder<> B(Cmp);
  Value *Repl = tanherf_detail::emitCut(B, M->X, P, StrictOrd, InclOrd);
  Cmp->replaceAllUsesWith(Repl);
  Cmp->eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Call);
  return true;
}

static inline bool foldTanhErf(FCmpInst &Cmp) {
  return rewriteTanhErf(&Cmp);
}

} // namespace asif

#endif // AS_IF_LLVM_TANHERF_H
