// Exact elimination of `asinf(x) <pred> C`, `@llvm.asin.f32(x) <pred> C`,
// `as_if_asinf_cr(x) <pred> C`, `acosf(x) <pred> C`, `@llvm.acos.f32(x) <pred> C`,
// and `as_if_acosf_cr(x) <pred> C` comparisons in ordinary IEEE-754 binary32 LLVM IR
// (no fast-math flags required!).
//
// Backed by `AsIf/Optimizations/AsinAcosCompare.lean` (`DomainMonotone` for `asinf`,
// `DomainAntitone` for `acosf`) and our zero-LUT, pure-FP32 0-ULP `as_if_asinf_cr` /
// `as_if_acosf_cr` kernels (`kernels/x86_64/math_core_cr.h`, exhaustively verified
// 0 / 2^32, beating IEEE-754 binary64 on both `acosf` double-rounding traps).
//
// Preserves exact IEEE-754 `NaN` semantics for all `|x| > 1.0f`, `±Inf`, and `NaN`,
// as well as signed zeros (`-0.0f` / `+0.0f`) across all 14 ordered & unordered predicates!
#ifndef AS_IF_LLVM_ASINACOS_H
#define AS_IF_LLVM_ASINACOS_H

#include "MathContract.h"
#include "TanhErf.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <optional>

namespace asif {
using namespace llvm;

namespace asinacos_detail {

enum class Kind { Asin, Acos };

// Exact domain endpoints under `tanherf_detail::ordToBits`:
//   ordToBits(0x40000000) = 0xbf800000 (-1.0f)
//   ordToBits(0xbf000000) = 0x3f800000 (+1.0f)
static constexpr uint32_t ORD_NEG1 = 0x40000000u;
static constexpr uint32_t ORD_POS1 = 0xBF000000u;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::Asin) ? as_if_asinf_cr(x) : as_if_acosf_cr(x);
}

// For increasing `asinf` on [ORD_NEG1, ORD_POS1]:
// largest `ord` in [ORD_NEG1, ORD_POS1] such that f(ord) < C (Strict) or <= C (!Strict).
static inline std::optional<uint32_t> searchAsinUpper(float C, bool Strict) {
  float fLo = evalFn(Kind::Asin, ORD_NEG1);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = ORD_NEG1, Hi = ORD_POS1;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalFn(Kind::Asin, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

// For decreasing (antitone) `acosf` on [ORD_NEG1, ORD_POS1]:
// smallest `ord` in [ORD_NEG1, ORD_POS1] such that g(ord) < C (Strict) or <= C (!Strict).
static inline std::optional<uint32_t> searchAcosLower(float C, bool Strict) {
  float fHi = evalFn(Kind::Acos, ORD_POS1);
  if (Strict ? !(fHi < C) : !(fHi <= C))
    return std::nullopt;
  uint32_t Lo = ORD_NEG1, Hi = ORD_POS1;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo) >> 1);
    float fm = evalFn(Kind::Acos, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Hi = Mid;
    else
      Lo = Mid + 1u;
  }
  return Lo;
}

// Emit ordered closed interval `lo <= X && X <= hi` (with single-point collapse `X == lo`).
static inline Value *emitClosedInterval(IRBuilder<> &B, Value *X,
                                        uint32_t LoOrd, uint32_t HiOrd) {
  Type *Ty = X->getType();
  if (LoOrd > HiOrd)
    return ConstantInt::getFalse(B.getContext());
  if (LoOrd == HiOrd)
    return B.CreateFCmpOEQ(X, ConstantFP::get(Ty, tanherf_detail::apfFromOrd(LoOrd)),
                           "asif.eq");
  Value *Ge = B.CreateFCmpOGE(
      X, ConstantFP::get(Ty, tanherf_detail::apfFromOrd(LoOrd)), "asif.lo");
  Value *Le = B.CreateFCmpOLE(
      X, ConstantFP::get(Ty, tanherf_detail::apfFromOrd(HiOrd)), "asif.hi");
  return B.CreateAnd(Ge, Le, "asif.in");
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)
    return emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);

  // Every ordered predicate on [ORD_NEG1, ORD_POS1] reduces either to a single
  // closed interval [Lo, Hi] (for olt, ole, ogt, oge, oeq) or to the union of
  // two disjoint closed intervals [ORD_NEG1, Lo1] U [Lo2, ORD_POS1] (for one).
  if (K == Kind::Asin) {
    auto SC = searchAsinUpper(C, /*Strict=*/true);
    auto IC = searchAsinUpper(C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? emitClosedInterval(B, X, ORD_NEG1, *SC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? emitClosedInterval(B, X, ORD_NEG1, *IC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC)
        return emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*IC >= ORD_POS1)
        return ConstantInt::getFalse(B.getContext());
      return emitClosedInterval(B, X, *IC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OGE:
      if (!SC)
        return emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*SC >= ORD_POS1)
        return ConstantInt::getFalse(B.getContext());
      return emitClosedInterval(B, X, *SC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : ORD_NEG1;
      return emitClosedInterval(B, X, Lo, *IC);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? emitClosedInterval(B, X, ORD_NEG1, *SC) : nullptr;
      Value *Right = (!IC)
                         ? emitClosedInterval(B, X, ORD_NEG1, ORD_POS1)
                         : (*IC < ORD_POS1
                                ? emitClosedInterval(B, X, *IC + 1u, ORD_POS1)
                                : nullptr);
      if (!Left && !Right)
        return ConstantInt::getFalse(B.getContext());
      if (!Left)
        return Right;
      if (!Right)
        return Left;
      return B.CreateOr(Left, Right, "asif.one");
    }
    default:
      llvm_unreachable("expected ordered predicate");
    }
  } else {
    // Antitone `acosf`:
    //   acos(x) <  C  <->  SC <= x <= ORD_POS1
    //   acos(x) <= C  <->  IC <= x <= ORD_POS1
    //   acos(x) >  C  <->  ORD_NEG1 <= x < IC
    //   acos(x) >= C  <->  ORD_NEG1 <= x < SC
    auto SC = searchAcosLower(C, /*Strict=*/true);
    auto IC = searchAcosLower(C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? emitClosedInterval(B, X, *SC, ORD_POS1)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? emitClosedInterval(B, X, *IC, ORD_POS1)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC)
        return emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*IC <= ORD_NEG1)
        return ConstantInt::getFalse(B.getContext());
      return emitClosedInterval(B, X, ORD_NEG1, *IC - 1u);
    case FCmpInst::FCMP_OGE:
      if (!SC)
        return emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*SC <= ORD_NEG1)
        return ConstantInt::getFalse(B.getContext());
      return emitClosedInterval(B, X, ORD_NEG1, *SC - 1u);
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Hi = SC ? (*SC - 1u) : ORD_POS1;
      return emitClosedInterval(B, X, *IC, Hi);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = (!IC)
                        ? emitClosedInterval(B, X, ORD_NEG1, ORD_POS1)
                        : (*IC > ORD_NEG1
                               ? emitClosedInterval(B, X, ORD_NEG1, *IC - 1u)
                               : nullptr);
      Value *Right = SC ? emitClosedInterval(B, X, *SC, ORD_POS1) : nullptr;
      if (!Left && !Right)
        return ConstantInt::getFalse(B.getContext());
      if (!Left)
        return Right;
      if (!Right)
        return Left;
      return B.CreateOr(Left, Right, "asif.one");
    }
    default:
      llvm_unreachable("expected ordered predicate");
    }
  }
}

struct Match {
  CallInst *Call;
  Value *X;
  Kind K;
};

static inline std::optional<Match> matchCall(Value *V) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!CI || !CI->hasOneUse() || CI->getFastMathFlags().any() ||
      !CI->getType()->isFloatTy() || CI->arg_size() != 1)
    return std::nullopt;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return std::nullopt;
  if (!(CI->doesNotAccessMemory() || CI->onlyReadsMemory()))
    return std::nullopt;
  StringRef Name = Callee->getName();
  if (Name == "asinf" || Name == "llvm.asin.f32" ||
      Name == "as_if_asinf_cr" || Name == "asinf_cr")
    return Match{CI, CI->getArgOperand(0), Kind::Asin};
  if (Name == "acosf" || Name == "llvm.acos.f32" ||
      Name == "as_if_acosf_cr" || Name == "acosf_cr")
    return Match{CI, CI->getArgOperand(0), Kind::Acos};
  return std::nullopt;
}

} // namespace asinacos_detail

static inline bool rewriteAsinAcos(FCmpInst *Cmp) {
  if (Cmp->getFastMathFlags().any())
    return false;
  FCmpInst::Predicate P = Cmp->getPredicate();
  Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
  auto M = asinacos_detail::matchCall(L);
  auto *CFP = dyn_cast<ConstantFP>(R);
  if (!M || !CFP) {
    M = asinacos_detail::matchCall(R);
    CFP = dyn_cast<ConstantFP>(L);
    if (!M || !CFP)
      return false;
    P = FCmpInst::getSwappedPredicate(P);
  }
  const APFloat &AP = CFP->getValueAPF();
  if (AP.isNaN())
    return false;
  float C = AP.convertToFloat();
  IRBuilder<> B(Cmp);
  Value *X = M->X;
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  bool Negate = FCmpInst::isUnordered(P);
  FCmpInst::Predicate OP = Negate ? FCmpInst::getInversePredicate(P) : P;
  Value *V = asinacos_detail::emitOrdered(B, X, M->K, OP, C);
  Value *Repl = Negate ? B.CreateNot(V, "asif.not") : V;
  Cmp->replaceAllUsesWith(Repl);
  Cmp->eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Call);
  return true;
}

static inline bool foldAsinAcos(FCmpInst &Cmp) {
  return rewriteAsinAcos(&Cmp);
}

} // namespace asif

#endif // AS_IF_LLVM_ASINACOS_H
