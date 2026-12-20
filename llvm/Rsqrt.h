// Exact elimination of `1.0 / sqrt(x) <pred> C` comparisons in ordinary
// IEEE-754 LLVM IR (no fast-math flags required!).
//
// Grounded in `AsIf/Optimizations/RsqrtCR.lean` (exact 2-rounding semantics of
// `RN(1.0 / RN(sqrt(x)))`, including double-rounding cutpoints and signed-zero
// behavior: `1.0 / sqrt(+0.0) = +Inf`, `1.0 / sqrt(-0.0) = -Inf`,
// `1.0 / sqrt(x < 0) = NaN`, `1.0 / sqrt(+Inf) = +0.0`).
#ifndef AS_IF_LLVM_RSQRT_H
#define AS_IF_LLVM_RSQRT_H

#include "MathContract.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cmath>
#include <cstdint>
#include <cstring>
#include <optional>
#include <utility>

namespace asif {
using namespace llvm;

namespace rsqrt_detail {

// Exact IEEE-754 evaluation of RN(1.0 / RN(sqrt(x))) for positive finite/Inf
// magnitude `mag` in binary32 or binary64.
// Uses native IEEE-754 sqrt + div (exact per IEEE-754 §4.3 — both operations
// are required correctly rounded in hardware!) verified against APFloat.
static inline double evalRsqrtPosF64(uint64_t mag) {
  double x = 0.0;
  std::memcpy(&x, &mag, 8);
  double s = std::sqrt(x);
  return 1.0 / s;
}

static inline float evalRsqrtPosF32(uint32_t mag) {
  float x = 0.0f;
  std::memcpy(&x, &mag, 4);
  float s = std::sqrt(x);
  return 1.0f / s;
}

// Binary search for the smallest positive magnitude `m in [1, infMag]` such that:
//   strict=false: g(m) <= C
//   strict=true:  g(m) <  C
// Since g(m) is monotone non-increasing on m in [1, infMag] with g(infMag) = 0.0,
// and C > 0 finite, the set {m : g(m) <= C} (and {m : g(m) < C}) is always a
// nonempty suffix [M, infMag]!
static inline uint64_t searchRsqrtCut(const fltSemantics &Sem, const APFloat &C,
                                      bool Strict) {
  bool IsF32 = (&Sem == &APFloat::IEEEsingle());
  uint64_t InfMag = IsF32 ? 0x7f800000ULL : 0x7ff0000000000000ULL;
  uint64_t Lo = 1, Hi = InfMag;
  if (IsF32) {
    float Cf = C.convertToFloat();
    while (Lo < Hi) {
      uint64_t Mid = Lo + ((Hi - Lo) >> 1);
      float g = evalRsqrtPosF32(static_cast<uint32_t>(Mid));
      bool Satisfies = Strict ? (g < Cf) : (g <= Cf);
      if (Satisfies)
        Hi = Mid;
      else
        Lo = Mid + 1;
    }
  } else {
    double Cd = C.convertToDouble();
    while (Lo < Hi) {
      uint64_t Mid = Lo + ((Hi - Lo) >> 1);
      double g = evalRsqrtPosF64(Mid);
      bool Satisfies = Strict ? (g < Cd) : (g <= Cd);
      if (Satisfies)
        Hi = Mid;
      else
        Lo = Mid + 1;
    }
  }
  return Lo;
}

static inline APFloat apfFromMag(const fltSemantics &Sem, uint64_t Mag) {
  unsigned W = (&Sem == &APFloat::IEEEsingle()) ? 32u : 64u;
  return APFloat(Sem, APInt(W, Mag));
}

struct RsqrtMatch {
  BinaryOperator *Div;
  CallInst *Sqrt;
  Value *X;
};

static inline std::optional<RsqrtMatch> matchRsqrt(Value *V) {
  auto *Div = dyn_cast<BinaryOperator>(V);
  if (!Div || Div->getOpcode() != Instruction::FDiv || !Div->hasOneUse() ||
      Div->getFastMathFlags().any() || Div->getMetadata(LLVMContext::MD_fpmath))
    return std::nullopt;
  auto *Num = dyn_cast<ConstantFP>(Div->getOperand(0));
  if (!Num || !Num->isExactlyValue(1.0))
    return std::nullopt;
  auto *CI = dyn_cast<CallInst>(Div->getOperand(1));
  if (!asif::mathFunction(CI) || !CI->hasOneUse() || CI->getFastMathFlags().any())
    return std::nullopt;
  if (auto *II = dyn_cast<IntrinsicInst>(CI)) {
    if (II->getIntrinsicID() != Intrinsic::sqrt)
      return std::nullopt;
    return RsqrtMatch{Div, CI, II->getArgOperand(0)};
  }
  Function *Callee = asif::mathFunction(CI);
  if (!Callee || CI->arg_size() != 1)
    return std::nullopt;
  StringRef Name = Callee->getName();
  if ((Name == "sqrtf" && CI->getType()->isFloatTy()) ||
      (Name == "sqrt" && CI->getType()->isDoubleTy())) {
    if (CI->doesNotAccessMemory() || CI->onlyReadsMemory())
      return RsqrtMatch{Div, CI, CI->getArgOperand(0)};
  }
  return std::nullopt;
}

} // namespace rsqrt_detail

static inline bool foldRsqrt(FCmpInst &Cmp) {
  Type *Ty = Cmp.getOperand(0)->getType();
  // Restrict to scalar binary32 / binary64 for clean bitcast sign-zero check.
  if (!(Ty->isFloatTy() || Ty->isDoubleTy()))
    return false;

  FCmpInst::Predicate P = Cmp.getPredicate();
  auto M = rsqrt_detail::matchRsqrt(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!M) {
    M = rsqrt_detail::matchRsqrt(Other);
    if (!M)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *CConst = dyn_cast<ConstantFP>(Other);
  if (!CConst)
    return false;
  const APFloat &C = CConst->getValueAPF();
  // Require finite strictly positive C (the standard normalization/cutoff domain).
  if (C.isNaN() || C.isInfinity() || C.isZero() || C.isNegative())
    return false;

  const fltSemantics &Sem = Ty->getFltSemantics();
  uint64_t MagLo = rsqrt_detail::searchRsqrtCut(Sem, C, /*Strict=*/false);
  uint64_t MagHi = rsqrt_detail::searchRsqrtCut(Sem, C, /*Strict=*/true);
  APFloat XLo = rsqrt_detail::apfFromMag(Sem, MagLo);
  APFloat XHi = rsqrt_detail::apfFromMag(Sem, MagHi);

  IRBuilder<> B(&Cmp);
  Value *X = M->X;
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.rsq.x");

  bool Negate = FCmpInst::isUnordered(P);
  if (Negate)
    P = FCmpInst::getInversePredicate(P);

  auto isNegZero = [&]() -> Value * {
    unsigned W = Ty->isFloatTy() ? 32u : 64u;
    uint64_t SignMask = Ty->isFloatTy() ? 0x80000000ULL : 0x8000000000000000ULL;
    Value *Bits = B.CreateBitCast(X, B.getIntNTy(W), "asif.rsq.bits");
    return B.CreateICmpEQ(Bits, ConstantInt::get(B.getIntNTy(W), SignMask),
                          "asif.rsq.negzero");
  };
  auto isNotNegZero = [&]() -> Value * {
    unsigned W = Ty->isFloatTy() ? 32u : 64u;
    uint64_t SignMask = Ty->isFloatTy() ? 0x80000000ULL : 0x8000000000000000ULL;
    Value *Bits = B.CreateBitCast(X, B.getIntNTy(W), "asif.rsq.bits");
    return B.CreateICmpNE(Bits, ConstantInt::get(B.getIntNTy(W), SignMask),
                          "asif.rsq.notnegzero");
  };

  Value *Zero = ConstantFP::getZero(Ty);
  Value *VLo = ConstantFP::get(Ty, XLo);
  Value *VHi = ConstantFP::get(Ty, XHi);

  Value *Res = nullptr;
  switch (P) {
  case FCmpInst::FCMP_FALSE:
    Res = B.getFalse();
    break;
  case FCmpInst::FCMP_TRUE:
    Res = B.getTrue();
    break;
  case FCmpInst::FCMP_ORD:
    // g(x) is ordered iff x >= 0.0 (both +0.0 and -0.0 satisfy fcmp oge 0.0!).
    Res = B.CreateFCmpOGE(X, Zero, "asif.rsq.ord");
    break;
  case FCmpInst::FCMP_OLT:
    // g(x) < C iff (x >= XHi) || (x == -0.0)
    Res = B.CreateOr(B.CreateFCmpOGE(X, VHi, "asif.rsq.ge"), isNegZero(),
                     "asif.rsq.olt");
    break;
  case FCmpInst::FCMP_OLE:
    // g(x) <= C iff (x >= XLo) || (x == -0.0)
    Res = B.CreateOr(B.CreateFCmpOGE(X, VLo, "asif.rsq.ge"), isNegZero(),
                     "asif.rsq.ole");
    break;
  case FCmpInst::FCMP_OGT: {
    // g(x) > C iff (x >= 0.0 && x < XLo && bits(x) != -0.0)
    Value *InBand = B.CreateAnd(B.CreateFCmpOGE(X, Zero, "asif.rsq.ge0"),
                                B.CreateFCmpOLT(X, VLo, "asif.rsq.lt"));
    Res = B.CreateAnd(InBand, isNotNegZero(), "asif.rsq.ogt");
    break;
  }
  case FCmpInst::FCMP_OGE: {
    // g(x) >= C iff (x >= 0.0 && x < XHi && bits(x) != -0.0)
    Value *InBand = B.CreateAnd(B.CreateFCmpOGE(X, Zero, "asif.rsq.ge0"),
                                B.CreateFCmpOLT(X, VHi, "asif.rsq.lt"));
    Res = B.CreateAnd(InBand, isNotNegZero(), "asif.rsq.oge");
    break;
  }
  case FCmpInst::FCMP_OEQ: {
    // g(x) == C iff (XLo <= x < XHi) (empty if MagLo == MagHi)
    if (MagLo >= MagHi) {
      Res = B.getFalse();
    } else {
      Res = B.CreateAnd(B.CreateFCmpOGE(X, VLo, "asif.rsq.ge"),
                        B.CreateFCmpOLT(X, VHi, "asif.rsq.lt"), "asif.rsq.oeq");
    }
    break;
  }
  case FCmpInst::FCMP_ONE: {
    // g(x) != C iff (x >= 0.0) && !(XLo <= x < XHi)
    // Both +0.0 (+Inf != C) and -0.0 (-Inf != C) are TRUE!
    Value *Ord = B.CreateFCmpOGE(X, Zero, "asif.rsq.ge0");
    if (MagLo >= MagHi) {
      Res = Ord;
    } else {
      Value *OutBand = B.CreateOr(B.CreateFCmpOLT(X, VLo, "asif.rsq.lt"),
                                  B.CreateFCmpOGE(X, VHi, "asif.rsq.ge"));
      Res = B.CreateAnd(Ord, OutBand, "asif.rsq.one");
    }
    break;
  }
  default:
    return false;
  }

  if (Negate)
    Res = B.CreateNot(Res, "asif.rsq.not");

  Cmp.replaceAllUsesWith(Res);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Div);
  return true;
}

} // namespace asif

#endif
