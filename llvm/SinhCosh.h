// Exact elimination of `sinhf(x) <pred> C`, `@llvm.sinh.f32(x) <pred> C`,
// `as_if_sinhf_cr(x) <pred> C`, `coshf(x) <pred> C`, `@llvm.cosh.f32(x) <pred> C`,
// and `as_if_coshf_cr(x) <pred> C` comparisons in ordinary IEEE-754 binary32 LLVM IR
// (no fast-math flags required!).
//
// Backed by `AsIf/Optimizations/SinhCoshCompare.lean`:
//   - `sinhf`: total monotone on [-Inf, +Inf] with finite ±Inf overflow saturation
//     at `|x| >= 0x42b2d4fd` (exact preimage via `tanherf_detail::emitCut`).
//   - `coshf`: **Symmetric Even-Unimodal (`EvenMonotone`)** — `coshf(-x) = coshf(x)`
//     monotonically increasing in `|x| in [0, +Inf]`, reducing EVERY ordered/unordered
//     comparison to `llvm.fabs.f32(x)` vs exact cut(s), handling the 1.9B-float
//     `coshf(x) == 1.0f` plateau (`|x| <= 0x39b504f3`), finite `+Inf` overflow
//     plateau (`|x| >= 0x42b2d4fd`), signed zeros, ±Inf, and NaN!
#ifndef AS_IF_LLVM_SINHCOSH_H
#define AS_IF_LLVM_SINHCOSH_H

#include "MathContract.h"
#include "TanhErf.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <optional>

namespace asif {
using namespace llvm;

namespace sinhcosh_detail {

enum class Kind { Sinh, Cosh };

static constexpr uint32_t MAX_MAG_BITS = 0x7F800000u; // +Inf

static inline float evalSinh(uint32_t ord) {
  return as_if_sinhf_cr(asif_mc_u2f(tanherf_detail::ordToBits(ord)));
}

static inline std::optional<uint32_t> searchSinhUpper(float C, bool Strict) {
  float f0 = evalSinh(0);
  if (Strict ? !(f0 < C) : !(f0 <= C))
    return std::nullopt;
  uint32_t Lo = 0, Hi = tanherf_detail::MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalSinh(Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

// For even unimodal `coshf` on non-negative magnitude bits `mag in [0, 0x7f800000]`:
// largest `mag` such that coshf(mag) < C (Strict) or <= C (!Strict).
static inline std::optional<uint32_t> searchCoshUpperMag(float C, bool Strict) {
  float f0 = as_if_coshf_cr(0.0f); // 1.0f
  if (Strict ? !(f0 < C) : !(f0 <= C))
    return std::nullopt;
  uint32_t Lo = 0u, Hi = MAX_MAG_BITS;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = as_if_coshf_cr(asif_mc_u2f(Mid));
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

static inline APFloat apfFromMagBits(uint32_t mag) {
  return APFloat(APFloat::IEEEsingle(), APInt(32, mag));
}

// Emit exact ordered/unordered comparison on `|X|` for even-unimodal `coshf(X) <P> C`.
static inline Value *emitCoshCut(IRBuilder<> &B, Value *X,
                                 FCmpInst::Predicate P,
                                 std::optional<uint32_t> StrictMag,
                                 std::optional<uint32_t> InclMag) {
  Type *Ty = X->getType();
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  bool Negate = FCmpInst::isUnordered(P);
  FCmpInst::Predicate OP = Negate ? FCmpInst::getInversePredicate(P) : P;

  Value *AbsX = nullptr;
  auto getAbs = [&]() -> Value * {
    if (!AbsX)
      AbsX = B.CreateUnaryIntrinsic(Intrinsic::fabs, X, nullptr, "asif.abs");
    return AbsX;
  };
  auto isOrd = [&]() -> Value * {
    return B.CreateFCmpORD(X, ConstantFP::getZero(Ty), "asif.ord");
  };
  auto le = [&](std::optional<uint32_t> K) -> Value * {
    if (!K)
      return ConstantInt::getFalse(B.getContext());
    if (*K == MAX_MAG_BITS)
      return isOrd();
    return B.CreateFCmpOLE(getAbs(), ConstantFP::get(Ty, apfFromMagBits(*K)),
                           "asif.le");
  };
  auto gt = [&](std::optional<uint32_t> K) -> Value * {
    if (!K)
      return isOrd();
    if (*K == MAX_MAG_BITS)
      return ConstantInt::getFalse(B.getContext());
    return B.CreateFCmpOGT(getAbs(), ConstantFP::get(Ty, apfFromMagBits(*K)),
                           "asif.gt");
  };

  Value *V = nullptr;
  switch (OP) {
  case FCmpInst::FCMP_FALSE:
    V = ConstantInt::getFalse(B.getContext());
    break;
  case FCmpInst::FCMP_TRUE:
    V = ConstantInt::getTrue(B.getContext());
    break;
  case FCmpInst::FCMP_ORD:
    V = isOrd();
    break;
  case FCmpInst::FCMP_OLT:
    V = le(StrictMag);
    break;
  case FCmpInst::FCMP_OLE:
    V = le(InclMag);
    break;
  case FCmpInst::FCMP_OGT:
    V = gt(InclMag);
    break;
  case FCmpInst::FCMP_OGE:
    V = gt(StrictMag);
    break;
  case FCmpInst::FCMP_OEQ: {
    if (!InclMag)
      V = ConstantInt::getFalse(B.getContext());
    else if (!StrictMag)
      V = le(InclMag);
    else if (*StrictMag == *InclMag)
      V = ConstantInt::getFalse(B.getContext());
    else if (*StrictMag + 1u == *InclMag)
      V = B.CreateFCmpOEQ(getAbs(),
                          ConstantFP::get(Ty, apfFromMagBits(*InclMag)),
                          "asif.eq");
    else
      V = B.CreateAnd(gt(StrictMag), le(InclMag), "asif.eq");
    break;
  }
  case FCmpInst::FCMP_ONE:
    V = B.CreateOr(le(StrictMag), gt(InclMag), "asif.ne");
    break;
  default:
    llvm_unreachable("expected ordered predicate");
  }
  return Negate ? B.CreateNot(V, "asif.not") : V;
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
  if (Name == "sinhf" || Name == "llvm.sinh.f32" ||
      Name == "as_if_sinhf_cr" || Name == "sinhf_cr")
    return Match{CI, CI->getArgOperand(0), Kind::Sinh};
  if (Name == "coshf" || Name == "llvm.cosh.f32" ||
      Name == "as_if_coshf_cr" || Name == "coshf_cr")
    return Match{CI, CI->getArgOperand(0), Kind::Cosh};
  return std::nullopt;
}

} // namespace sinhcosh_detail

static inline bool rewriteSinhCosh(FCmpInst *Cmp) {
  if (Cmp->getFastMathFlags().any())
    return false;
  FCmpInst::Predicate P = Cmp->getPredicate();
  Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
  auto M = sinhcosh_detail::matchCall(L);
  auto *CFP = dyn_cast<ConstantFP>(R);
  if (!M || !CFP) {
    M = sinhcosh_detail::matchCall(R);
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
  Value *Repl = nullptr;
  if (M->K == sinhcosh_detail::Kind::Sinh) {
    auto StrictOrd = sinhcosh_detail::searchSinhUpper(C, /*Strict=*/true);
    auto InclOrd = sinhcosh_detail::searchSinhUpper(C, /*Strict=*/false);
    Repl = tanherf_detail::emitCut(B, M->X, P, StrictOrd, InclOrd);
  } else {
    auto StrictMag = sinhcosh_detail::searchCoshUpperMag(C, /*Strict=*/true);
    auto InclMag = sinhcosh_detail::searchCoshUpperMag(C, /*Strict=*/false);
    Repl = sinhcosh_detail::emitCoshCut(B, M->X, P, StrictMag, InclMag);
  }
  Cmp->replaceAllUsesWith(Repl);
  Cmp->eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Call);
  return true;
}

static inline bool foldSinhCosh(FCmpInst &Cmp) {
  return rewriteSinhCosh(&Cmp);
}

} // namespace asif

#endif // AS_IF_LLVM_SINHCOSH_H
