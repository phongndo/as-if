// Exact elimination of `atanf(x) <pred> C`, `@llvm.atan.f32(x) <pred> C`, and
// `as_if_atanf_cr(x) <pred> C` comparisons in ordinary IEEE-754 binary32 LLVM IR
// (no fast-math flags required!).
//
// Uses our CEGIS-synthesized 0-ULP pure-FP32 `as_if_atanf_cr` kernel
// (`kernels/x86_64/math_core_cr.h`, exhaustively verified 0 / 2^32) as the
// compile-time monotone oracle — zero host libm dependence, exact handling of
// finite ±pi/2 saturation plateaus (`atanf(x) == +pi/2 (0x3fc90fdb)` iff
// `x >= 0x4c700518`, `atanf(x) == -pi/2 (0xbfc90fdb)` iff `x <= 0xcc700518`),
// signed zeros, ±Inf, and NaN!
#ifndef AS_IF_LLVM_ATAN_H
#define AS_IF_LLVM_ATAN_H

#include "MathContract.h"
#include "TanhErf.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <optional>

namespace asif {
using namespace llvm;

namespace atan_detail {

static inline float evalAtan(uint32_t ord) {
  return as_if_atanf_cr(asif_mc_u2f(tanherf_detail::ordToBits(ord)));
}

static inline std::optional<uint32_t> searchUpperOrd(float C, bool Strict) {
  float f0 = evalAtan(0);
  if (Strict ? !(f0 < C) : !(f0 <= C))
    return std::nullopt;
  uint32_t Lo = 0, Hi = tanherf_detail::MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalAtan(Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

struct Match {
  CallInst *Call;
  Value *X;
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
  if (Name == "atanf" || Name == "llvm.atan.f32" ||
      Name == "as_if_atanf_cr" || Name == "atanf_cr")
    return Match{CI, CI->getArgOperand(0)};
  return std::nullopt;
}

} // namespace atan_detail

static inline bool rewriteAtan(FCmpInst *Cmp) {
  if (Cmp->getFastMathFlags().any())
    return false;
  FCmpInst::Predicate P = Cmp->getPredicate();
  Value *L = Cmp->getOperand(0), *R = Cmp->getOperand(1);
  auto M = atan_detail::matchCall(L);
  auto *CFP = dyn_cast<ConstantFP>(R);
  if (!M || !CFP) {
    M = atan_detail::matchCall(R);
    CFP = dyn_cast<ConstantFP>(L);
    if (!M || !CFP)
      return false;
    P = FCmpInst::getSwappedPredicate(P);
  }
  const APFloat &AP = CFP->getValueAPF();
  if (AP.isNaN())
    return false;
  float C = AP.convertToFloat();
  auto StrictOrd = atan_detail::searchUpperOrd(C, /*Strict=*/true);
  auto InclOrd = atan_detail::searchUpperOrd(C, /*Strict=*/false);
  IRBuilder<> B(Cmp);
  Value *Repl = tanherf_detail::emitCut(B, M->X, P, StrictOrd, InclOrd);
  Cmp->replaceAllUsesWith(Repl);
  Cmp->eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Call);
  return true;
}

static inline bool foldAtan(FCmpInst &Cmp) {
  return rewriteAtan(&Cmp);
}

} // namespace asif

#endif // AS_IF_LLVM_ATAN_H
