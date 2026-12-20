// Exact elimination of `acoshf`/`@llvm.acosh.f32`/`as_if_acoshf_cr` comparisons
// in ordinary IEEE-754 binary32 LLVM IR (zero fast-math flags required!).
//
// Backed by `AsIf/Optimizations/AcoshCompare.lean` (`LowerDomainMonotone`:
// domain `[1.0f, +Inf]`, `acoshf(1.0f) == +0.0f`, `acoshf(+Inf) == +Inf`,
// `acoshf(x < 1.0f) == NaN`, and BOTH 150-digit `binary64` double-rounding traps
// `0x655890d3` and `0x6eb1a8ec`).
#ifndef AS_IF_LLVM_ACOSH_H
#define AS_IF_LLVM_ACOSH_H

#include "MathContract.h"
#include "AsinAcos.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <optional>

namespace asif {
using namespace llvm;

namespace acosh_detail {

static constexpr uint32_t ONE_ORD = tanherf_detail::ZERO_ORD + 0x3f800000u; // 1.0f
static constexpr uint32_t MAX_ORD = tanherf_detail::MAX_ORD;               // +Inf

static inline float evalAcosh(uint32_t ord) {
  return as_if_acoshf_cr(asif_mc_u2f(tanherf_detail::ordToBits(ord)));
}

static inline std::optional<uint32_t> searchUpper(uint32_t LoBound,
                                                  uint32_t HiBound, float C,
                                                  bool Strict) {
  float fLo = evalAcosh(LoBound);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = LoBound, Hi = HiBound;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalAcosh(Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

static inline Value *emitDomainInterval(IRBuilder<> &B, Value *X,
                                        uint32_t Lo, uint32_t Hi) {
  if (Lo > Hi)
    return ConstantInt::getFalse(B.getContext());
  if (Lo == Hi)
    return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.eq");
  if (Hi >= MAX_ORD)
    return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.ge");
  Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
  Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Hi)), "asif.hi");
  return B.CreateAnd(Ge, Le, "asif.range");
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *X,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)
    return emitDomainInterval(B, X, ONE_ORD, MAX_ORD);

  auto SC = searchUpper(ONE_ORD, MAX_ORD, C, /*Strict=*/true);
  auto IC = searchUpper(ONE_ORD, MAX_ORD, C, /*Strict=*/false);

  switch (P) {
  case FCmpInst::FCMP_OLT:
    return SC ? emitDomainInterval(B, X, ONE_ORD, *SC)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OLE:
    return IC ? emitDomainInterval(B, X, ONE_ORD, *IC)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OGT:
    if (!IC)
      return emitDomainInterval(B, X, ONE_ORD, MAX_ORD);
    if (*IC >= MAX_ORD)
      return ConstantInt::getFalse(B.getContext());
    return emitDomainInterval(B, X, *IC + 1u, MAX_ORD);
  case FCmpInst::FCMP_OGE:
    if (!SC)
      return emitDomainInterval(B, X, ONE_ORD, MAX_ORD);
    if (*SC >= MAX_ORD)
      return ConstantInt::getFalse(B.getContext());
    return emitDomainInterval(B, X, *SC + 1u, MAX_ORD);
  case FCmpInst::FCMP_OEQ: {
    if (!IC)
      return ConstantInt::getFalse(B.getContext());
    uint32_t Lo = SC ? (*SC + 1u) : ONE_ORD;
    return emitDomainInterval(B, X, Lo, *IC);
  }
  case FCmpInst::FCMP_ONE: {
    Value *Left = SC ? emitDomainInterval(B, X, ONE_ORD, *SC) : nullptr;
    Value *Right = (!IC)
                       ? emitDomainInterval(B, X, ONE_ORD, MAX_ORD)
                       : (*IC < MAX_ORD
                              ? emitDomainInterval(B, X, *IC + 1u, MAX_ORD)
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
}

static inline Value *emitCompare(IRBuilder<> &B, Value *X,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))
    return emitOrdered(B, X, P, C);
  Value *Inv = emitOrdered(B, X, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.unord");
}

static inline bool matchAcoshCall(Value *V, CallInst *&CI, Value *&X) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  if (Name == "acoshf" || Name == "llvm.acosh.f32" || Name == "as_if_acoshf_cr") {
    if (Name != "as_if_acoshf_cr" && !CI->doesNotAccessMemory())
      return false;
    X = CI->getArgOperand(0);
    return true;
  }
  return false;
}

} // namespace acosh_detail

struct AcoshPass : PassInfoMixin<AcoshPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    SmallVector<FCmpInst *, 8> Work;
    for (BasicBlock &BB : F)
      for (Instruction &I : BB)
        if (auto *FC = dyn_cast<FCmpInst>(&I))
          Work.push_back(FC);

    bool Changed = false;
    for (FCmpInst *FC : Work) {
      if (FC->getFastMathFlags().any())
        continue;
      if (!FC->getOperand(0)->getType()->isFloatTy())
        continue;

      CallInst *CI = nullptr;
      Value *X = nullptr;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (acosh_detail::matchAcoshCall(FC->getOperand(0), CI, X)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (acosh_detail::matchAcoshCall(FC->getOperand(1), CI, X)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP)
        continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN())
        continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = acosh_detail::emitCompare(B, X, P, C);
      FC->replaceAllUsesWith(Rep);
      FC->eraseFromParent();
      if (CI->use_empty() && isInstructionTriviallyDead(CI))
        CI->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

} // namespace asif

#endif // AS_IF_LLVM_ACOSH_H
