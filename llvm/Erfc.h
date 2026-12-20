// Exact elimination of `erfcf`/`@llvm.erfc.f32`/`as_if_erfcf_cr` comparisons
// in ordinary IEEE-754 binary32 LLVM IR (zero fast-math flags required!).
//
// Backed by `AsIf/Optimizations/ErfcCompare.lean` (`AntitoneTotal`:
// antitone total function on `[-Inf, +Inf]` with finite upper plateau `2.0f`
// for `x <= -3.96f`, finite lower underflow plateau `+0.0f` for `x >= 10.055f`,
// and the 150-digit `binary64` double-rounding trap `0xb76c9f62 -> 0x3f800085`).
#ifndef AS_IF_LLVM_ERFC_H
#define AS_IF_LLVM_ERFC_H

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

namespace erfc_detail {

static constexpr uint32_t MAX_ORD = tanherf_detail::MAX_ORD; // +Inf

static inline float evalErfc(uint32_t ord) {
  return as_if_erfcf_cr(asif_mc_u2f(tanherf_detail::ordToBits(ord)));
}

// Antitone: as `ord` increases from 0 (-Inf) to MAX_ORD (+Inf),
// `erfcf(ord)` decreases from 2.0f to +0.0f.
// Find the SMALLEST `ord` in [0, MAX_ORD] such that `erfcf(ord) < C` (Strict)
// or `erfcf(ord) <= C` (!Strict).
static inline std::optional<uint32_t> searchFirstBelow(float C, bool Strict) {
  float fHi = evalErfc(MAX_ORD); // +0.0f
  if (Strict ? !(fHi < C) : !(fHi <= C))
    return std::nullopt;
  uint32_t Lo = 0u, Hi = MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo) >> 1);
    float fm = evalErfc(Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Hi = Mid;
    else
      Lo = Mid + 1u;
  }
  return Lo;
}

static inline Value *emitGe(IRBuilder<> &B, Value *X, uint32_t KOrd) {
  if (KOrd == 0u)
    return B.CreateFCmpORD(X, X, "asif.ord");
  return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.ge");
}

static inline Value *emitLt(IRBuilder<> &B, Value *X, uint32_t KOrd) {
  if (KOrd == 0u)
    return ConstantInt::getFalse(B.getContext());
  return B.CreateFCmpOLT(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.lt");
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *X,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)
    return B.CreateFCmpORD(X, X, "asif.ord");

  // FirstLt = smallest ord with erfc(ord) < C   (so erfc(x) < C  <=> ord(x) >= FirstLt)
  // FirstLe = smallest ord with erfc(ord) <= C  (so erfc(x) <= C <=> ord(x) >= FirstLe)
  // Notice FirstLe <= FirstLt whenever both exist!
  auto FirstLt = searchFirstBelow(C, /*Strict=*/true);
  auto FirstLe = searchFirstBelow(C, /*Strict=*/false);

  switch (P) {
  case FCmpInst::FCMP_OLT:
    return FirstLt ? emitGe(B, X, *FirstLt) : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OLE:
    return FirstLe ? emitGe(B, X, *FirstLe) : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OGT:
    return FirstLe ? emitLt(B, X, *FirstLe) : B.CreateFCmpORD(X, X, "asif.ord");
  case FCmpInst::FCMP_OGE:
    return FirstLt ? emitLt(B, X, *FirstLt) : B.CreateFCmpORD(X, X, "asif.ord");
  case FCmpInst::FCMP_OEQ: {
    // erfc(x) == C <=> FirstLe <= ord(x) < FirstLt (or <= MAX_ORD if !FirstLt)
    if (!FirstLe)
      return ConstantInt::getFalse(B.getContext());
    uint32_t Lo = *FirstLe;
    uint32_t Hi = FirstLt ? (*FirstLt - 1u) : MAX_ORD;
    if (FirstLt && *FirstLt == 0u)
      return ConstantInt::getFalse(B.getContext());
    if (Lo > Hi)
      return ConstantInt::getFalse(B.getContext());
    if (Lo == Hi)
      return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.eq");
    if (Lo == 0u && Hi >= MAX_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    if (Lo == 0u)
      return B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Hi)), "asif.le");
    if (Hi >= MAX_ORD)
      return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.ge");
    Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
    Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Hi)), "asif.hi");
    return B.CreateAnd(Ge, Le, "asif.eqrange");
  }
  case FCmpInst::FCMP_ONE: {
    // erfc(x) != C (ordered) <=> (ord(x) < FirstLe) || (ord(x) >= FirstLt)
    Value *Left = FirstLe ? ((*FirstLe > 0u) ? emitLt(B, X, *FirstLe) : nullptr)
                          : B.CreateFCmpORD(X, X, "asif.ord");
    Value *Right = FirstLt ? emitGe(B, X, *FirstLt) : nullptr;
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

static inline bool matchErfcCall(Value *V, CallInst *&CI, Value *&X) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  if (Name == "erfcf" || Name == "llvm.erfc.f32" || Name == "as_if_erfcf_cr") {
    if (Name != "as_if_erfcf_cr" && !CI->doesNotAccessMemory())
      return false;
    X = CI->getArgOperand(0);
    return true;
  }
  return false;
}

} // namespace erfc_detail

struct ErfcPass : PassInfoMixin<ErfcPass> {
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

      if (erfc_detail::matchErfcCall(FC->getOperand(0), CI, X)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (erfc_detail::matchErfcCall(FC->getOperand(1), CI, X)) {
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
      Value *Rep = erfc_detail::emitCompare(B, X, P, C);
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

#endif // AS_IF_LLVM_ERFC_H
