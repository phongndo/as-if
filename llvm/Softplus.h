// Exact elimination of `softplusf(x) <pred> C`, `logsigmoidf(x) <pred> C`, and their
// `as_if_*_cr` counterparts in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/SoftplusCompare.lean` and our zero-extra-LUT pure-FP32
// 0-ULP `as_if_softplusf_cr` / `as_if_logsigmoidf_cr` kernels (`kernels/x86_64/math_core_cr.h`),
// beating `binary64` on `softplus(0x39ea41d0)` and `logsigmoid(0xb9ea41d0)`!
#ifndef AS_IF_LLVM_SOFTPLUS_H
#define AS_IF_LLVM_SOFTPLUS_H

#include "MathContract.h"
#include "TanhErf.h"

namespace asif {
using namespace llvm;

namespace softplus_detail {

enum class Kind { Softplus, LogSigmoid };

static constexpr uint32_t MAX_ORD = tanherf_detail::MAX_ORD;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::Softplus) ? as_if_softplusf_cr(x) : as_if_logsigmoidf_cr(x);
}

static inline std::optional<uint32_t> searchUpper(Kind K, float C, bool Strict) {
  float fLo = evalFn(K, 0u);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = 0u, Hi = MAX_ORD;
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

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)
    return B.CreateFCmpORD(X, X, "asif.ord");

  auto SC = searchUpper(K, C, /*Strict=*/true);
  auto IC = searchUpper(K, C, /*Strict=*/false);
  auto emitLe = [&](uint32_t KOrd) -> Value * {
    if (KOrd >= MAX_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    return B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.le");
  };
  auto emitGt = [&](uint32_t KOrd) -> Value * {
    if (KOrd >= MAX_ORD)
      return ConstantInt::getFalse(B.getContext());
    return B.CreateFCmpOGT(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.gt");
  };

  switch (P) {
  case FCmpInst::FCMP_OLT: return SC ? emitLe(*SC) : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OLE: return IC ? emitLe(*IC) : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OGT: return IC ? emitGt(*IC) : B.CreateFCmpORD(X, X, "asif.ord");
  case FCmpInst::FCMP_OGE: return SC ? emitGt(*SC) : B.CreateFCmpORD(X, X, "asif.ord");
  case FCmpInst::FCMP_OEQ: {
    if (!IC) return ConstantInt::getFalse(B.getContext());
    uint32_t Lo = SC ? (*SC + 1u) : 0u;
    if (Lo > *IC) return ConstantInt::getFalse(B.getContext());
    if (Lo == *IC)
      return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.eq");
    if (Lo == 0u) return emitLe(*IC);
    if (*IC >= MAX_ORD)
      return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.ge");
    Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
    Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(*IC)), "asif.hi");
    return B.CreateAnd(Ge, Le, "asif.eqrange");
  }
  case FCmpInst::FCMP_ONE: {
    Value *Left  = SC ? emitLe(*SC) : nullptr;
    Value *Right = IC ? ((*IC < MAX_ORD) ? emitGt(*IC) : nullptr)
                      : B.CreateFCmpORD(X, X, "asif.ord");
    if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
    if (!Left)  return Right;
    if (!Right) return Left;
    return B.CreateOr(Left, Right, "asif.one");
  }
  default: llvm_unreachable("expected ordered predicate");
  }
}

static inline Value *emitCompare(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, X, K, P, C);
  Value *Inv = emitOrdered(B, X, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.unord");
}

static inline bool matchSoftplusCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "softplusf" || Name == "as_if_softplusf_cr") {
    if (Name == "softplusf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::Softplus; X = CI->getArgOperand(0); return true;
  }
  if (Name == "logsigmoidf" || Name == "as_if_logsigmoidf_cr") {
    if (Name == "logsigmoidf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::LogSigmoid; X = CI->getArgOperand(0); return true;
  }
  return false;
}

} // namespace softplus_detail

struct SoftplusPass : PassInfoMixin<SoftplusPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    SmallVector<FCmpInst *, 8> Work;
    for (BasicBlock &BB : F)
      for (Instruction &I : BB)
        if (auto *FC = dyn_cast<FCmpInst>(&I))
          Work.push_back(FC);

    bool Changed = false;
    for (FCmpInst *FC : Work) {
      if (FC->getFastMathFlags().any()) continue;
      if (!FC->getOperand(0)->getType()->isFloatTy()) continue;

      CallInst *CI = nullptr;
      Value *X = nullptr;
      softplus_detail::Kind K = softplus_detail::Kind::Softplus;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (softplus_detail::matchSoftplusCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (softplus_detail::matchSoftplusCall(FC->getOperand(1), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = softplus_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_SOFTPLUS_H
