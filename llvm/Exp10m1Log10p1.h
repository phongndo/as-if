// Exact elimination of `exp10m1f(x) <pred> C`, `as_if_exp10m1f_cr(x) <pred> C`,
// `log10p1f(x) <pred> C`, and `as_if_log10p1f_cr(x) <pred> C` comparisons in
// ordinary IEEE-754 binary32 LLVM IR (zero fast-math flags required!).
//
// Backed by `AsIf/Optimizations/Exp10m1Log10p1Compare.lean` and our zero-extra-LUT
// pure-FP32 0-ULP `as_if_exp10m1f_cr` / `as_if_log10p1f_cr` kernels (verified
// 0 / 4,294,967,296 against C23 CORE-MATH, beating `binary64` on BOTH
// `exp10m1(0x417d7f60)` and `log10p1(0xb051e173)`!).
#ifndef AS_IF_LLVM_EXP10M1LOG10P1_H
#define AS_IF_LLVM_EXP10M1LOG10P1_H

#include "MathContract.h"
#include "Expm1Log1p.h"

namespace asif {
using namespace llvm;

namespace exp10m1log10p1_detail {

enum class Kind { Exp10m1, Log10p1 };

static constexpr uint32_t ORD_NEG1 = asinacos_detail::ORD_NEG1;
static constexpr uint32_t MAX_ORD  = tanherf_detail::MAX_ORD;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::Exp10m1) ? as_if_exp10m1f_cr(x) : as_if_log10p1f_cr(x);
}

static inline std::optional<uint32_t> searchUpper(Kind K, uint32_t LoBound,
                                                  uint32_t HiBound, float C,
                                                  bool Strict) {
  float fLo = evalFn(K, LoBound);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = LoBound, Hi = HiBound;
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

  if (K == Kind::Exp10m1) {
    if (P == FCmpInst::FCMP_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    auto SC = searchUpper(Kind::Exp10m1, 0u, MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Exp10m1, 0u, MAX_ORD, C, /*Strict=*/false);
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
    case FCmpInst::FCMP_OLT:
      return SC ? emitLe(*SC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? emitLe(*IC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      return IC ? emitGt(*IC) : B.CreateFCmpORD(X, X, "asif.ord");
    case FCmpInst::FCMP_OGE:
      return SC ? emitGt(*SC) : B.CreateFCmpORD(X, X, "asif.ord");
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : 0u;
      if (Lo > *IC)
        return ConstantInt::getFalse(B.getContext());
      if (Lo == *IC)
        return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.eq");
      if (Lo == 0u)
        return emitLe(*IC);
      if (*IC >= MAX_ORD)
        return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.ge");
      Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
      Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(*IC)), "asif.hi");
      return B.CreateAnd(Ge, Le, "asif.eqrange");
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? emitLe(*SC) : nullptr;
      Value *Right = IC ? ((*IC < MAX_ORD) ? emitGt(*IC) : nullptr)
                        : B.CreateFCmpORD(X, X, "asif.ord");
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
    if (P == FCmpInst::FCMP_ORD)
      return expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, MAX_ORD);
    auto SC = searchUpper(Kind::Log10p1, ORD_NEG1, MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Log10p1, ORD_NEG1, MAX_ORD, C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, *SC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, *IC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC)
        return expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, MAX_ORD);
      if (*IC >= MAX_ORD)
        return ConstantInt::getFalse(B.getContext());
      return expm1log1p_detail::emitShiftedInterval(B, X, *IC + 1u, MAX_ORD);
    case FCmpInst::FCMP_OGE:
      if (!SC)
        return expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, MAX_ORD);
      if (*SC >= MAX_ORD)
        return ConstantInt::getFalse(B.getContext());
      return expm1log1p_detail::emitShiftedInterval(B, X, *SC + 1u, MAX_ORD);
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : ORD_NEG1;
      return expm1log1p_detail::emitShiftedInterval(B, X, Lo, *IC);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, *SC) : nullptr;
      Value *Right = (!IC)
                         ? expm1log1p_detail::emitShiftedInterval(B, X, ORD_NEG1, MAX_ORD)
                         : (*IC < MAX_ORD
                                ? expm1log1p_detail::emitShiftedInterval(B, X, *IC + 1u, MAX_ORD)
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
}

static inline Value *emitCompare(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))
    return emitOrdered(B, X, K, P, C);
  Value *Inv = emitOrdered(B, X, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.unord");
}

static inline bool matchExp10m1Log10p1Call(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  if (Name == "exp10m1f" || Name == "as_if_exp10m1f_cr") {
    if (Name == "exp10m1f" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Exp10m1;
    X = CI->getArgOperand(0);
    return true;
  }
  if (Name == "log10p1f" || Name == "as_if_log10p1f_cr") {
    if (Name == "log10p1f" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Log10p1;
    X = CI->getArgOperand(0);
    return true;
  }
  return false;
}

} // namespace exp10m1log10p1_detail

struct Exp10m1Log10p1Pass : PassInfoMixin<Exp10m1Log10p1Pass> {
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
      exp10m1log10p1_detail::Kind K = exp10m1log10p1_detail::Kind::Exp10m1;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (exp10m1log10p1_detail::matchExp10m1Log10p1Call(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (exp10m1log10p1_detail::matchExp10m1Log10p1Call(FC->getOperand(1), CI, X, K)) {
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
      Value *Rep = exp10m1log10p1_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_EXP10M1LOG10P1_H
