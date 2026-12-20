// Exact elimination of `exp10f`/`pow10f`/`__exp10f`/`@llvm.exp10.f32`/`as_if_exp10f_cr`
// and `log10f`/`@llvm.log10.f32`/`as_if_log10f_cr` comparisons in ordinary IEEE-754
// binary32 LLVM IR (zero fast-math flags required!).
//
// Backed by `AsIf/Optimizations/Exp10Log10Compare.lean` (`SignedZeroPoleMonotone`
// handling BOTH `-0.0f` and `+0.0f` -> `-Inf` for `log10f`, `exp10f` finite underflow
// plateau `x <= -45.154499f -> +0.0f`, and the 130-digit `log10f` binary64 trap
// `0x0efeee7a -> 0xc1e99d23`) and our zero-extra-LUT pure-FP32 0-ULP kernels.
#ifndef AS_IF_LLVM_EXP10LOG10_H
#define AS_IF_LLVM_EXP10LOG10_H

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

namespace exp10log10_detail {

enum class Kind { Exp10, Log10 };

static constexpr uint32_t ZERO_ORD = tanherf_detail::ZERO_ORD;
static constexpr uint32_t MAX_ORD  = tanherf_detail::MAX_ORD;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::Exp10) ? as_if_exp10f_cr(x) : as_if_log10f_cr(x);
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

static inline Value *emitNonnegInterval(IRBuilder<> &B, Value *X,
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

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());

  if (K == Kind::Exp10) {
    if (P == FCmpInst::FCMP_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    auto SC = searchUpper(Kind::Exp10, 0u, MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Exp10, 0u, MAX_ORD, C, /*Strict=*/false);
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
    // SignedZeroPoleMonotone `log10f` on [ZERO_ORD, MAX_ORD] = [±0.0f, +Inf]:
    //   log10f(±0.0f) = -Inf, log10f(+Inf) = +Inf, log10f(x < 0) = NaN.
    if (P == FCmpInst::FCMP_ORD)
      return emitNonnegInterval(B, X, ZERO_ORD, MAX_ORD);
    auto SC = searchUpper(Kind::Log10, ZERO_ORD, MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Log10, ZERO_ORD, MAX_ORD, C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? emitNonnegInterval(B, X, ZERO_ORD, *SC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? emitNonnegInterval(B, X, ZERO_ORD, *IC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC)
        return emitNonnegInterval(B, X, ZERO_ORD, MAX_ORD);
      if (*IC >= MAX_ORD)
        return ConstantInt::getFalse(B.getContext());
      return emitNonnegInterval(B, X, *IC + 1u, MAX_ORD);
    case FCmpInst::FCMP_OGE:
      if (!SC)
        return emitNonnegInterval(B, X, ZERO_ORD, MAX_ORD);
      if (*SC >= MAX_ORD)
        return ConstantInt::getFalse(B.getContext());
      return emitNonnegInterval(B, X, *SC + 1u, MAX_ORD);
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : ZERO_ORD;
      return emitNonnegInterval(B, X, Lo, *IC);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? emitNonnegInterval(B, X, ZERO_ORD, *SC) : nullptr;
      Value *Right = (!IC)
                         ? emitNonnegInterval(B, X, ZERO_ORD, MAX_ORD)
                         : (*IC < MAX_ORD
                                ? emitNonnegInterval(B, X, *IC + 1u, MAX_ORD)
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

static inline bool matchExp10Log10Call(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  if (Name == "exp10f" || Name == "pow10f" || Name == "__exp10f" ||
      Name == "llvm.exp10.f32" || Name == "as_if_exp10f_cr") {
    if (Name != "as_if_exp10f_cr" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Exp10;
    X = CI->getArgOperand(0);
    return true;
  }
  if (Name == "log10f" || Name == "llvm.log10.f32" || Name == "as_if_log10f_cr") {
    if (Name != "as_if_log10f_cr" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Log10;
    X = CI->getArgOperand(0);
    return true;
  }
  return false;
}

} // namespace exp10log10_detail

struct Exp10Log10Pass : PassInfoMixin<Exp10Log10Pass> {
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
      exp10log10_detail::Kind K = exp10log10_detail::Kind::Exp10;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (exp10log10_detail::matchExp10Log10Call(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (exp10log10_detail::matchExp10Log10Call(FC->getOperand(1), CI, X, K)) {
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
      Value *Rep = exp10log10_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_EXP10LOG10_H
