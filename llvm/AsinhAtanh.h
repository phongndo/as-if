// Rewrite `asinhf(x) <pred> C` and `atanhf(x) <pred> C` to comparisons of x. Also matches
// `as_if_{asinh,atanh}f_cr`.
// Applies only under the as-if-math contract. See MathContract.h.
// Cuts are searched at compile time with the scalar
// as_if_{asinh,atanh}f_cr (kernels/x86_64/math_core_cr.h).
// Order lemmas: AsIf/Optimizations/AsinhAtanhCompare.lean.
// They take the function values as given.
// asinh increases on all of [-Inf, +Inf] without finite overflow. atanh increases on
// [-1, 1] with poles at the ends and returns NaN outside.
#ifndef AS_IF_LLVM_ASINHATANH_H
#define AS_IF_LLVM_ASINHATANH_H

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

namespace asinhatanh_detail {

enum class Kind { Asinh, Atanh };

static constexpr uint32_t ORD_NEG1 = asinacos_detail::ORD_NEG1;
static constexpr uint32_t ORD_POS1 = asinacos_detail::ORD_POS1;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::Asinh) ? as_if_asinhf_cr(x) : as_if_atanhf_cr(x);
}

// Binary search over [LoBound, HiBound] for largest `ord` with f(ord) < C (Strict) or <= C.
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

  if (K == Kind::Asinh) {
    // Total monotone on [0, MAX_ORD] = [-Inf, +Inf] (exact match with TanhErf/Atan).
    if (P == FCmpInst::FCMP_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    auto SC = searchUpper(Kind::Asinh, 0u, tanherf_detail::MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Asinh, 0u, tanherf_detail::MAX_ORD, C, /*Strict=*/false);
    auto emitLe = [&](uint32_t KOrd) -> Value * {
      if (KOrd >= tanherf_detail::MAX_ORD)
        return B.CreateFCmpORD(X, X, "asif.ord");
      return B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.le");
    };
    auto emitGt = [&](uint32_t KOrd) -> Value * {
      if (KOrd >= tanherf_detail::MAX_ORD)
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
      Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
      Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(*IC)), "asif.hi");
      return B.CreateAnd(Ge, Le, "asif.eqrange");
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? emitLe(*SC) : nullptr;
      Value *Right = IC ? ((*IC < tanherf_detail::MAX_ORD) ? emitGt(*IC) : nullptr)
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
    // Surjective PoleDomainMonotone `atanhf` on [ORD_NEG1, ORD_POS1] = [-1.0f, +1.0f]:
    //   atanhf(-1.0f) = -Inf, atanhf(+1.0f) = +Inf, atanhf(|x| > 1.0f) = NaN.
    if (P == FCmpInst::FCMP_ORD)
      return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
    auto SC = searchUpper(Kind::Atanh, ORD_NEG1, ORD_POS1, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::Atanh, ORD_NEG1, ORD_POS1, C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *SC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *IC)
                : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC)
        return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*IC >= ORD_POS1)
        return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, *IC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OGE:
      if (!SC)
        return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*SC >= ORD_POS1)
        return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, *SC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OEQ: {
      if (!IC)
        return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : ORD_NEG1;
      return asinacos_detail::emitClosedInterval(B, X, Lo, *IC);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left = SC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *SC) : nullptr;
      Value *Right = (!IC)
                         ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1)
                         : (*IC < ORD_POS1
                                ? asinacos_detail::emitClosedInterval(B, X, *IC + 1u, ORD_POS1)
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

static inline bool matchAsinhAtanhCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return false;
  StringRef Name = Callee->getName();
  if (Name == "asinhf" || Name == "as_if_asinhf_cr") {
    if (Name == "asinhf" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Asinh;
    X = CI->getArgOperand(0);
    return true;
  }
  if (Name == "atanhf" || Name == "as_if_atanhf_cr") {
    if (Name == "atanhf" && !CI->doesNotAccessMemory())
      return false;
    K = Kind::Atanh;
    X = CI->getArgOperand(0);
    return true;
  }
  return false;
}

} // namespace asinhatanh_detail

struct AsinhAtanhPass : PassInfoMixin<AsinhAtanhPass> {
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
      asinhatanh_detail::Kind K = asinhatanh_detail::Kind::Asinh;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (asinhatanh_detail::matchAsinhAtanhCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (asinhatanh_detail::matchAsinhAtanhCall(FC->getOperand(1), CI, X, K)) {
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
      Value *Rep = asinhatanh_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_ASINHATANH_H
