// Exact elimination of `asinpif(x) <pred> C`, `acospif(x) <pred> C`, `atanpif(x) <pred> C`,
// and their `as_if_*_cr` counterparts in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/InvTrigPiCompare.lean` and our zero-extra-LUT pure-FP32
// 0-ULP `as_if_asinpif_cr` / `as_if_acospif_cr` / `as_if_atanpif_cr` kernels (verified
// 0 / 12.88B against C23 CORE-MATH, beating `binary64` on `atanpi(±0x3f693531)`!).
#ifndef AS_IF_LLVM_INVTRIGPI_H
#define AS_IF_LLVM_INVTRIGPI_H

#include "MathContract.h"
#include "AsinAcos.h"

namespace asif {
using namespace llvm;

namespace invtrigpi_detail {

enum class Kind { AsinPi, AcosPi, AtanPi };

static constexpr uint32_t ORD_NEG1 = asinacos_detail::ORD_NEG1;
static constexpr uint32_t ORD_POS1 = asinacos_detail::ORD_POS1;
static constexpr uint32_t MAX_ORD  = tanherf_detail::MAX_ORD;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  if (K == Kind::AsinPi) return as_if_asinpif_cr(x);
  if (K == Kind::AcosPi) return as_if_acospif_cr(x);
  return as_if_atanpif_cr(x);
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

static inline std::optional<uint32_t> searchAcosPiLower(float C, bool Strict) {
  float fHi = evalFn(Kind::AcosPi, ORD_POS1);
  if (Strict ? !(fHi < C) : !(fHi <= C))
    return std::nullopt;
  uint32_t Lo = ORD_NEG1, Hi = ORD_POS1;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo) >> 1);
    float fm = evalFn(Kind::AcosPi, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Hi = Mid;
    else
      Lo = Mid + 1u;
  }
  return Lo;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE)
    return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)
    return ConstantInt::getTrue(B.getContext());

  if (K == Kind::AtanPi) {
    if (P == FCmpInst::FCMP_ORD)
      return B.CreateFCmpORD(X, X, "asif.ord");
    auto SC = searchUpper(Kind::AtanPi, 0u, MAX_ORD, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::AtanPi, 0u, MAX_ORD, C, /*Strict=*/false);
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
      if (Lo == *IC) return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.eq");
      if (Lo == 0u) return emitLe(*IC);
      if (*IC >= MAX_ORD) return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.ge");
      Value *Ge = B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Lo)), "asif.lo");
      Value *Le = B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(*IC)), "asif.hi");
      return B.CreateAnd(Ge, Le, "asif.eqrange");
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left  = SC ? emitLe(*SC) : nullptr;
      Value *Right = IC ? ((*IC < MAX_ORD) ? emitGt(*IC) : nullptr) : B.CreateFCmpORD(X, X, "asif.ord");
      if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
      if (!Left)  return Right;
      if (!Right) return Left;
      return B.CreateOr(Left, Right, "asif.one");
    }
    default: llvm_unreachable("expected ordered predicate");
    }
  }

  if (P == FCmpInst::FCMP_ORD)
    return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);

  if (K == Kind::AsinPi) {
    auto SC = searchUpper(Kind::AsinPi, ORD_NEG1, ORD_POS1, C, /*Strict=*/true);
    auto IC = searchUpper(Kind::AsinPi, ORD_NEG1, ORD_POS1, C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *SC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *IC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC) return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*IC >= ORD_POS1) return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, *IC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OGE:
      if (!SC) return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*SC >= ORD_POS1) return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, *SC + 1u, ORD_POS1);
    case FCmpInst::FCMP_OEQ: {
      if (!IC) return ConstantInt::getFalse(B.getContext());
      uint32_t Lo = SC ? (*SC + 1u) : ORD_NEG1;
      return asinacos_detail::emitClosedInterval(B, X, Lo, *IC);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left  = SC ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *SC) : nullptr;
      Value *Right = (!IC) ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1)
                           : (*IC < ORD_POS1 ? asinacos_detail::emitClosedInterval(B, X, *IC + 1u, ORD_POS1) : nullptr);
      if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
      if (!Left)  return Right;
      if (!Right) return Left;
      return B.CreateOr(Left, Right, "asif.one");
    }
    default: llvm_unreachable("expected ordered predicate");
    }
  } else {
    // AcosPi: strictly antitone on [ORD_NEG1, ORD_POS1]
    auto SC = searchAcosPiLower(C, /*Strict=*/true);
    auto IC = searchAcosPiLower(C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT:
      return SC ? asinacos_detail::emitClosedInterval(B, X, *SC, ORD_POS1) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE:
      return IC ? asinacos_detail::emitClosedInterval(B, X, *IC, ORD_POS1) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT:
      if (!IC) return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*IC <= ORD_NEG1) return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *IC - 1u);
    case FCmpInst::FCMP_OGE:
      if (!SC) return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1);
      if (*SC <= ORD_NEG1) return ConstantInt::getFalse(B.getContext());
      return asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *SC - 1u);
    case FCmpInst::FCMP_OEQ: {
      if (!IC) return ConstantInt::getFalse(B.getContext());
      uint32_t Hi = SC ? (*SC - 1u) : ORD_POS1;
      return asinacos_detail::emitClosedInterval(B, X, *IC, Hi);
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left  = (!IC) ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, ORD_POS1)
                           : (*IC > ORD_NEG1 ? asinacos_detail::emitClosedInterval(B, X, ORD_NEG1, *IC - 1u) : nullptr);
      Value *Right = SC ? asinacos_detail::emitClosedInterval(B, X, *SC, ORD_POS1) : nullptr;
      if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
      if (!Left)  return Right;
      if (!Right) return Left;
      return B.CreateOr(Left, Right, "asif.one");
    }
    default: llvm_unreachable("expected ordered predicate");
    }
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

static inline bool matchInvTrigPiCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "asinpif" || Name == "as_if_asinpif_cr") {
    if (Name == "asinpif" && !CI->doesNotAccessMemory()) return false;
    K = Kind::AsinPi; X = CI->getArgOperand(0); return true;
  }
  if (Name == "acospif" || Name == "as_if_acospif_cr") {
    if (Name == "acospif" && !CI->doesNotAccessMemory()) return false;
    K = Kind::AcosPi; X = CI->getArgOperand(0); return true;
  }
  if (Name == "atanpif" || Name == "as_if_atanpif_cr") {
    if (Name == "atanpif" && !CI->doesNotAccessMemory()) return false;
    K = Kind::AtanPi; X = CI->getArgOperand(0); return true;
  }
  return false;
}

} // namespace invtrigpi_detail

struct InvTrigPiPass : PassInfoMixin<InvTrigPiPass> {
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
      invtrigpi_detail::Kind K = invtrigpi_detail::Kind::AsinPi;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (invtrigpi_detail::matchInvTrigPiCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (invtrigpi_detail::matchInvTrigPiCall(FC->getOperand(1), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = invtrigpi_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_INVTRIGPI_H
