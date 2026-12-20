// Exact elimination of `normcdff(x) <pred> C`, `erfcxf(x) <pred> C`, and their
// `as_if_*_cr` counterparts in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/NormCdfCompare.lean` and our zero-extra-LUT pure-FP32
// 0-ULP `as_if_normcdff_cr` / `as_if_erfcxf_cr` kernels (`kernels/x86_64/math_core_cr.h`),
// naturally beating `binary64` on BOTH `normcdff` traps (`0x33a06c99`, `0xb3206c99`)!
#ifndef AS_IF_LLVM_NORMCDF_H
#define AS_IF_LLVM_NORMCDF_H

#include "MathContract.h"
#include "TanhErf.h"

namespace asif {
using namespace llvm;

namespace normcdf_detail {

enum class Kind { NormCdf, Erfcx };

static constexpr uint32_t MAX_ORD = tanherf_detail::MAX_ORD;

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::NormCdf) ? as_if_normcdff_cr(x) : as_if_erfcxf_cr(x);
}

// Monotone search for NormCdf: largest ord in [0, MAX_ORD] with f(ord) < C (or <= C).
static inline std::optional<uint32_t> searchMonoUpper(float C, bool Strict) {
  float fLo = evalFn(Kind::NormCdf, 0u);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = 0u, Hi = MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalFn(Kind::NormCdf, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Lo = Mid;
    else
      Hi = Mid - 1u;
  }
  return Lo;
}

// Antitone search for Erfcx: smallest ord in [0, MAX_ORD] with g(ord) < C (or <= C).
static inline std::optional<uint32_t> searchAntiLower(float C, bool Strict) {
  float fHi = evalFn(Kind::Erfcx, MAX_ORD);
  if (Strict ? !(fHi < C) : !(fHi <= C))
    return std::nullopt;
  uint32_t Lo = 0u, Hi = MAX_ORD;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo) >> 1);
    float fm = evalFn(Kind::Erfcx, Mid);
    if (Strict ? (fm < C) : (fm <= C))
      Hi = Mid;
    else
      Lo = Mid + 1u;
  }
  return Lo;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)   return B.CreateFCmpORD(X, X, "asif.ord");

  auto emitLe = [&](uint32_t KOrd) -> Value * {
    if (KOrd >= MAX_ORD) return B.CreateFCmpORD(X, X, "asif.ord");
    return B.CreateFCmpOLE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.le");
  };
  auto emitGe = [&](uint32_t KOrd) -> Value * {
    if (KOrd == 0u) return B.CreateFCmpORD(X, X, "asif.ord");
    return B.CreateFCmpOGE(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.ge");
  };
  auto emitGt = [&](uint32_t KOrd) -> Value * {
    if (KOrd >= MAX_ORD) return ConstantInt::getFalse(B.getContext());
    return B.CreateFCmpOGT(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.gt");
  };
  auto emitLt = [&](uint32_t KOrd) -> Value * {
    if (KOrd == 0u) return ConstantInt::getFalse(B.getContext());
    return B.CreateFCmpOLT(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(KOrd)), "asif.lt");
  };

  if (K == Kind::NormCdf) {
    auto SC = searchMonoUpper(C, /*Strict=*/true);
    auto IC = searchMonoUpper(C, /*Strict=*/false);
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
      if (*IC >= MAX_ORD) return emitGe(Lo);
      return B.CreateAnd(emitGe(Lo), emitLe(*IC), "asif.eqrange");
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
  } else {
    // Erfcx: strictly antitone on [0, MAX_ORD]
    auto SC = searchAntiLower(C, /*Strict=*/true);
    auto IC = searchAntiLower(C, /*Strict=*/false);
    switch (P) {
    case FCmpInst::FCMP_OLT: return SC ? emitGe(*SC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OLE: return IC ? emitGe(*IC) : ConstantInt::getFalse(B.getContext());
    case FCmpInst::FCMP_OGT: return IC ? emitLt(*IC) : B.CreateFCmpORD(X, X, "asif.ord");
    case FCmpInst::FCMP_OGE: return SC ? emitLt(*SC) : B.CreateFCmpORD(X, X, "asif.ord");
    case FCmpInst::FCMP_OEQ: {
      if (!IC) return ConstantInt::getFalse(B.getContext());
      uint32_t Hi = SC ? (*SC - 1u) : MAX_ORD;
      if (*IC > Hi) return ConstantInt::getFalse(B.getContext());
      if (*IC == Hi) return B.CreateFCmpOEQ(X, ConstantFP::get(X->getType(), tanherf_detail::apfFromOrd(Hi)), "asif.eq");
      if (*IC == 0u) return emitLe(Hi);
      if (Hi >= MAX_ORD) return emitGe(*IC);
      return B.CreateAnd(emitGe(*IC), emitLe(Hi), "asif.eqrange");
    }
    case FCmpInst::FCMP_ONE: {
      Value *Left  = IC ? ((*IC > 0u) ? emitLt(*IC) : nullptr) : B.CreateFCmpORD(X, X, "asif.ord");
      Value *Right = SC ? emitGe(*SC) : nullptr;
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

static inline bool matchNormCdfCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "normcdff" || Name == "as_if_normcdff_cr") {
    if (Name == "normcdff" && !CI->doesNotAccessMemory()) return false;
    K = Kind::NormCdf; X = CI->getArgOperand(0); return true;
  }
  if (Name == "erfcxf" || Name == "as_if_erfcxf_cr") {
    if (Name == "erfcxf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::Erfcx; X = CI->getArgOperand(0); return true;
  }
  return false;
}

} // namespace normcdf_detail

struct NormCdfPass : PassInfoMixin<NormCdfPass> {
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
      normcdf_detail::Kind K = normcdf_detail::Kind::NormCdf;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (normcdf_detail::matchNormCdfCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (normcdf_detail::matchNormCdfCall(FC->getOperand(1), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = normcdf_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_NORMCDF_H
