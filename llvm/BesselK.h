// Exact elimination of Modified Bessel Second-Kind comparisons (`k0f`, `k1f`, `k0ef`, `k1ef`)
// in ordinary IEEE-754 binary32 LLVM IR (zero fast-math, zero libm calls!).
//
// Backed by `AsIf/Optimizations/BesselKCompare.lean` (`bessel_k_pos_antitone_lt_iff`,
// `bessel_k_pos_antitone_gt_iff`, `bessel_k_nonpos_threshold_false`,
// `bessel_k_neg_nan_refutation`) and our 57th-60th zero-extra-LUT pure-FP32 0-ULP kernels
// (`as_if_k0f_cr`, `as_if_k1f_cr`, `as_if_k0ef_cr`, `as_if_k1ef_cr`).
//
// Domain: on `[+0.0f, +Inf]` (plus `-0.0f` which shares `f(±0) = +Inf`), all four functions
// are strictly positive and antitone (monotone non-increasing) from `+Inf` down to `+0.0f`.
// For every negative input `x < -0.0f` (`ux > 0x80000000`) and every `NaN`, all four return `NaN`!
#ifndef AS_IF_LLVM_BESSELK_H
#define AS_IF_LLVM_BESSELK_H

#include "MathContract.h"
#include "BesselI.h"

namespace asif {
using namespace llvm;

namespace besselk_detail {

enum class Kind { K0, K1, K0E, K1E };

static inline float evalKind(Kind K, float x) {
  switch (K) {
  case Kind::K0:  return as_if_k0f_cr(x);
  case Kind::K1:  return as_if_k1f_cr(x);
  case Kind::K0E: return as_if_k0ef_cr(x);
  case Kind::K1E: return as_if_k1ef_cr(x);
  }
  return 0.0f;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 4> Raw;
  besseli_detail::collectMonoRanges(
      0x00000000u, 0x7f800000u, /*Increasing=*/false,
      [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());

  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.bk.bits");
  // Map `-0.0f` (0x80000000) -> `+0.0f` (0x00000000) while keeping all negative
  // finite/Inf/NaN values strictly > 0x7f800000!
  Value *IsNegZero = B.CreateICmpEQ(Bits, ConstantInt::get(I32, 0x80000000u), "asif.bk.nz");
  Value *Canon = B.CreateSelect(IsNegZero, ConstantInt::get(I32, 0u), Bits, "asif.bk.canon");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Canon, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.bk.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.bk.unord");
}

static inline bool matchCall(Value *V, CallInst *&CI, Value *&Src, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (CI->hasOperandBundles() || CI->isMustTailCall() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getMetadata(LLVMContext::MD_fpmath))
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  if (!CI->doesNotAccessMemory())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "cyl_bessel_k0f" || Name == "as_if_k0f_cr") {
    K = Kind::K0;
  } else if (Name == "cyl_bessel_k1f" || Name == "as_if_k1f_cr") {
    K = Kind::K1;
  } else if (Name == "cyl_bessel_k0ef" || Name == "as_if_k0ef_cr") {
    K = Kind::K0E;
  } else if (Name == "cyl_bessel_k1ef" || Name == "as_if_k1ef_cr") {
    K = Kind::K1E;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace besselk_detail

struct BesselKPass : PassInfoMixin<BesselKPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    SmallVector<FCmpInst *, 16> Work;
    for (auto &BB : F)
      for (auto &I : BB)
        if (auto *Cmp = dyn_cast<FCmpInst>(&I))
          Work.push_back(Cmp);

    bool Changed = false;
    for (FCmpInst *Cmp : Work) {
      if (Cmp->getFastMathFlags().any() || !Cmp->getOperand(0)->getType()->isFloatTy())
        continue;
      FCmpInst::Predicate P = Cmp->getPredicate();
      Value *LHS = Cmp->getOperand(0), *RHS = Cmp->getOperand(1);
      auto *CFP = dyn_cast<ConstantFP>(RHS);
      if (!CFP) {
        CFP = dyn_cast<ConstantFP>(LHS);
        if (!CFP) continue;
        LHS = RHS;
        P = FCmpInst::getSwappedPredicate(P);
      }
      CallInst *CI = nullptr;
      Value *Src = nullptr;
      besselk_detail::Kind K = besselk_detail::Kind::K0;
      if (!besselk_detail::matchCall(LHS, CI, Src, K))
        continue;
      if (!CI->hasOneUse())
        continue;

      const APFloat &AP = CFP->getValueAPF();
      IRBuilder<> B(Cmp);
      Src = asif::stableInput(B, Src);
      Value *Rep = nullptr;
      if (AP.isNaN()) {
        Rep = ConstantInt::get(Cmp->getType(), FCmpInst::isUnordered(P));
      } else {
        float C = AP.convertToFloat();
        Rep = besselk_detail::emitCompare(B, Src, K, P, C);
      }
      Cmp->replaceAllUsesWith(Rep);
      Cmp->eraseFromParent();
      if (CI->use_empty())
        CI->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

} // namespace asif
#endif // AS_IF_LLVM_BESSELK_H
