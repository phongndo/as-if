// Exact elimination of `e1f(x)`, `e1ef(x)`, `eluf(x)`, and `seluf(x)` comparisons
// in ordinary IEEE-754 binary32 LLVM IR (zero fast-math, zero libm calls!).
//
// Backed by `AsIf/Optimizations/ExpIntCompare.lean` (`expint_pos_antitone_lt_iff`,
// `expint_pos_antitone_gt_iff`, `expint_neg_nan_refutation`, `elu_nonneg_id_lt_iff`,
// `range_floor_lt_false`) and our 73rd–76th zero-extra-LUT pure-FP32 0-ULP kernels
// (`as_if_{e1f,e1ef,eluf,seluf}_cr`).
#ifndef AS_IF_LLVM_EXPINT_H
#define AS_IF_LLVM_EXPINT_H

#include "MathContract.h"
#include "LambertW.h"

namespace asif {
using namespace llvm;

namespace expint_detail {

enum class Kind { E1, E1E, ELU, SELU };

static inline float evalKind(Kind K, float x) {
  switch (K) {
  case Kind::E1:   return as_if_e1f_cr(x);
  case Kind::E1E:  return as_if_e1ef_cr(x);
  case Kind::ELU:  return as_if_eluf_cr(x);
  case Kind::SELU: return as_if_seluf_cr(x);
  }
  return 0.0f;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 8> Raw;
  if (K == Kind::E1 || K == Kind::E1E) {
    // Defined & strictly antitone (+Inf -> +0.0f) on [+0.0f, +Inf]; f(-0.0f) = +Inf; NaN for x < 0.
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, /*Increasing=*/false,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
    if (trigamma_detail::evalPred(P, evalKind(K, -0.0f), C))
      Raw.push_back({0x80000000u, 0x80000000u});
  } else {
    // ELU & SELU: globally defined and non-decreasing on [-Inf, +Inf].
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, /*Increasing=*/true,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
    besseli_detail::collectMonoRanges(
        0x80000000u, 0xff800000u, /*Increasing=*/false,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
  }
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());

  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.ei.bits");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Bits, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.ei.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.ei.unord");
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
  if (Name == "e1f" || Name == "as_if_e1f_cr") {
    K = Kind::E1;
  } else if (Name == "e1ef" || Name == "as_if_e1ef_cr") {
    K = Kind::E1E;
  } else if (Name == "eluf" || Name == "as_if_eluf_cr") {
    K = Kind::ELU;
  } else if (Name == "seluf" || Name == "as_if_seluf_cr") {
    K = Kind::SELU;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace expint_detail

struct ExpIntPass : PassInfoMixin<ExpIntPass> {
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
      expint_detail::Kind K = expint_detail::Kind::E1;
      if (!expint_detail::matchCall(LHS, CI, Src, K))
        continue;
      if (!CI->hasOneUse())
        continue;
      float C = CFP->getValueAPF().convertToFloat();
      if (std::isnan(C))
        continue;
      IRBuilder<> B(Cmp);
      Src = asif::stableInput(B, Src);
      Value *Rep = expint_detail::emitCompare(B, Src, K, P, C);
      Cmp->replaceAllUsesWith(Rep);
      Cmp->eraseFromParent();
      if (CI->use_empty()) CI->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

} // namespace asif

#endif
