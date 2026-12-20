// Exact elimination of `logitf(x)` (`ln(x/(1-x))`) and `log1mexpf(x)` (`ln(1 - e^-x)`)
// comparisons in ordinary IEEE-754 binary32 LLVM IR (zero fast-math, zero libm calls!).
//
// Backed by `AsIf/Optimizations/LogitCompare.lean` (`logit_domain_mono_lt_iff`,
// `logit_domain_mono_gt_iff`, `log1mexp_nonpos_gt_zero_false`,
// `logit_gt_one_nan_refutation`, `logit_sterbenz_reflection_exact`) and our 62nd & 63rd
// zero-extra-LUT pure-FP32 0-ULP kernels (`as_if_logitf_cr`, `as_if_log1mexpf_cr`).
//
// Domain:
// - `logitf`: monotone non-decreasing on `[+0.0f, 1.0f]` (`0x00000000..0x3f800000`, with
//   `-0.0f` canonicalized to `+0.0f`) from `-Inf` to `+Inf`; `NaN` outside `[0, 1]`.
// - `log1mexpf`: monotone non-decreasing on `[+0.0f, +Inf]` (`0x00000000..0x7f800000`, with
//   `-0.0f` canonicalized to `+0.0f`) from `-Inf` to `-0.0f`; `NaN` for `x < -0.0f`.
#ifndef AS_IF_LLVM_LOGIT_H
#define AS_IF_LLVM_LOGIT_H

#include "MathContract.h"
#include "BesselK.h"

namespace asif {
using namespace llvm;

namespace logit_detail {

enum class Kind { Logit, Log1mexp };

static inline float evalKind(Kind K, float x) {
  return (K == Kind::Logit) ? as_if_logitf_cr(x) : as_if_log1mexpf_cr(x);
}

static inline uint32_t hiBits(Kind K) {
  return (K == Kind::Logit) ? 0x3f800000u : 0x7f800000u;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 4> Raw;
  besseli_detail::collectMonoRanges(
      0x00000000u, hiBits(K), /*Increasing=*/true,
      [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());

  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.lg.bits");
  // Map `-0.0f` (0x80000000) -> `+0.0f` (0x00000000) while keeping all negative
  // finite/Inf/NaN values strictly > 0x7f800000!
  Value *IsNegZero = B.CreateICmpEQ(Bits, ConstantInt::get(I32, 0x80000000u), "asif.lg.nz");
  Value *Canon = B.CreateSelect(IsNegZero, ConstantInt::get(I32, 0u), Bits, "asif.lg.canon");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Canon, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.lg.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.lg.unord");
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
  if (Name == "logitf" || Name == "as_if_logitf_cr") {
    K = Kind::Logit;
  } else if (Name == "log1mexpf" || Name == "as_if_log1mexpf_cr") {
    K = Kind::Log1mexp;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace logit_detail

struct LogitPass : PassInfoMixin<LogitPass> {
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
      logit_detail::Kind K = logit_detail::Kind::Logit;
      if (!logit_detail::matchCall(LHS, CI, Src, K))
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
        Rep = logit_detail::emitCompare(B, Src, K, P, C);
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
#endif // AS_IF_LLVM_LOGIT_H
