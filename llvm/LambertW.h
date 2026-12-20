// Exact elimination of `lambert_w0f(x)`, `cloglogf(x)`, `invcloglogf(x)`, and
// `softsignf(x)` comparisons in ordinary IEEE-754 binary32 LLVM IR (zero fast-math,
// zero libm calls!).
//
// Backed by `AsIf/Optimizations/LambertWCompare.lean` (`lambertw_domain_mono_lt_iff`,
// `range_floor_lt_false`, `range_ceil_gt_false`, `lambertw_below_branch_nan_refutation`,
// `cloglog_unit_domain_lt_iff`, `cloglog_unit_domain_gt_iff`) and our 69th–72nd
// zero-extra-LUT pure-FP32 0-ULP kernels (`as_if_{lambert_w0f,cloglogf,invcloglogf,softsignf}_cr`).
#ifndef AS_IF_LLVM_LAMBERTW_H
#define AS_IF_LLVM_LAMBERTW_H

#include "MathContract.h"
#include "Trigamma.h"

namespace asif {
using namespace llvm;

namespace lambertw_detail {

enum class Kind { LambertW0, Cloglog, InvCloglog, Softsign };

static inline float evalKind(Kind K, float x) {
  switch (K) {
  case Kind::LambertW0:  return as_if_lambert_w0f_cr(x);
  case Kind::Cloglog:    return as_if_cloglogf_cr(x);
  case Kind::InvCloglog: return as_if_invcloglogf_cr(x);
  case Kind::Softsign:   return as_if_softsignf_cr(x);
  }
  return 0.0f;
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 8> Raw;
  if (K == Kind::LambertW0) {
    // Defined & strictly increasing on [0xbebc5ab1 (-1/e), -0.0f] (descending in uint bits)
    // and [+0.0f, +Inf] (ascending in uint bits); NaN everywhere else.
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, /*Increasing=*/true,
        [&](uint32_t u) { return as_if_lambert_w0f_cr(asif_mc_u2f(u)); }, P, C, Raw);
    besseli_detail::collectMonoRanges(
        0x80000000u, 0xbebc5ab1u, /*Increasing=*/false,
        [&](uint32_t u) { return as_if_lambert_w0f_cr(asif_mc_u2f(u)); }, P, C, Raw);
  } else if (K == Kind::Cloglog) {
    // Defined & strictly increasing on [0.0f, 1.0f]; cloglog(-0.0f) = -Inf; NaN outside [0, 1].
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x3f800000u, /*Increasing=*/true,
        [&](uint32_t u) { return as_if_cloglogf_cr(asif_mc_u2f(u)); }, P, C, Raw);
    if (trigamma_detail::evalPred(P, as_if_cloglogf_cr(-0.0f), C))
      Raw.push_back({0x80000000u, 0x80000000u});
  } else {
    // InvCloglog & Softsign: globally defined and non-decreasing on [-Inf, +Inf].
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, /*Increasing=*/true,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
    besseli_detail::collectMonoRanges(
        0x80000000u, 0xff800000u, /*Increasing=*/false,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
  }
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());

  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.lw.bits");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Bits, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.lw.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.lw.unord");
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
  if (Name == "lambert_w0f" || Name == "as_if_lambert_w0f_cr") {
    K = Kind::LambertW0;
  } else if (Name == "cloglogf" || Name == "as_if_cloglogf_cr") {
    K = Kind::Cloglog;
  } else if (Name == "invcloglogf" || Name == "as_if_invcloglogf_cr") {
    K = Kind::InvCloglog;
  } else if (Name == "softsignf" || Name == "as_if_softsignf_cr") {
    K = Kind::Softsign;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace lambertw_detail

struct LambertWPass : PassInfoMixin<LambertWPass> {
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
      lambertw_detail::Kind K = lambertw_detail::Kind::LambertW0;
      if (!lambertw_detail::matchCall(LHS, CI, Src, K))
        continue;
      if (!CI->hasOneUse())
        continue;
      float C = CFP->getValueAPF().convertToFloat();
      if (std::isnan(C))
        continue;
      IRBuilder<> B(Cmp);
      Src = asif::stableInput(B, Src);
      Value *Rep = lambertw_detail::emitCompare(B, Src, K, P, C);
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
