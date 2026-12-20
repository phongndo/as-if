// Exact elimination of `trigammaf(x)` (for C <= 8.0f), `logndtrf(x)`, `exprelf(x)`,
// and `logerfcf(x)` comparisons in ordinary IEEE-754 binary32 LLVM IR (zero fast-math,
// zero libm calls!).
//
// Backed by `AsIf/Optimizations/TrigammaCompare.lean` (`trigamma_low_threshold_lt_iff`,
// `trigamma_high_threshold_neg_refutation`, `global_mono_lt_iff`, `global_antitone_lt_iff`,
// `logndtr_gt_zero_false`, `exprel_lt_zero_false`) and our 65th–68th zero-extra-LUT
// pure-FP32 0-ULP kernels (`as_if_{trigammaf,logndtrf,exprelf,logerfcf}_cr`).
#ifndef AS_IF_LLVM_TRIGAMMA_H
#define AS_IF_LLVM_TRIGAMMA_H

#include "MathContract.h"
#include "Logit.h"

namespace asif {
using namespace llvm;

namespace trigamma_detail {

enum class Kind { Trigamma, Logndtr, Exprel, Logerfc };

static inline float evalKind(Kind K, float x) {
  switch (K) {
  case Kind::Trigamma: return as_if_trigammaf_cr(x);
  case Kind::Logndtr:  return as_if_logndtrf_cr(x);
  case Kind::Exprel:   return as_if_exprelf_cr(x);
  case Kind::Logerfc:  return as_if_logerfcf_cr(x);
  }
  return 0.0f;
}

static inline bool evalPred(FCmpInst::Predicate P, float a, float b) {
  if (std::isnan(a) || std::isnan(b))
    return P == FCmpInst::FCMP_TRUE || FCmpInst::isUnordered(P);
  switch (P) {
  case FCmpInst::FCMP_OEQ: case FCmpInst::FCMP_UEQ: return a == b;
  case FCmpInst::FCMP_OGT: case FCmpInst::FCMP_UGT: return a > b;
  case FCmpInst::FCMP_OGE: case FCmpInst::FCMP_UGE: return a >= b;
  case FCmpInst::FCMP_OLT: case FCmpInst::FCMP_ULT: return a < b;
  case FCmpInst::FCMP_OLE: case FCmpInst::FCMP_ULE: return a <= b;
  case FCmpInst::FCMP_ONE: case FCmpInst::FCMP_UNE: return a != b;
  case FCmpInst::FCMP_ORD: return true;
  case FCmpInst::FCMP_UNO: return false;
  case FCmpInst::FCMP_TRUE: return true;
  case FCmpInst::FCMP_FALSE: return false;
  default: return false;
  }
}

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 8> Raw;
  if (K == Kind::Trigamma) {
    // On [0x00000000, 0x7f800000]: antitone (+Inf -> +0.0f).
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, /*Increasing=*/false,
        [&](uint32_t u) { return as_if_trigammaf_cr(asif_mc_u2f(u)); }, P, C, Raw);
    // On [0x80000000, 0xff7fffff] (all finite negative x + -0.0f):
    // trigammaf(x) > 5*pi^2/6 > 8.22467 > 8.0f >= C, so it is strictly > C everywhere!
    if (evalPred(P, 9.0f, C))
      Raw.push_back({0x80000000u, 0xff7fffffu});
    // At x = -Inf (0xff800000): trigammaf(-Inf) = NaN => ordered predicates are always false.
  } else {
    bool PosInc = (K == Kind::Logndtr || K == Kind::Exprel);
    besseli_detail::collectMonoRanges(
        0x00000000u, 0x7f800000u, PosInc,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
    besseli_detail::collectMonoRanges(
        0x80000000u, 0xff800000u, !PosInc,
        [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); }, P, C, Raw);
  }
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());

  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.tg.bits");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Bits, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.tg.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.tg.unord");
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
  if (Name == "trigammaf" || Name == "as_if_trigammaf_cr") {
    K = Kind::Trigamma;
  } else if (Name == "logndtrf" || Name == "as_if_logndtrf_cr") {
    K = Kind::Logndtr;
  } else if (Name == "exprelf" || Name == "as_if_exprelf_cr") {
    K = Kind::Exprel;
  } else if (Name == "logerfcf" || Name == "as_if_logerfcf_cr") {
    K = Kind::Logerfc;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace trigamma_detail

struct TrigammaPass : PassInfoMixin<TrigammaPass> {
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
      trigamma_detail::Kind K = trigamma_detail::Kind::Trigamma;
      if (!trigamma_detail::matchCall(LHS, CI, Src, K))
        continue;
      if (!CI->hasOneUse())
        continue;
      if (asif::foldTrivialComparison(Cmp, CI, CFP->getValueAPF())) {
        Changed = true;
        continue;
      }
      float C = CFP->getValueAPF().convertToFloat();
      // For trigammaf, negative non-pole values satisfy psi_1(x) > 5*pi^2/6 > 8.22467.
      // Refuse thresholds C > 8.0f where negative branches can cross C.
      if (K == trigamma_detail::Kind::Trigamma && C > 8.0f)
        continue;
      IRBuilder<> B(Cmp);
      Src = asif::stableInput(B, Src);
      Value *Rep = trigamma_detail::emitCompare(B, Src, K, P, C);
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
