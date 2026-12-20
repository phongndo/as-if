// Exact elimination of `lgammaf(fabsf(x)) <pred> C`, `as_if_lgammaf_cr(fabsf(x)) <pred> C`,
// and `lgammaf(nonneg_x) <pred> C` in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/LgammaCompare.lean` (`lgamma_pos_unimodal_lt_iff`,
// `lgamma_pos_unimodal_below_min_empty`, `lgamma_pos_unimodal_gt_iff`,
// `lgamma_unconstrained_neg_branch_refutation`) and our 48th zero-extra-LUT pure-FP32 0-ULP
// kernel `as_if_lgammaf_cr` (`kernels/x86_64/math_core_cr.h`):
// - On `[+0.0f, +Inf]` (bit patterns `0x00000000..0x7f800000`, with `-0.0f` identical to `+0.0f`
//   since `lgammaf(-0.0f) = lgammaf(+0.0f) = +Inf`), `lgammaf` is unimodal: non-increasing on
//   `[0x00000000..0x3fbb1432]` and non-decreasing on `[0x3fbb1432..0x7f800000]` (unique global
//   minimum `-0.121486291f = 0xbdf8cdce` on `[0x3fbb1432..0x3fbb1954]`).
// - Therefore EVERY ordered predicate `lgammaf(|x|) <pred> C` collapses to at most 3 closed
//   unsigned bit-ranges on `ax = bitcast(x) & 0x7fffffff` (and for `OLT`/`OLE`, at most ONE
//   single closed bit-range `[LoB, HiB]` -> 1 mask + 1 sub + 1 icmp!).
// - For unconstrained `float x` (which may be negative, where `lgammaf` has millions of poles
//   and negative troughs), the pass strictly REFUSES to rewrite!
#ifndef AS_IF_LLVM_LGAMMA_H
#define AS_IF_LLVM_LGAMMA_H

#include "MathContract.h"
#include "Rcbrt.h"

namespace asif {
using namespace llvm;

namespace lgamma_detail {

static constexpr uint32_t POS_ZERO_BITS = 0x00000000u;
static constexpr uint32_t X_MIN_BITS    = 0x3fbb1432u; // exact start of global min -0.121486291f
static constexpr uint32_t POS_INF_BITS  = 0x7f800000u;

static inline void collectHalfRanges(uint32_t BLo, uint32_t BHi, bool Increasing,
                                     FCmpInst::Predicate P, float C,
                                     SmallVectorImpl<std::pair<uint32_t, uint32_t>> &Out) {
  if (P == FCmpInst::FCMP_ORD) {
    Out.push_back({BLo, BHi});
    return;
  }
  uint32_t N = BHi - BLo;
  auto atT = [&](uint32_t t) -> float {
    return as_if_lgammaf_cr(asif_mc_u2f(Increasing ? (BLo + t) : (BHi - t)));
  };
  auto searchUpper = [&](bool Strict) -> std::optional<uint32_t> {
    float f0 = atT(0);
    if (Strict ? !(f0 < C) : !(f0 <= C)) return std::nullopt;
    uint32_t lo = 0, hi = N;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo + 1u) >> 1);
      float fm = atT(mid);
      if (Strict ? (fm < C) : (fm <= C)) lo = mid;
      else hi = mid - 1u;
    }
    return lo;
  };
  auto pushT = [&](uint32_t tLo, uint32_t tHi) {
    if (tLo > tHi) return;
    if (Increasing) Out.push_back({BLo + tLo, BLo + tHi});
    else            Out.push_back({BHi - tHi, BHi - tLo});
  };
  auto SC = searchUpper(true);
  auto IC = searchUpper(false);
  switch (P) {
  case FCmpInst::FCMP_OLT:
    if (SC) pushT(0, *SC);
    break;
  case FCmpInst::FCMP_OLE:
    if (IC) pushT(0, *IC);
    break;
  case FCmpInst::FCMP_OGT:
    if (!IC) pushT(0, N);
    else if (*IC < N) pushT(*IC + 1u, N);
    break;
  case FCmpInst::FCMP_OGE:
    if (!SC) pushT(0, N);
    else if (*SC < N) pushT(*SC + 1u, N);
    break;
  case FCmpInst::FCMP_OEQ:
    if (IC) {
      uint32_t tLo = SC ? (*SC + 1u) : 0u;
      if (tLo <= *IC) pushT(tLo, *IC);
    }
    break;
  case FCmpInst::FCMP_ONE:
    if (SC) pushT(0, *SC);
    if (!IC) pushT(0, N);
    else if (*IC < N) pushT(*IC + 1u, N);
    break;
  default:
    break;
  }
}

static inline Value *emitLgammaOrdered(IRBuilder<> &B, Value *Src, bool StripSign,
                                       FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 4> Raw, Merged;
  collectHalfRanges(POS_ZERO_BITS, X_MIN_BITS,       /*Increasing=*/false, P, C, Raw);
  collectHalfRanges(X_MIN_BITS + 1u, POS_INF_BITS,   /*Increasing=*/true,  P, C, Raw);
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());
  std::sort(Raw.begin(), Raw.end());
  for (auto [Lo, Hi] : Raw) {
    if (!Merged.empty() && Lo <= Merged.back().second + 1u)
      Merged.back().second = std::max(Merged.back().second, Hi);
    else
      Merged.push_back({Lo, Hi});
  }
  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.lgamma.bits");
  // Always strip the sign bit:
  // - If StripSign is true (`fabsf(x)`), `ax` is the exact bit pattern of `|x|`.
  // - If StripSign is false (`Src` is already proven non-negative, possibly `-0.0f` or `NaN`),
  //   stripping bit 31 maps `-0.0f` -> `+0.0f` (identical `lgamma = +Inf`), preserves all
  //   positive values & `+Inf`, and maps every `NaN` to `ax > 0x7f800000` (outside `[0, +Inf]`)!
  (void)StripSign;
  Value *AX = B.CreateAnd(Bits, ConstantInt::get(I32, 0x7fffffffu), "asif.lgamma.abs");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Merged) {
    Value *Cond = rcbrt_detail::emitBitRange(B, AX, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.lgamma.or") : Cond;
  }
  return Acc;
}

static inline Value *emitLgammaCompare(IRBuilder<> &B, Value *Src, bool StripSign,
                                       FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitLgammaOrdered(B, Src, StripSign, P, C);
  Value *Inv = emitLgammaOrdered(B, Src, StripSign, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.lgamma.unord");
}

static inline bool isKnownNonNegOrNaN(Value *V) {
  if (auto *CFP = dyn_cast<ConstantFP>(V)) {
    const APFloat &AP = CFP->getValueAPF();
    return AP.isNaN() || !AP.isNegative() || AP.isZero();
  }
  if (auto *BO = dyn_cast<BinaryOperator>(V)) {
    // Without a defined input, the two uses may have different signs.
    if (BO->getOpcode() == Instruction::FMul && !BO->getFastMathFlags().any() &&
        !BO->getMetadata(LLVMContext::MD_fpmath) &&
        BO->getOperand(0) == BO->getOperand(1) &&
        isGuaranteedNotToBeUndefOrPoison(BO->getOperand(0)))
      return true;
  }
  if (auto *CI = dyn_cast<CallInst>(V)) {
    if (CI->arg_size() != 1)
      return false;
    if (Function *F = asif::mathFunction(CI)) {
      StringRef N = F->getName();
      if (N == "llvm.fabs.f32" || N == "fabsf" || N == "llvm.sqrt.f32" || N == "sqrtf" ||
          N == "expf" || N == "exp2f" || N == "exp10f" || N == "coshf" || N == "erfcf" ||
          N == "as_if_expf_cr" || N == "as_if_exp2f_cr" || N == "as_if_exp10f_cr" ||
          N == "as_if_coshf_cr" || N == "as_if_erfcf_cr" || N == "as_if_erfcxf_cr" ||
          N == "as_if_softplusf_cr" || N == "as_if_normcdff_cr" || N == "as_if_sigmoidf_cr")
        return true;
    }
  }
  return false;
}

static inline bool matchCall(Value *V, CallInst *&CI, CallInst *&FabsCI,
                             Value *&Src, bool &StripSign) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name != "lgammaf" && Name != "as_if_lgammaf_cr")
    return false;
  if (Name == "lgammaf" && !CI->doesNotAccessMemory())
    return false;

  Value *Arg = CI->getArgOperand(0);
  FabsCI = nullptr;
  // Unwrap `fabsf(x)` / `llvm.fabs.f32(x)` directly so dead fabs is also eliminated!
  if (auto *Inner = dyn_cast<CallInst>(Arg)) {
    if (Inner->arg_size() == 1 && !Inner->getFastMathFlags().any() &&
        Inner->getArgOperand(0)->getType()->isFloatTy()) {
      if (Function *IF = asif::mathFunction(Inner)) {
        StringRef IN = IF->getName();
        if (IN == "llvm.fabs.f32" || (IN == "fabsf" && Inner->doesNotAccessMemory())) {
          FabsCI = Inner;
          Src = Inner->getArgOperand(0);
          StripSign = true;
          return true;
        }
      }
    }
  }
  if (isKnownNonNegOrNaN(Arg)) {
    Src = Arg;
    StripSign = false;
    return true;
  }
  return false;
}

} // namespace lgamma_detail

struct LgammaPass : PassInfoMixin<LgammaPass> {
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

      CallInst *CI = nullptr, *FabsCI = nullptr;
      Value *Src = nullptr;
      bool StripSign = false;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (lgamma_detail::matchCall(FC->getOperand(0), CI, FabsCI, Src, StripSign)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (lgamma_detail::matchCall(FC->getOperand(1), CI, FabsCI, Src, StripSign)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      Src = asif::stableInput(B, Src);
      Value *Rep = lgamma_detail::emitLgammaCompare(B, Src, StripSign, P, C);
      FC->replaceAllUsesWith(Rep);
      FC->eraseFromParent();
      if (CI->use_empty() && isInstructionTriviallyDead(CI))
        CI->eraseFromParent();
      if (FabsCI && FabsCI->use_empty() && isInstructionTriviallyDead(FabsCI))
        FabsCI->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

} // namespace asif

#endif // AS_IF_LLVM_LGAMMA_H
