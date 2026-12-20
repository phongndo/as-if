// Exact elimination of Modified Bessel comparisons in ordinary IEEE-754 binary32 LLVM IR
// (zero fast-math, zero libm calls):
//   - `cyl_bessel_i0f(x) <pred> C` / `as_if_i0f_cr(x) <pred> C`   (even, monotone on [0, +Inf])
//   - `cyl_bessel_i1f(x) <pred> C` / `as_if_i1f_cr(x) <pred> C`   (odd, monotone on [-Inf, +Inf])
//   - `cyl_bessel_i0ef(x) <pred> C` / `as_if_i0ef_cr(x) <pred> C` (even, antitone on [0, +Inf])
//
// Backed by `AsIf/Optimizations/BesselICompare.lean` (`i0_even_mono_lt_iff`,
// `i0_even_below_one_false`, `i1_mono_lt_iff`, `i0e_even_antitone_lt_iff`,
// `i0e_even_above_one_false`, `i0e_naive_monotone_refutation`) and our 53rd-55th
// zero-extra-LUT pure-FP32 0-ULP kernels (`kernels/x86_64/math_core_cr.h`).
#ifndef AS_IF_LLVM_BESSELI_H
#define AS_IF_LLVM_BESSELI_H

#include "MathContract.h"
#include "Lgamma.h"

namespace asif {
using namespace llvm;

namespace besseli_detail {

enum class Kind { I0, I1, I0E };

static inline float evalKind(Kind K, float x) {
  switch (K) {
  case Kind::I0:  return as_if_i0f_cr(x);
  case Kind::I1:  return as_if_i1f_cr(x);
  case Kind::I0E: return as_if_i0ef_cr(x);
  }
  return 0.0f;
}

static inline uint32_t floatToOrd(uint32_t u) {
  // Monotone order-preserving bijection from IEEE-754 non-NaN floats onto [0, 0xff000000]:
  // -Inf (0xff800000) -> 0x007fffff, -0.0 (0x80000000) -> 0x7fffffff,
  // +0.0 (0x00000000) -> 0x80000000, +Inf (0x7f800000) -> 0xff800000.
  return (u & 0x80000000u) ? ~u : (u ^ 0x80000000u);
}

static inline uint32_t ordToFloat(uint32_t o) {
  return (o & 0x80000000u) ? (o ^ 0x80000000u) : ~o;
}

// Generic binary search over a monotone-indexed domain t in [0, N]
template <typename Fn>
static inline void collectMonoRanges(uint32_t BLo, uint32_t BHi, bool Increasing,
                                     Fn &&evalAtBits,
                                     FCmpInst::Predicate P, float C,
                                     SmallVectorImpl<std::pair<uint32_t, uint32_t>> &Out) {
  if (P == FCmpInst::FCMP_ORD) {
    Out.push_back({BLo, BHi});
    return;
  }
  uint32_t N = BHi - BLo;
  auto atT = [&](uint32_t t) -> float {
    return evalAtBits(Increasing ? (BLo + t) : (BHi - t));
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

static inline Value *emitOrdered(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  Type *I32 = Type::getInt32Ty(B.getContext());
  Value *Bits = B.CreateBitCast(Src, I32, "asif.bi.bits");

  if (K == Kind::I0 || K == Kind::I0E) {
    bool Inc = (K == Kind::I0);
    SmallVector<std::pair<uint32_t, uint32_t>, 4> Raw;
    collectMonoRanges(0x00000000u, 0x7f800000u, Inc,
                      [&](uint32_t u) { return evalKind(K, asif_mc_u2f(u)); },
                      P, C, Raw);
    if (Raw.empty()) return ConstantInt::getFalse(B.getContext());
    Value *AX = B.CreateAnd(Bits, ConstantInt::get(I32, 0x7fffffffu), "asif.bi.abs");
    Value *Acc = nullptr;
    for (auto [LoB, HiB] : Raw) {
      Value *Cond = rcbrt_detail::emitBitRange(B, AX, LoB, HiB);
      Acc = Acc ? B.CreateOr(Acc, Cond, "asif.bi.or") : Cond;
    }
    return Acc;
  }

  // Kind::I1: strictly monotone on total ordinal [0x007fffff (-Inf) .. 0xff800000 (+Inf)]!
  SmallVector<std::pair<uint32_t, uint32_t>, 4> Raw;
  collectMonoRanges(0x007fffffu, 0xff800000u, /*Increasing=*/true,
                    [&](uint32_t o) { return as_if_i1f_cr(asif_mc_u2f(ordToFloat(o))); },
                    P, C, Raw);
  if (Raw.empty()) return ConstantInt::getFalse(B.getContext());
  // Compute IEEE-754 ordinal of Src: sign-bit mask = ashr(Bits, 31); ord = Bits ^ (mask | 0x80000000)
  Value *Mask = B.CreateAShr(Bits, ConstantInt::get(I32, 31), "asif.bi.sgn");
  Value *XorM = B.CreateOr(Mask, ConstantInt::get(I32, 0x80000000u), "asif.bi.xorm");
  Value *Ord  = B.CreateXor(Bits, XorM, "asif.bi.ord");
  Value *Acc = nullptr;
  for (auto [LoO, HiO] : Raw) {
    Value *Cond = rcbrt_detail::emitBitRange(B, Ord, LoO, HiO);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.bi.or") : Cond;
  }
  return Acc;
}

static inline Value *emitCompare(IRBuilder<> &B, Value *Src, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitOrdered(B, Src, K, P, C);
  Value *Inv = emitOrdered(B, Src, K, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.bi.unord");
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
  if (Name == "cyl_bessel_i0f" || Name == "as_if_i0f_cr") {
    K = Kind::I0;
  } else if (Name == "cyl_bessel_i1f" || Name == "as_if_i1f_cr") {
    K = Kind::I1;
  } else if (Name == "cyl_bessel_i0ef" || Name == "as_if_i0ef_cr") {
    K = Kind::I0E;
  } else {
    return false;
  }
  Src = CI->getArgOperand(0);
  return true;
}

} // namespace besseli_detail

struct BesselIPass : PassInfoMixin<BesselIPass> {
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
      besseli_detail::Kind K = besseli_detail::Kind::I0;
      if (!besseli_detail::matchCall(LHS, CI, Src, K))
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
        Rep = besseli_detail::emitCompare(B, Src, K, P, C);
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
#endif // AS_IF_LLVM_BESSELI_H
