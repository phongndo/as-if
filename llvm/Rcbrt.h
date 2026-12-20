// Exact elimination of `rcbrtf(x) <pred> C`, `erfcinvf(x) <pred> C`, and their
// `as_if_*_cr` counterparts in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/RcbrtCompare.lean` and our zero-extra-LUT pure-FP32 0-ULP
// `as_if_rcbrtf_cr` / `as_if_erfcinvf_cr` kernels (`kernels/x86_64/math_core_cr.h`):
// - `rcbrtf(x)` has TWO antitone branches split across `±0.0f` (`rcbrtf(-0)=-Inf`,
//   `rcbrtf(+0)=+Inf`, `rcbrtf(±Inf)=±0.0f`). Because `fcmp` treats `-0.0f == +0.0f`,
//   the exact preimage of `rcbrtf(x) < C` at `C = 0` or `C > 0` MUST distinguish `-0.0f`
//   from `+0.0f` using bitcast sign/ordinal comparison!
// - `erfcinvf(x)` is antitone on `[0, 2]` with poles `erfcinvf(±0)=+Inf`, `erfcinvf(2)=-Inf`,
//   and `NaN` outside `[0, 2]`. Note `-0.0f` maps to `+Inf` (same as `+0.0f`), so IEEE
//   `0.0f <= x <= 2.0f` handles both `±0.0f` cleanly!
#ifndef AS_IF_LLVM_RCBRT_H
#define AS_IF_LLVM_RCBRT_H

#include "MathContract.h"
#include "AsinAcos.h"

namespace asif {
using namespace llvm;

namespace rcbrt_detail {

// Ordinal encoding `ord(x)` for non-NaN floats (from `tanherf_detail::ordToBits`):
//   ord = 0            : -Inf      (0xff800000)
//   ord = 0x007fffff   : -FLT_MAX  (0xff7fffff) ... wait: let's match tanherf_detail::ordToBits!
//   ord = 0x7f7fffff   : -0.0f     (0x80000000) -> wait: in tanherf_detail, ZERO_ORD = 0x7f800000 (+0.0f)!
// Let's use raw bit-level signed-magnitude ordinals for `rcbrtf` (which distinguishes -0.0f from +0.0f!):
//   posOrd(u) for u in [0x00000000..0x7f800000]: +0.0f .. +Inf  (strictly decreasing rcbrt: +Inf .. +0.0f)
//   negOrd(u) for u in [0x80000000..0xff800000]: -0.0f .. -Inf  (strictly increasing rcbrt: -Inf .. -0.0f)
static constexpr uint32_t POS_ZERO_BITS = 0x00000000u;
static constexpr uint32_t POS_INF_BITS  = 0x7f800000u;
static constexpr uint32_t NEG_ZERO_BITS = 0x80000000u;
static constexpr uint32_t NEG_INF_BITS  = 0xff800000u;

static inline bool evalPred(float v, FCmpInst::Predicate P, float C) {
  switch (P) {
  case FCmpInst::FCMP_OEQ: return v == C;
  case FCmpInst::FCMP_OGT: return v > C;
  case FCmpInst::FCMP_OGE: return v >= C;
  case FCmpInst::FCMP_OLT: return v < C;
  case FCmpInst::FCMP_OLE: return v <= C;
  case FCmpInst::FCMP_ONE: return v != C;
  case FCmpInst::FCMP_ORD: return true;
  default: return false;
  }
}

// Bitwise closed interval `[LoBits, HiBits]` in unsigned uint32 bit-pattern space (exact for ±0.0f!).
static inline Value *emitBitRange(IRBuilder<> &B, Value *XB, uint32_t LoB, uint32_t HiB) {
  Type *I32 = Type::getInt32Ty(B.getContext());
  if (LoB == HiB)
    return B.CreateICmpEQ(XB, ConstantInt::get(I32, LoB), "asif.bit.eq");
  if (LoB == 0u)
    return B.CreateICmpULE(XB, ConstantInt::get(I32, HiB), "asif.bit.ule");
  Value *Sub = B.CreateSub(XB, ConstantInt::get(I32, LoB), "asif.bit.sub");
  return B.CreateICmpULE(Sub, ConstantInt::get(I32, HiB - LoB), "asif.bit.rng");
}

// On the positive branch `u in [0x00000000, 0x7f800000]`, `rcbrtf(u)` is non-increasing (+Inf .. +0.0f).
// On the negative branch `u in [0x80000000, 0xff800000]`, `rcbrtf(u)` is non-decreasing (-Inf .. -0.0f).
// Every ordered predicate on a monotone branch produces either empty, a single closed bit-range `[Lo, Hi]`,
// or (for `ONE`) up to two closed bit-ranges!
static inline void collectBranchRanges(uint32_t BLo, uint32_t BHi, bool Increasing,
                                       FCmpInst::Predicate P, float C,
                                       SmallVectorImpl<std::pair<uint32_t, uint32_t>> &Out) {
  auto eval = [](uint32_t u) { return as_if_rcbrtf_cr(asif_mc_u2f(u)); };
  if (P == FCmpInst::FCMP_ORD) {
    Out.push_back({BLo, BHi});
    return;
  }
  // Find `firstGE` (smallest u with eval(u) >= C if Increasing, or <= C if Decreasing)
  // Better: map to monotone increasing index `t in [0, N]` where `u(t) = Increasing ? BLo + t : BHi - t`.
  uint32_t N = BHi - BLo;
  auto atT = [&](uint32_t t) -> float { return eval(Increasing ? (BLo + t) : (BHi - t)); };
  // Now `atT(t)` is non-decreasing on `[0, N]`!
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

static inline Value *emitRcbrtOrdered(IRBuilder<> &B, Value *X,
                                      FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  SmallVector<std::pair<uint32_t, uint32_t>, 4> Ranges;
  collectBranchRanges(POS_ZERO_BITS, POS_INF_BITS, /*Increasing=*/false, P, C, Ranges);
  collectBranchRanges(NEG_ZERO_BITS, NEG_INF_BITS, /*Increasing=*/true,  P, C, Ranges);
  if (Ranges.empty()) return ConstantInt::getFalse(B.getContext());
  Value *XB = B.CreateBitCast(X, Type::getInt32Ty(B.getContext()), "asif.rcbrt.bits");
  Value *Acc = nullptr;
  for (auto [LoB, HiB] : Ranges) {
    Value *Cond = emitBitRange(B, XB, LoB, HiB);
    Acc = Acc ? B.CreateOr(Acc, Cond, "asif.rcbrt.or") : Cond;
  }
  return Acc;
}

static inline Value *emitRcbrtCompare(IRBuilder<> &B, Value *X,
                                      FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitRcbrtOrdered(B, X, P, C);
  Value *Inv = emitRcbrtOrdered(B, X, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.rcbrt.unord");
}

// `erfcinvf(x)` is antitone on `[0, 2]` (ordinals `[ORD_ZERO, ORD_POS2]`), NaN outside `[0, 2]`.
static constexpr uint32_t ORD_ZERO = tanherf_detail::ZERO_ORD;      // 0x7f800000 (+0.0f)
static constexpr uint32_t ORD_POS2 = ORD_ZERO + 0x40000000u;        // +2.0f

static inline float evalErfCInv(uint32_t ord) {
  return as_if_erfcinvf_cr(asif_mc_u2f(tanherf_detail::ordToBits(ord)));
}

// Largest ordinal in `[ORD_ZERO, ORD_POS2]` with `erfcinvf(ord) >= C` (or `> C` if Strict).
static inline std::optional<uint32_t> searchErfCInvUpperGE(float C, bool Strict) {
  float fLo = evalErfCInv(ORD_ZERO); // +Inf
  if (Strict ? !(fLo > C) : !(fLo >= C)) return std::nullopt;
  uint32_t Lo = ORD_ZERO, Hi = ORD_POS2;
  while (Lo < Hi) {
    uint32_t Mid = Lo + ((Hi - Lo + 1u) >> 1);
    float fm = evalErfCInv(Mid);
    if (Strict ? (fm > C) : (fm >= C)) Lo = Mid;
    else Hi = Mid - 1u;
  }
  return Lo;
}

static inline Value *emitErfCInvOrdered(IRBuilder<> &B, Value *X,
                                        FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (P == FCmpInst::FCMP_ORD)
    return asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, ORD_POS2);

  // `SG` = largest ord with f(ord) > C; `IG` = largest ord with f(ord) >= C.
  auto SG = searchErfCInvUpperGE(C, /*Strict=*/true);
  auto IG = searchErfCInvUpperGE(C, /*Strict=*/false);
  switch (P) {
  case FCmpInst::FCMP_OGT:
    return SG ? asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, *SG)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OGE:
    return IG ? asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, *IG)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OLT:
    if (!IG) return asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, ORD_POS2);
    if (*IG >= ORD_POS2) return ConstantInt::getFalse(B.getContext());
    return asinacos_detail::emitClosedInterval(B, X, *IG + 1u, ORD_POS2);
  case FCmpInst::FCMP_OLE:
    if (!SG) return asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, ORD_POS2);
    if (*SG >= ORD_POS2) return ConstantInt::getFalse(B.getContext());
    return asinacos_detail::emitClosedInterval(B, X, *SG + 1u, ORD_POS2);
  case FCmpInst::FCMP_OEQ: {
    if (!IG) return ConstantInt::getFalse(B.getContext());
    uint32_t Lo = SG ? (*SG + 1u) : ORD_ZERO;
    return asinacos_detail::emitClosedInterval(B, X, Lo, *IG);
  }
  case FCmpInst::FCMP_ONE: {
    Value *Left  = SG ? asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, *SG) : nullptr;
    Value *Right = (!IG) ? asinacos_detail::emitClosedInterval(B, X, ORD_ZERO, ORD_POS2)
                         : (*IG < ORD_POS2 ? asinacos_detail::emitClosedInterval(B, X, *IG + 1u, ORD_POS2) : nullptr);
    if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
    if (!Left)  return Right;
    if (!Right) return Left;
    return B.CreateOr(Left, Right, "asif.erfcinv.one");
  }
  default:
    llvm_unreachable("expected ordered predicate");
  }
}

static inline Value *emitErfCInvCompare(IRBuilder<> &B, Value *X,
                                        FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  if (FCmpInst::isOrdered(P))    return emitErfCInvOrdered(B, X, P, C);
  Value *Inv = emitErfCInvOrdered(B, X, FCmpInst::getInversePredicate(P), C);
  return B.CreateNot(Inv, "asif.erfcinv.unord");
}

enum class Kind { Rcbrt, ErfCInv };

static inline bool matchCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "rcbrtf" || Name == "as_if_rcbrtf_cr") {
    if (Name == "rcbrtf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::Rcbrt; X = CI->getArgOperand(0); return true;
  }
  if (Name == "erfcinvf" || Name == "as_if_erfcinvf_cr") {
    if (Name == "erfcinvf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::ErfCInv; X = CI->getArgOperand(0); return true;
  }
  return false;
}

} // namespace rcbrt_detail

struct RcbrtPass : PassInfoMixin<RcbrtPass> {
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
      rcbrt_detail::Kind K = rcbrt_detail::Kind::Rcbrt;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (rcbrt_detail::matchCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (rcbrt_detail::matchCall(FC->getOperand(1), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = (K == rcbrt_detail::Kind::Rcbrt)
                     ? rcbrt_detail::emitRcbrtCompare(B, X, P, C)
                     : rcbrt_detail::emitErfCInvCompare(B, X, P, C);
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

#endif // AS_IF_LLVM_RCBRT_H
