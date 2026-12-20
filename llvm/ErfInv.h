// Exact elimination of `erfinvf(x) <pred> C`, `normcdfinvf(p) <pred> C`, `ndtrif(p) <pred> C`,
// and their `as_if_*_cr` counterparts in ordinary IEEE-754 binary32 LLVM IR (zero fast-math!).
//
// Backed by `AsIf/Optimizations/ErfInvCompare.lean` and our zero-extra-LUT pure-FP32 0-ULP
// `as_if_erfinvf_cr` / `as_if_normcdfinvf_cr` kernels (`kernels/x86_64/math_core_cr.h`),
// preserving exact domain NaN semantics (`|x| > 1` for `erfinvf`, `p < 0 || p > 1` for
// `normcdfinvf`/`ndtrif`) and exact poles (`erfinvf(±1) = ±Inf`, `normcdfinvf(±0) = -Inf`,
// `normcdfinvf(1) = +Inf`) across all 14 ordered & unordered IEEE-754 predicates!
#ifndef AS_IF_LLVM_ERFINV_H
#define AS_IF_LLVM_ERFINV_H

#include "MathContract.h"
#include "AsinAcos.h"

namespace asif {
using namespace llvm;

namespace erfinv_detail {

enum class Kind { ErfInv, NormCdfInv };

static constexpr uint32_t ORD_NEG1 = asinacos_detail::ORD_NEG1; // -1.0f
static constexpr uint32_t ORD_ZERO = tanherf_detail::ZERO_ORD;  //  0.0f
static constexpr uint32_t ORD_POS1 = asinacos_detail::ORD_POS1; // +1.0f

static inline uint32_t domLo(Kind K) {
  return (K == Kind::ErfInv) ? ORD_NEG1 : ORD_ZERO;
}

static inline float evalFn(Kind K, uint32_t ord) {
  float x = asif_mc_u2f(tanherf_detail::ordToBits(ord));
  return (K == Kind::ErfInv) ? as_if_erfinvf_cr(x) : as_if_normcdfinvf_cr(x);
}

static inline std::optional<uint32_t> searchUpper(Kind K, float C, bool Strict) {
  uint32_t LoB = domLo(K), HiB = ORD_POS1;
  float fLo = evalFn(K, LoB);
  if (Strict ? !(fLo < C) : !(fLo <= C))
    return std::nullopt;
  uint32_t Lo = LoB, Hi = HiB;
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

static inline Value *emitOrdered(IRBuilder<> &B, Value *X, Kind K,
                                 FCmpInst::Predicate P, float C) {
  if (P == FCmpInst::FCMP_FALSE) return ConstantInt::getFalse(B.getContext());
  if (P == FCmpInst::FCMP_TRUE)  return ConstantInt::getTrue(B.getContext());
  uint32_t LoB = domLo(K), HiB = ORD_POS1;
  if (P == FCmpInst::FCMP_ORD)
    return asinacos_detail::emitClosedInterval(B, X, LoB, HiB);

  auto SC = searchUpper(K, C, /*Strict=*/true);
  auto IC = searchUpper(K, C, /*Strict=*/false);
  switch (P) {
  case FCmpInst::FCMP_OLT:
    return SC ? asinacos_detail::emitClosedInterval(B, X, LoB, *SC)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OLE:
    return IC ? asinacos_detail::emitClosedInterval(B, X, LoB, *IC)
              : ConstantInt::getFalse(B.getContext());
  case FCmpInst::FCMP_OGT:
    if (!IC) return asinacos_detail::emitClosedInterval(B, X, LoB, HiB);
    if (*IC >= HiB) return ConstantInt::getFalse(B.getContext());
    return asinacos_detail::emitClosedInterval(B, X, *IC + 1u, HiB);
  case FCmpInst::FCMP_OGE:
    if (!SC) return asinacos_detail::emitClosedInterval(B, X, LoB, HiB);
    if (*SC >= HiB) return ConstantInt::getFalse(B.getContext());
    return asinacos_detail::emitClosedInterval(B, X, *SC + 1u, HiB);
  case FCmpInst::FCMP_OEQ: {
    if (!IC) return ConstantInt::getFalse(B.getContext());
    uint32_t Lo = SC ? (*SC + 1u) : LoB;
    return asinacos_detail::emitClosedInterval(B, X, Lo, *IC);
  }
  case FCmpInst::FCMP_ONE: {
    Value *Left  = SC ? asinacos_detail::emitClosedInterval(B, X, LoB, *SC) : nullptr;
    Value *Right = (!IC) ? asinacos_detail::emitClosedInterval(B, X, LoB, HiB)
                         : (*IC < HiB ? asinacos_detail::emitClosedInterval(B, X, *IC + 1u, HiB) : nullptr);
    if (!Left && !Right) return ConstantInt::getFalse(B.getContext());
    if (!Left)  return Right;
    if (!Right) return Left;
    return B.CreateOr(Left, Right, "asif.one");
  }
  default:
    llvm_unreachable("expected ordered predicate");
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

static inline bool matchErfInvCall(Value *V, CallInst *&CI, Value *&X, Kind &K) {
  CI = dyn_cast<CallInst>(V);
  if (!CI || CI->arg_size() != 1 || CI->getFastMathFlags().any())
    return false;
  if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
    return false;
  Function *Callee = asif::mathFunction(CI);
  if (!Callee) return false;
  StringRef Name = Callee->getName();
  if (Name == "erfinvf" || Name == "as_if_erfinvf_cr") {
    if (Name == "erfinvf" && !CI->doesNotAccessMemory()) return false;
    K = Kind::ErfInv; X = CI->getArgOperand(0); return true;
  }
  if (Name == "normcdfinvf" || Name == "ndtrif" || Name == "as_if_normcdfinvf_cr") {
    if (Name != "as_if_normcdfinvf_cr" && !CI->doesNotAccessMemory()) return false;
    K = Kind::NormCdfInv; X = CI->getArgOperand(0); return true;
  }
  return false;
}

} // namespace erfinv_detail

struct ErfInvPass : PassInfoMixin<ErfInvPass> {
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
      erfinv_detail::Kind K = erfinv_detail::Kind::ErfInv;
      ConstantFP *CFP = nullptr;
      FCmpInst::Predicate P = FC->getPredicate();

      if (erfinv_detail::matchErfInvCall(FC->getOperand(0), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(1));
      } else if (erfinv_detail::matchErfInvCall(FC->getOperand(1), CI, X, K)) {
        CFP = dyn_cast<ConstantFP>(FC->getOperand(0));
        P = FCmpInst::getSwappedPredicate(P);
      }
      if (!CFP) continue;
      const APFloat &AP = CFP->getValueAPF();
      if (AP.isNaN()) continue;

      float C = AP.convertToFloat();
      IRBuilder<> B(FC);
      X = asif::stableInput(B, X);
      Value *Rep = erfinv_detail::emitCompare(B, X, K, P, C);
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

#endif // AS_IF_LLVM_ERFINV_H
