// Repeated division of a fixed numerator, with each quotient used as
// the next denominator. See AsIf.Optimizations.ReciprocalCycle.
#ifndef AS_IF_RECIPROCAL_CYCLE_H
#define AS_IF_RECIPROCAL_CYCLE_H

#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/ValueHandle.h"

namespace asif {
using namespace llvm;

struct ReciprocalCyclePass : OptionalPassInfoMixin<ReciprocalCyclePass> {
private:
  static BinaryOperator *division(Value *I, Constant *C) {
    auto *B = dyn_cast<BinaryOperator>(I);
    if (!B || B->getOpcode() != Instruction::FDiv || B->getOperand(0) != C ||
        B->getFastMathFlags().any() || B->getMetadata(LLVMContext::MD_fpmath))
      return nullptr;
    return B;
  }

  // First nonnegative input for which the second division yields
  // infinity. Zero maps to zero after two steps, infinity to infinity.
  // Negating either input only changes signs. Use target arithmetic.
  static std::optional<APFloat> cutoff(APFloat A) {
    A.clearSign();
    auto &S = A.getSemantics();
    unsigned W = APFloat::semanticsSizeInBits(S);
    uint64_t L = 0, H = APFloat::getInf(S).bitcastToAPInt().getZExtValue();
    auto at = [&](uint64_t I) { return APFloat(S, APInt(W, I)); };
    auto step = [&](const APFloat &D) {
      APFloat Q = A;
      Q.divide(D, APFloat::rmNearestTiesToEven);
      return Q;
    };
    while (H - L > 1) {
      uint64_t M = L + (H - L) / 2;
      if (step(step(at(M))).isInfinity())
        H = M;
      else
        L = M;
    }
    // The first magnitude can only decrease on this suffix. When
    // it is already zero, no correction is necessary.
    if (step(at(H)).isZero())
      return std::nullopt;
    return at(H);
  }

  static bool fold(BinaryOperator &Outer) {
    auto *C = dyn_cast<Constant>(Outer.getOperand(0));
    if (!C || !division(&Outer, C))
      return false;
    Type *T = Outer.getType();
    Type *E = T->getScalarType();
    // A new scalar bfloat freeze can introduce a flushing narrowing
    // even before a shared first quotient (reciprocal_cycle_bf16.ll).
    if (isa<ScalableVectorType>(T) ||
        !(E->isFloatTy() || E->isDoubleTy() || E->isHalfTy()))
      return false;
    auto *F = Outer.getFunction();
    if (F->getDenormalMode(E->getFltSemantics()) != DenormalMode::getIEEE() ||
        (E->isHalfTy() &&
         F->getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE()))
      return false;
    auto *A = dyn_cast_if_present<ConstantFP>(
        T->isVectorTy() ? C->getSplatValue() : C);
    if (!A || !A->getValueAPF().isFiniteNonZero())
      return false;

    // Work from the outer end even when blocks are out of order.
    if (Outer.hasOneUse() && division(*Outer.user_begin(), C))
      return false;
    SmallVector<BinaryOperator *, 4> Chain{&Outer};
    while (auto *D = division(Chain.back()->getOperand(1), C)) {
      // Unreachable blocks may contain cycles without a phi. A cycle
      // below Outer has a second use at its entry, so the use check
      // stops us there. A return to Outer must be rejected explicitly.
      if (D == &Outer)
        return false;
      Chain.push_back(D);
      if (!D->hasOneUse())
        break;
    }
    if (Chain.size() < 3)
      return false;

    // The first and second quotients dominate Outer. Only odd lengths
    // need the guard, even when a shared result ends our walk.
    auto *First = Chain.back();
    bool Odd = Chain.size() % 2;
    Value *Result = Odd ? First : Chain[Chain.size() - 2];
    if (Odd) {
      if (auto Cut = cutoff(A->getValueAPF())) {
        Value *X = First->getOperand(1);
        if (!isGuaranteedNotToBeUndefOrPoison(X)) {
          // Use the same choice at both the first divide and the cut.
          X = IRBuilder<>(First).CreateFreeze(X, "asif.den");
          First->setOperand(1, X);
        }
        IRBuilder<> B(&Outer);
        auto *Limit = ConstantFP::get(T, *Cut);
        auto *Hit = B.CreateFCmpOGE(B.CreateFAbs(X), Limit, "asif.overflow");
        auto *Zero = B.CreateBinaryIntrinsic(Intrinsic::copysign,
                                             ConstantFP::getZero(T), First);
        Result = B.CreateSelect(Hit, Zero, First, "asif.cycle");
      }
    }
    Outer.replaceAllUsesWith(Result);
    for (auto *D : Chain) {
      if (!D->use_empty() || D == Result)
        break;
      D->eraseFromParent();
    }
    return true;
  }

public:
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    if (F.hasFnAttribute(Attribute::StrictFP))
      return PreservedAnalyses::all();
    SmallVector<WeakVH> Work;
    for (Instruction &I : instructions(F))
      if (I.getOpcode() == Instruction::FDiv)
        Work.push_back(&I);

    bool Changed = false;
    for (Value *V : llvm::reverse(Work))
      if (auto *B = dyn_cast_if_present<BinaryOperator>(V))
        Changed |= fold(*B);
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

} // namespace asif
#endif
