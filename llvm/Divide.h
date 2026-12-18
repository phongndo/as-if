// Compare a singly used quotient with an interchange-format constant.
// Preserves the Boolean decision under nearest-even, gradual underflow.
// See docs/divide.md and AsIf/Optimizations/DivideWide.lean.
#ifndef AS_IF_DIVIDE_H
#define AS_IF_DIVIDE_H

#include "llvm/ADT/APFloat.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/Transforms/Utils/Local.h"
#include <climits>

namespace asif {
using namespace llvm;

// For a normal C, the midpoint is C + 2^(ilogb(C)-precision).
// This also handles the finite/overflow boundary without adding infinity.
inline APFloat divisionMidpoint(APFloat C, const fltSemantics &Wide) {
  int E = ilogb(C) - int(APFloat::semanticsPrecision(C.getSemantics()));
  bool Loses;
  C.convert(Wide, APFloat::rmNearestTiesToEven, &Loses);
  assert(!Loses);
  C.add(scalbn(APFloat::getOne(Wide), E, APFloat::rmNearestTiesToEven),
        APFloat::rmNearestTiesToEven);
  return C;
}

inline bool foldDivide(FCmpInst &Cmp) {
  auto P = Cmp.getPredicate();
  Value *LHS = Cmp.getOperand(0);
  auto *K = dyn_cast<Constant>(Cmp.getOperand(1));
  if (!K) {
    K = dyn_cast<Constant>(LHS);
    if (!K)
      return false;
    LHS = Cmp.getOperand(1);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *Div = dyn_cast<BinaryOperator>(LHS);
  if (!Div || Div->getOpcode() != Instruction::FDiv || !Div->hasOneUse() ||
      Div->getFastMathFlags().any() || Div->getMetadata(LLVMContext::MD_fpmath) ||
      isa<ScalableVectorType>(LHS->getType()))
    return false;
  Type *T = Div->getType(), *Elt = T->getScalarType();
  if (T->isVectorTy())
    K = K->getSplatValue();
  auto *FP = dyn_cast_if_present<ConstantFP>(K);
  if (!FP)
    return false;
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;
  APFloat C = FP->getValueAPF();
  if (C.isNegative() || C.isNaN())
    return false;
  if (P == FCmpInst::FCMP_OGE)
    C.next(/*nextDown=*/true);
  if (!C.isNormal() || C.isNegative())
    return false;

  IRBuilder<> B(&Cmp);
  int E = C.getExactLog2();
  // Avoid introducing any bfloat arithmetic or bfloat comparisons:
  // they can lower via a conversion which flushes subnormals on x86.
  bool Scale = E != INT_MIN && E <= 0 && !Elt->isBFloatTy();
  Type *Wide = Elt->isHalfTy() ? B.getFloatTy() : B.getDoubleTy();
  if (!Scale && (Elt->isDoubleTy() ||
                 Cmp.getFunction()->getDenormalMode(Wide->getFltSemantics()) !=
                     DenormalMode::getIEEE()))
    return false;

  unsigned W = Elt->getScalarSizeInBits();
  Type *I = T->getWithNewType(B.getIntNTy(W));
  APInt Sign = APInt::getSignMask(W);
  auto *X = B.CreateBitCast(Div->getOperand(0), I);
  Value *Y = B.CreateBitCast(Div->getOperand(1), I);
  // Two reads (sign and magnitude) must share a single choice.
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  Value *A = B.CreateBitCast(B.CreateXor(X, B.CreateAnd(Y, Sign)), T);
  Value *D = B.CreateBitCast(B.CreateAnd(Y, ~Sign), T);
  if (Scale) {
    if (E) {
      APFloat R = scalbn(APFloat::getOne(C.getSemantics()), -E,
                         APFloat::rmNearestTiesToEven);
      A = B.CreateFMul(A, ConstantFP::get(T, R), "asif.scale");
    }
  } else {
    Type *V = T->getWithNewType(Wide);
    APFloat M = divisionMidpoint(C, Wide->getFltSemantics());
    A = B.CreateFPExt(A, V);
    D = B.CreateFMul(B.CreateFPExt(D, V), ConstantFP::get(V, M), "asif.mid");
  }
  Value *Result = B.CreateFCmpOGT(A, D, "asif.above");
  if (Invert)
    Result = B.CreateNot(Result);
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(Div);
  return true;
}
} // namespace asif

#endif
