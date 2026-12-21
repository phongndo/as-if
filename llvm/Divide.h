// Compare a singly used quotient with an interchange-format constant.
// Preserves the Boolean decision under nearest-even, gradual underflow.
// See docs/divide.md, DivideWide.lean and DivideResidual.lean.
#ifndef AS_IF_DIVIDE_H
#define AS_IF_DIVIDE_H

#include "Lowering.h"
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

enum class DivisionMethod { Widen, Residual, Bits, Difference };

// For RN(x / RN(y-x)) > 2^E, E = -1 or 0, the sign of
// (1+2^-E)*x-y decides the strict test once oriented by x > y.
// At equality RN(y-x) can be +0: the strict direction matters.
// See AsIf.Division.Difference.lower.
inline Value *differenceTest(IRBuilder<> &B, BinaryOperator &Div, int E) {
  auto *Sub = dyn_cast<BinaryOperator>(Div.getOperand(1));
  Value *X = Div.getOperand(0);
  if ((E != -1 && E != 0) || !Sub || Sub->getOpcode() != Instruction::FSub ||
      Sub->getOperand(1) != X || !Sub->hasOneUse() ||
      Sub->getFastMathFlags().any() || Sub->getMetadata(LLVMContext::MD_fpmath))
    return nullptr;
  Value *Y = Sub->getOperand(0);
  Type *T = X->getType();
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  Value *M = ConstantFP::get(T, E == -1 ? 3.0 : 2.0);
  Value *Z = B.CreateFMA(M, X, B.CreateFNeg(Y), {}, "asif.residual");
  Value *Reverse = B.CreateFCmpOGT(X, Y, "asif.reverse");
  Value *R = B.CreateSelect(Reverse, B.CreateFNeg(Z), Z, "asif.oriented");
  return B.CreateFCmpOGT(R, ConstantFP::getZero(T), "asif.above");
}

inline bool foldDivide(FCmpInst &Cmp, DivisionMethod Method) {
  auto P = Cmp.getPredicate();
  Value *LHS = Cmp.getOperand(0);
  auto *Threshold = dyn_cast<Constant>(Cmp.getOperand(1));
  if (!Threshold) {
    Threshold = dyn_cast<Constant>(LHS);
    if (!Threshold)
      return false;
    LHS = Cmp.getOperand(1);
    P = FCmpInst::getSwappedPredicate(P);
  }
  // C/C++ can promote a rounded float quotient for comparison to a
  // double. Check each precision's environment and require sole uses
  // for both instructions in the chain.
  auto *Ext = dyn_cast<FPExtInst>(LHS);
  if (Ext &&
      (!Ext->getSrcTy()->getScalarType()->isFloatTy() ||
       !Ext->getDestTy()->getScalarType()->isDoubleTy() || !Ext->hasOneUse() ||
       Ext->getFastMathFlags().any() || Ext->getMetadata(LLVMContext::MD_fpmath) ||
       Cmp.getFunction()->getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE()))
    return false;
  auto *Div = dyn_cast<BinaryOperator>(Ext ? Ext->getOperand(0) : LHS);
  if (!Div || Div->getOpcode() != Instruction::FDiv || !Div->hasOneUse() ||
      Div->getFastMathFlags().any() || Div->getMetadata(LLVMContext::MD_fpmath))
    return false;
  Type *T = Div->getType(), *Elt = T->getScalarType();
  bool UseFMA = Method != DivisionMethod::Widen;
  if ((UseFMA && !(Elt->isFloatTy() || Elt->isDoubleTy())) || oneLaneBF16(T))
    return false;
  if (T->isVectorTy())
    Threshold = Threshold->getSplatValue();
  auto *FP = dyn_cast_if_present<ConstantFP>(Threshold);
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
  if (Ext) {
    // Take the predecessor in the source comparison precision *before*
    // flooring. See Division.Promote.verified and its boundary tests.
    uint64_t U = C.bitcastToAPInt().getZExtValue();
    if (U < UINT64_C(0x3810000000000000) || U >= UINT64_C(0x47f0000000000000))
      return false;
    C = APFloat(APFloat::IEEEsingle(), APInt(32, (U >> 29) - UINT64_C(0x1c0000000)));
  }

  IRBuilder<> B(&Cmp);
  int E = C.getExactLog2();
  auto replace = [&](Value *Result) {
    Cmp.replaceAllUsesWith(Invert ? B.CreateNot(Result) : Result);
    Cmp.eraseFromParent();
    RecursivelyDeleteTriviallyDeadInstructions(LHS);
    return true;
  };
  if (Method == DivisionMethod::Difference) {
    Value *Result = differenceTest(B, *Div, E);
    return Result && replace(Result);
  }
  // Avoid introducing any bfloat arithmetic or bfloat comparisons:
  // they can lower via a conversion which flushes subnormals on x86.
  bool Scale = E != INT_MIN && E <= 0 && !Elt->isBFloatTy();
  bool Residual = UseFMA && !Scale;
  Type *Wide = Elt->isHalfTy() ? B.getFloatTy() : B.getDoubleTy();
  const fltSemantics &Sem = C.getSemantics();
  int K = int(APFloat::semanticsPrecision(Sem)) - ilogb(C);
  if (Residual && (K < 0 || K > -APFloat::semanticsMinExponent(Sem)))
    return false;
  if (!Scale && !Residual &&
      (Elt->isDoubleTy() ||
       Cmp.getFunction()->getDenormalMode(Wide->getFltSemantics()) !=
           DenormalMode::getIEEE()))
    return false;

  unsigned W = Elt->getScalarSizeInBits();
  Type *I = T->getWithNewType(B.getIntNTy(W));
  APInt Sign = APInt::getSignMask(W);
  Value *X = B.CreateBitCast(Div->getOperand(0), I);
  Value *Y = B.CreateBitCast(Div->getOperand(1), I);
  // Share the sign and magnitude choices, and the numerator when both
  // its unscaled and scaled versions feed a select.
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  if (Residual && !isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  Value *A = B.CreateBitCast(B.CreateXor(X, B.CreateAnd(Y, Sign)), T);
  Value *Magnitude = B.CreateAnd(Y, ~Sign);
  Value *D = B.CreateBitCast(Magnitude, T);
  if (Scale) {
    if (E) {
      APFloat R = scalbn(APFloat::getOne(C.getSemantics()), -E,
                         APFloat::rmNearestTiesToEven);
      A = B.CreateFMul(A, ConstantFP::get(T, R), "asif.scale");
    }
  } else if (Residual) {
    // Multiply the exact midpoint by 2^K to get the odd integer M+1.
    // M = C * 2^K is representable. The large-divisor branch scales
    // D exactly; in the other branch A may safely overflow.
    auto power = [&](int Exp) {
      return ConstantFP::get(T, scalbn(APFloat::getOne(Sem), Exp,
                                        APFloat::rmNearestTiesToEven));
    };
    APInt Cut = APInt(W, K + 1) << (APFloat::semanticsPrecision(Sem) - 1);
    Value *Small = B.CreateICmpULT(Magnitude, ConstantInt::get(I, Cut),
                                   "asif.small");
    A = B.CreateSelect(Small, B.CreateFMul(A, power(K)), A, "asif.u");
    APFloat M = scalbn(C, K, APFloat::rmNearestTiesToEven);
    M.changeSign();
    Value *Coefficient = ConstantFP::get(T, M);
    Value *Factor = D;
    if (Method == DivisionMethod::Bits) {
      // Use the original divisor in the FMA. For the comparison only,
      // subtract K from its exponent field unless the divisor is small.
      // No nowrap flags: an unselected subtraction can wrap at zero.
      C.changeSign();
      Coefficient = B.CreateSelect(Small, Coefficient, ConstantFP::get(T, C));
      APInt Delta = APInt(W, K) << (APFloat::semanticsPrecision(Sem) - 1);
      Value *Lower = B.CreateSub(Magnitude, ConstantInt::get(I, Delta));
      D = B.CreateBitCast(B.CreateSelect(Small, Magnitude, Lower), T);
    } else {
      D = B.CreateSelect(Small, D, B.CreateFMul(D, power(-K)), "asif.v");
      Factor = D;
    }
    A = B.CreateFMA(Coefficient, Factor, A, {}, "asif.residual");
  } else {
    Type *V = T->getWithNewType(Wide);
    APFloat M = divisionMidpoint(C, Wide->getFltSemantics());
    A = B.CreateFPExt(A, V);
    D = B.CreateFMul(B.CreateFPExt(D, V), ConstantFP::get(V, M), "asif.mid");
  }
  return replace(B.CreateFCmpOGT(A, D, "asif.above"));
}
} // namespace asif

#endif
