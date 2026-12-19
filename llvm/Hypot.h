// Exact elimination of hypotf/hypot in IEEE-754 comparisons.
//
// Binary32 (hypotf): branchless exact binary64 Sterbenz split, grounded in
//   AsIf/Optimizations/HypotCompare.lean (hypot_lt_iff, hypot_le_iff,
//   sterbenz_split). Covers every finite positive threshold (including
//   subnormals and FLT_MAX) with zero branches and zero libm calls, enabling
//   full auto-vectorization under -fno-fast-math.
//
// Binary64 (hypot): guarded 2-FMA fast path with cold fallback to the
//   original hypot call, grounded in AsIf/Optimizations/HypotCompare.lean
//   (fma2_uniform_guard). Exact across all IEEE-754 bit patterns including
//   NaNs, +-Inf (hypot(+-Inf, NaN) = +Inf), signed zeros, and Pythagorean ties.
#ifndef AS_IF_LLVM_HYPOT_H
#define AS_IF_LLVM_HYPOT_H

#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Local.h"
#include <cstdint>
#include <cmath>
#include <cstring>

namespace asif {
using namespace llvm;

namespace hypot_detail {

static inline uint32_t f32Bits(const APFloat &F) {
  return static_cast<uint32_t>(F.bitcastToAPInt().getZExtValue());
}

static inline uint64_t f64Bits(const APFloat &F) {
  return F.bitcastToAPInt().getZExtValue();
}

static inline double bitsToF64(uint64_t U) {
  double D;
  std::memcpy(&D, &U, sizeof(D));
  return D;
}

static inline float bitsToF32(uint32_t U) {
  float F;
  std::memcpy(&F, &U, sizeof(F));
  return F;
}

// Round exact integer M^2 * 2^(2*em) to binary64 RN-even using 128-bit APInt
// (zero double-rounding).
static inline double roundM2ToF64(uint64_t M, int Em) {
  APInt MA(128, M);
  APInt M2 = MA * MA;
  unsigned Msb = M2.getActiveBits() - 1;
  int Exp2 = static_cast<int>(Msb) + 2 * Em;
  int Shift = static_cast<int>(Msb) - 52;
  uint64_t Sig = 0;
  if (Shift <= 0) {
    Sig = M2.getZExtValue() << (-Shift);
  } else {
    APInt Q = M2.lshr(static_cast<unsigned>(Shift));
    Sig = Q.getZExtValue();
    APInt Rem = M2.trunc(static_cast<unsigned>(Shift));
    APInt Half = APInt::getSignedMinValue(static_cast<unsigned>(Shift));
    if (Rem.ugt(Half) || (Rem == Half && (Sig & 1ULL))) {
      Sig += 1ULL;
      if (Sig == (1ULL << 53)) {
        Sig >>= 1;
        Exp2 += 1;
      }
    }
  }
  uint64_t Bits = (static_cast<uint64_t>(Exp2 + 1023) << 52) |
                  (Sig & ((1ULL << 52) - 1ULL));
  return bitsToF64(Bits);
}

static inline CallInst *matchHypotCall(Value *V, bool &IsF32) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!CI || !CI->hasOneUse() || CI->arg_size() != 2 ||
      CI->hasOperandBundles() || CI->isMustTailCall() || CI->isNoBuiltin() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getFastMathFlags().any() ||
      CI->getMetadata(LLVMContext::MD_fpmath))
    return nullptr;
  // Require memory(none) + willreturn + nounwind (as emitted under -fno-math-errno)
  // so we never drop errno writes, exceptions, or non-termination.
  if (!CI->doesNotAccessMemory() || !CI->willReturn() || !CI->doesNotThrow())
    return nullptr;
  Function *Callee = CI->getCalledFunction();
  if (!Callee)
    return nullptr;
  Type *Ty = CI->getType();
  if (CI->getArgOperand(0)->getType() != Ty ||
      CI->getArgOperand(1)->getType() != Ty)
    return nullptr;
  StringRef Name = Callee->getName();
  if (Ty->isFloatTy() && Name == "hypotf") {
    IsF32 = true;
    return CI;
  }
  if (Ty->isDoubleTy() && Name == "hypot") {
    IsF32 = false;
    return CI;
  }
  return nullptr;
}

// Emit branchless exact binary32 `hypot(x, y) < r` (Inclusive=false) or
// `hypot(x, y) <= r` (Inclusive=true) for finite positive r (0 < rb < Inf).
static inline Value *emitF32UpperBound(IRBuilder<> &B, Value *X, Value *Y,
                                       uint32_t Rb, bool Inclusive) {
  Type *F32 = B.getFloatTy();
  Type *F64 = B.getDoubleTy();
  float RVal = bitsToF32(Rb);
  double M;
  if (!Inclusive) {
    double PrevR = static_cast<double>(bitsToF32(Rb - 1u));
    M = 0.5 * (static_cast<double>(RVal) + PrevR);
  } else {
    uint32_t Re = (Rb >> 23) & 0xffu;
    double Ulp = (Re == 0u) ? static_cast<double>(bitsToF32(1u))
                            : std::ldexp(1.0, static_cast<int>(Re) - 127 - 23);
    M = static_cast<double>(RVal) + 0.5 * Ulp;
  }
  double M2 = M * M; // Exact in binary64 (<= 50 bits)!

  Value *Ax = B.CreateUnaryIntrinsic(Intrinsic::fabs, X, nullptr, "asif.ax");
  Value *Ay = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y, nullptr, "asif.ay");
  Constant *RC = ConstantFP::get(F32, APFloat(RVal));
  FCmpInst::Predicate BoxPred =
      Inclusive ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_OLT;
  Value *InBox = B.CreateAnd(B.CreateFCmp(BoxPred, Ax, RC, "asif.bx"),
                             B.CreateFCmp(BoxPred, Ay, RC, "asif.by"),
                             "asif.box");

  Value *DX = B.CreateFPExt(X, F64, "asif.dx");
  Value *DY = B.CreateFPExt(Y, F64, "asif.dy");
  Value *X2 = B.CreateFMul(DX, DX, "asif.x2");
  Value *Y2 = B.CreateFMul(DY, DY, "asif.y2");
  Value *XGeY = B.CreateFCmpOGE(X2, Y2, "asif.xgey");
  Value *A2 = B.CreateSelect(XGeY, X2, Y2, "asif.a2");
  Value *B2 = B.CreateSelect(XGeY, Y2, X2, "asif.b2");

  Constant *M2C = ConstantFP::get(F64, APFloat(M2));
  Value *TwoA2 = B.CreateFAdd(A2, A2, "asif.2a2");
  Value *Small = B.CreateFCmpOLT(TwoA2, M2C, "asif.small");
  Value *Diff = B.CreateFSub(M2C, A2, "asif.diff");
  // Tie-to-even parity:
  //   '< r':  odd r -> tie rounds down to r-1 (true -> ole); even r -> false (olt)
  //   '<= r': even r -> tie rounds down to r (true -> ole);  odd r -> false (olt)
  bool TiePasses = Inclusive ? ((Rb & 1u) == 0u) : ((Rb & 1u) != 0u);
  Value *CmpB = B.CreateFCmp(
      TiePasses ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_OLT, B2, Diff, "asif.b");
  return B.CreateAnd(InBox, B.CreateOr(Small, CmpB, "asif.in"), "asif.hypot");
}

// Compute ordered validity of hypot(x, y): true iff !(NaN) OR (at least one +-Inf),
// because IEEE-754-2019 specifies hypot(+-Inf, NaN) = +Inf.
static inline Value *emitHypotOrdered(IRBuilder<> &B, Value *X, Value *Y) {
  Type *Ty = X->getType();
  Value *Ax = B.CreateUnaryIntrinsic(Intrinsic::fabs, X, nullptr, "asif.vax");
  Value *Ay = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y, nullptr, "asif.vay");
  Constant *Inf = ConstantFP::getInfinity(Ty);
  Value *AnyInf = B.CreateOr(B.CreateFCmpOEQ(Ax, Inf),
                             B.CreateFCmpOEQ(Ay, Inf), "asif.anyinf");
  Value *BothOrd = B.CreateFCmpORD(X, Y, "asif.ord");
  return B.CreateOr(AnyInf, BothOrd, "asif.hord");
}

static inline bool foldHypotF32(FCmpInst &Cmp, CallInst *CI,
                                FCmpInst::Predicate P, const APFloat &R) {
  if (R.isNaN())
    return false;
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OLE &&
      P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;

  uint32_t Rb = f32Bits(R);
  // Only rewrite finite positive thresholds (0 < r < +Inf) here; negative/zero/Inf
  // thresholds are already trivial or rare.
  if ((Rb >> 31) != 0 || Rb == 0u || Rb >= 0x7f800000u)
    return false;

  IRBuilder<> B(&Cmp);
  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");

  Value *Res = nullptr;
  if (P == FCmpInst::FCMP_OLT) {
    Res = emitF32UpperBound(B, X, Y, Rb, /*Inclusive=*/false);
  } else if (P == FCmpInst::FCMP_OLE) {
    Res = emitF32UpperBound(B, X, Y, Rb, /*Inclusive=*/true);
  } else if (P == FCmpInst::FCMP_OGT) {
    Value *Le = emitF32UpperBound(B, X, Y, Rb, /*Inclusive=*/true);
    Res = B.CreateAnd(emitHypotOrdered(B, X, Y), B.CreateNot(Le), "asif.gt");
  } else { // FCMP_OGE
    Value *Lt = emitF32UpperBound(B, X, Y, Rb, /*Inclusive=*/false);
    Res = B.CreateAnd(emitHypotOrdered(B, X, Y), B.CreateNot(Lt), "asif.ge");
  }
  if (Invert)
    Res = B.CreateNot(Res, "asif.inv");
  Cmp.replaceAllUsesWith(Res);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(CI);
  return true;
}

static inline bool foldHypotF64(FCmpInst &Cmp, CallInst *CI,
                                FCmpInst::Predicate P, const APFloat &R) {
  if (R.isNaN())
    return false;
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OLE &&
      P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;

  uint64_t Rb = f64Bits(R);
  if ((Rb >> 63) != 0 || Rb == 0ULL || Rb >= 0x7ff0000000000000ULL)
    return false;
  int Re = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1023;
  // Safe non-overflow/non-underflow range matching GuardParams .binary64.
  if (Re < -450 || Re > 500)
    return false;

  bool Upper = (P == FCmpInst::FCMP_OLT || P == FCmpInst::FCMP_OLE);
  // For OLT / OGE use midpoint below r; for OLE / OGT use midpoint above r.
  bool UseAbove = (P == FCmpInst::FCMP_OLE || P == FCmpInst::FCMP_OGT);
  uint64_t Rm = Rb & ((1ULL << 52) - 1ULL);
  uint64_t M;
  int Em;
  if (!UseAbove) {
    if (Rm == 0ULL) {
      M = (1ULL << 54) - 1ULL;
      Em = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1077;
    } else {
      M = 2ULL * ((1ULL << 52) | Rm) - 1ULL;
      Em = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1076;
    }
  } else {
    M = 2ULL * ((1ULL << 52) | Rm) + 1ULL;
    Em = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1076;
  }
  double Cut = roundM2ToF64(M, Em);
  double Eps = std::ldexp(1.0, 2 * Re - 49);

  // Move CI immediately before Cmp? We clone/move CI into the cold fallback block!
  IRBuilder<> B(&Cmp);
  Type *F64 = B.getDoubleTy();
  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");

  Value *Ax = B.CreateUnaryIntrinsic(Intrinsic::fabs, X, nullptr, "asif.ax");
  Value *Ay = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y, nullptr, "asif.ay");
  Constant *RC = ConstantFP::get(F64, R);
  FCmpInst::Predicate BoxPred =
      UseAbove ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_OLT;
  Value *InBox = B.CreateAnd(B.CreateFCmp(BoxPred, Ax, RC, "asif.bx"),
                             B.CreateFCmp(BoxPred, Ay, RC, "asif.by"),
                             "asif.box");
  Value *T = B.CreateFMA(X, X, ConstantFP::get(F64, APFloat(-Cut)), {}, "asif.t");
  Value *D = B.CreateFMA(Y, Y, T, {}, "asif.d");
  Value *AD = B.CreateUnaryIntrinsic(Intrinsic::fabs, D, nullptr, "asif.ad");
  Value *Amb = B.CreateAnd(
      InBox, B.CreateFCmpOLE(AD, ConstantFP::get(F64, APFloat(Eps)), "asif.near"),
      "asif.amb");

  Value *FastLt = B.CreateAnd(
      InBox, B.CreateFCmpOLT(D, ConstantFP::getZero(F64), "asif.dneg"),
      "asif.fast.lt");
  Value *FastRes = FastLt;
  if (!Upper) {
    FastRes = B.CreateAnd(emitHypotOrdered(B, X, Y), B.CreateNot(FastLt),
                          "asif.fast.gt");
  }
  if (Invert)
    FastRes = B.CreateNot(FastRes, "asif.fast.inv");

  // Split block at Cmp so CI runs ONLY inside the cold fallback block (~10^-14 rate).
  BasicBlock *EntryBB = Cmp.getParent();
  MDNode *Weights =
      MDBuilder(Cmp.getContext()).createBranchWeights(1, 1048576);
  Instruction *ThenTerm =
      SplitBlockAndInsertIfThen(Amb, &Cmp, /*Unreachable=*/false, Weights);
  BasicBlock *SlowBB = ThenTerm->getParent();
  SlowBB->setName("asif.hypot.slow");
  BasicBlock *MergeBB = Cmp.getParent();
  MergeBB->setName("asif.hypot.merge");

  // Move original hypot call into the cold block and use frozen X, Y.
  CI->moveBefore(ThenTerm->getIterator());
  CI->setArgOperand(0, X);
  CI->setArgOperand(1, Y);
  IRBuilder<> SB(ThenTerm);
  FCmpInst::Predicate OrigP = Invert ? FCmpInst::getInversePredicate(P) : P;
  Value *SlowRes = SB.CreateFCmp(OrigP, CI, RC, "asif.slow.cmp");

  IRBuilder<> MB(&Cmp);
  PHINode *Phi = MB.CreatePHI(Cmp.getType(), 2, "asif.hypot.res");
  Phi->addIncoming(FastRes, EntryBB);
  Phi->addIncoming(SlowRes, SlowBB);

  Cmp.replaceAllUsesWith(Phi);
  Cmp.eraseFromParent();
  return true;
}

} // namespace hypot_detail

static inline bool foldHypot(FCmpInst &Cmp) {
  Function *F = Cmp.getFunction();
  if (F->getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
      F->getDenormalMode(APFloat::IEEEdouble()) != DenormalMode::getIEEE())
    return false;
  FCmpInst::Predicate P = Cmp.getPredicate();
  bool IsF32 = false;
  CallInst *CI = hypot_detail::matchHypotCall(Cmp.getOperand(0), IsF32);
  Value *Other = Cmp.getOperand(1);
  if (!CI) {
    CI = hypot_detail::matchHypotCall(Other, IsF32);
    if (!CI)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *C = dyn_cast<ConstantFP>(Other);
  if (!C)
    return false;
  if (IsF32)
    return hypot_detail::foldHypotF32(Cmp, CI, P, C->getValueAPF());
  return hypot_detail::foldHypotF64(Cmp, CI, P, C->getValueAPF());
}

} // namespace asif

#endif // AS_IF_LLVM_HYPOT_H
