// Exact elimination of hypotf/hypot (2D and 3D) in IEEE-754 comparisons.
//
// Binary32 2D (hypotf):
//   - Vectorizable / value-producing compares (constant OR runtime threshold r):
//     branchless exact binary64 Sterbenz split (AsIf/Optimizations/HypotCompare.lean:
//     hypot_lt_iff, hypot_le_iff, sterbenz_split). Covers every binary32 threshold
//     (including subnormals, FLT_MAX, +-0, +-Inf, NaN for runtime r) with zero
//     branches and zero libm calls, enabling full AVX-512 auto-vectorization under
//     strict -fno-fast-math -ffp-contract=off.
//   - Scalar branch-conditioned compares (`if (hypotf(x, y) < r) { ... }`) with
//     constant r in safe exponent range [-50, 60]:
//     boxless 2-FMA guarded fast path (2 FP32 FMAs + 1 never-taken cold branch to
//     exact binary64 Sterbenz, zero libm calls, zero bounding-box branch mispredicts).
//
// Binary64 2D (hypot) & 3D (hypot3f / hypot3 / std::hypot 3-arg):
//   - Boxless 2-FMA / 3-FMA guarded fast path with cold fallback to the original
//     call (AsIf/Optimizations/HypotCompare.lean: fma2_uniform_guard,
//     fma3_residual_error), supporting both constant and runtime binary64 thresholds.
//   - Exact across all IEEE-754 bit patterns including NaNs, +-Inf
//     (hypot(+-Inf, NaN) = +Inf), signed zeros, subnormals, and Pythagorean ties.
#ifndef AS_IF_LLVM_HYPOT_H
#define AS_IF_LLVM_HYPOT_H

#include "MathContract.h"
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
#include <cmath>
#include <cstdint>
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

struct HypotMatch {
  CallInst *CI = nullptr;
  bool IsF32 = false;
  bool Is3D = false;
};

static inline HypotMatch matchHypotCall(Value *V) {
  auto *CI = dyn_cast<CallInst>(V);
  if (!CI || !CI->hasOneUse() || CI->hasOperandBundles() ||
      CI->isMustTailCall() || CI->isNoBuiltin() ||
      CI->hasFnAttr(Attribute::StrictFP) || CI->getFastMathFlags().any() ||
      CI->getMetadata(LLVMContext::MD_fpmath))
    return {};
  // Require memory(none) + willreturn + nounwind (as emitted under -fno-math-errno)
  // so we never drop errno writes, exceptions, or non-termination.
  if (!CI->doesNotAccessMemory() || !CI->willReturn() || !CI->doesNotThrow())
    return {};
  Function *Callee = asif::mathFunction(CI);
  if (!Callee)
    return {};
  Type *Ty = CI->getType();
  StringRef Name = Callee->getName();
  if (CI->arg_size() == 2) {
    if (CI->getArgOperand(0)->getType() != Ty ||
        CI->getArgOperand(1)->getType() != Ty)
      return {};
    if (Ty->isFloatTy() && Name == "hypotf")
      return {CI, /*IsF32=*/true, /*Is3D=*/false};
    if (Ty->isDoubleTy() && Name == "hypot")
      return {CI, /*IsF32=*/false, /*Is3D=*/false};
  } else if (CI->arg_size() == 3) {
    if (CI->getArgOperand(0)->getType() != Ty ||
        CI->getArgOperand(1)->getType() != Ty ||
        CI->getArgOperand(2)->getType() != Ty)
      return {};
    if (Ty->isFloatTy() && (Name == "hypot3f" || Name == "_ZSt5hypotfff"))
      return {CI, /*IsF32=*/true, /*Is3D=*/true};
    if (Ty->isDoubleTy() && (Name == "hypot3" || Name == "_ZSt5hypotddd"))
      return {CI, /*IsF32=*/false, /*Is3D=*/true};
  }
  return {};
}

// Ordered validity of hypot(x, y): true iff both ordered OR at least one +-Inf
// (IEEE-754-2019 specifies hypot(+-Inf, NaN) = +Inf).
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

// Branchless exact binary32 `hypot(x, y) < r` (Inclusive=false) or `<= r`
// (Inclusive=true) for constant finite positive r (0 < rb < Inf).
static inline Value *emitF32UpperBoundConst(IRBuilder<> &B, Value *X, Value *Y,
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
  bool TiePasses = Inclusive ? ((Rb & 1u) == 0u) : ((Rb & 1u) != 0u);
  Value *CmpB = B.CreateFCmp(
      TiePasses ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_OLT, B2, Diff, "asif.b");
  return B.CreateAnd(InBox, B.CreateOr(Small, CmpB, "asif.in"), "asif.hypot");
}

// Branchless exact binary32 `hypot(x, y) < r` (Inclusive=false) or `<= r`
// (Inclusive=true) for ANY runtime binary32 threshold r (all 2^32 bit patterns,
// including subnormals, FLT_MAX, +-0, negative, +-Inf, NaN). All r-only ops
// are pure so LLVM LICM hoists them out of loops automatically!
static inline Value *emitF32UpperBoundRuntime(IRBuilder<> &B, Value *X,
                                              Value *Y, Value *R,
                                              bool Inclusive) {
  Type *F32 = B.getFloatTy();
  Type *F64 = B.getDoubleTy();
  Type *I32 = B.getInt32Ty();

  Value *Rb = B.CreateBitCast(R, I32, "asif.rb");
  Constant *One32 = ConstantInt::get(I32, 1u);
  Constant *Inf32 = ConstantInt::get(I32, 0x7f800000u);
  Constant *FltMax32 = ConstantInt::get(I32, 0x7f7fffffu);
  Constant *OneF32Bits = ConstantInt::get(I32, 0x3f800000u);

  // Finite positive r iff 1 <= rb <= 0x7f7fffff, i.e., (rb - 1) <_u 0x7f7fffff.
  Value *RPosFin = B.CreateICmpULT(B.CreateSub(Rb, One32), FltMax32, "asif.rpf");
  Value *RIsPosInf = B.CreateICmpEQ(Rb, Inf32, "asif.rinf");
  Value *SafeRb = B.CreateSelect(RPosFin, Rb, OneF32Bits, "asif.srb");
  Value *SafeR = B.CreateBitCast(SafeRb, F32);
  Value *DR = B.CreateFPExt(SafeR, F64, "asif.dr");

  // FLT_MAX + 0.5*ulp(FLT_MAX) = (2^25 - 1) * 2^103; its square is exact in binary64!
  const double MOver = static_cast<double>(bitsToF32(0x7f7fffffu)) +
                       0.5 * std::ldexp(1.0, 127 - 23);
  Constant *M2OverC = ConstantFP::get(F64, APFloat(MOver * MOver));

  Value *M2 = nullptr;
  Value *TiePasses = nullptr;
  if (!Inclusive) {
    Value *PrevR = B.CreateFPExt(
        B.CreateBitCast(B.CreateSub(SafeRb, One32), F32), F64, "asif.prevr");
    Value *M = B.CreateFMul(ConstantFP::get(F64, 0.5),
                            B.CreateFAdd(DR, PrevR), "asif.m");
    Value *M2Fin = B.CreateFMul(M, M, "asif.m2fin");
    // For r == +Inf: hypot < +Inf iff both finite and x^2 + y^2 < MOver^2 (strict!).
    M2 = B.CreateSelect(RIsPosInf, M2OverC, M2Fin, "asif.m2");
    Value *ROdd = B.CreateICmpNE(B.CreateAnd(SafeRb, One32),
                                 ConstantInt::get(I32, 0u));
    TiePasses = B.CreateAnd(B.CreateNot(RIsPosInf), ROdd, "asif.tie");
  } else {
    // For r == +-0: handled cleanly via M = 0 and TiePasses = true (0 <= 0).
    Value *RIsZero = B.CreateICmpEQ(
        B.CreateAnd(Rb, ConstantInt::get(I32, 0x7fffffffu)),
        ConstantInt::get(I32, 0u), "asif.rzero");
    Value *IsFltMax = B.CreateICmpEQ(SafeRb, FltMax32);
    Value *NextFin = B.CreateFPExt(
        B.CreateBitCast(B.CreateAdd(SafeRb, One32), F32), F64);
    Value *NextD = B.CreateSelect(
        IsFltMax, ConstantFP::get(F64, APFloat(std::ldexp(1.0, 128))), NextFin);
    Value *M = B.CreateFMul(ConstantFP::get(F64, 0.5),
                            B.CreateFAdd(DR, NextD), "asif.m");
    Value *M2Fin = B.CreateFMul(M, M, "asif.m2fin");
    M2 = B.CreateSelect(RIsZero, ConstantFP::getZero(F64), M2Fin, "asif.m2");
    Value *REven = B.CreateICmpEQ(B.CreateAnd(SafeRb, One32),
                                  ConstantInt::get(I32, 0u));
    TiePasses = B.CreateOr(RIsZero, REven, "asif.tie");
  }

  Value *Ax = B.CreateUnaryIntrinsic(Intrinsic::fabs, X, nullptr, "asif.ax");
  Value *Ay = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y, nullptr, "asif.ay");
  FCmpInst::Predicate BoxPred =
      Inclusive ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_OLT;
  // Note: when r < 0 or r is NaN, Ax < r / Ax <= r is ALWAYS false!
  Value *InBox = B.CreateAnd(B.CreateFCmp(BoxPred, Ax, R, "asif.bx"),
                             B.CreateFCmp(BoxPred, Ay, R, "asif.by"),
                             "asif.box");

  Value *DX = B.CreateFPExt(X, F64, "asif.dx");
  Value *DY = B.CreateFPExt(Y, F64, "asif.dy");
  Value *X2 = B.CreateFMul(DX, DX, "asif.x2");
  Value *Y2 = B.CreateFMul(DY, DY, "asif.y2");
  Value *XGeY = B.CreateFCmpOGE(X2, Y2, "asif.xgey");
  Value *A2 = B.CreateSelect(XGeY, X2, Y2, "asif.a2");
  Value *B2 = B.CreateSelect(XGeY, Y2, X2, "asif.b2");

  Value *TwoA2 = B.CreateFAdd(A2, A2, "asif.2a2");
  Value *Small = B.CreateFCmpOLT(TwoA2, M2, "asif.small");
  Value *Diff = B.CreateFSub(M2, A2, "asif.diff");
  Value *CmpLt = B.CreateFCmpOLT(B2, Diff, "asif.blt");
  Value *CmpLe = B.CreateFCmpOLE(B2, Diff, "asif.ble");
  Value *CmpB = B.CreateSelect(TiePasses, CmpLe, CmpLt, "asif.b");
  Value *ResFin = B.CreateAnd(InBox, B.CreateOr(Small, CmpB, "asif.in"),
                              "asif.hypot.fin");
  if (!Inclusive)
    return ResFin;
  // For `<= +Inf`: hypot(+-Inf, NaN) = +Inf <= +Inf is true!
  return B.CreateSelect(RIsPosInf, emitHypotOrdered(B, X, Y), ResFin,
                        "asif.hypot");
}

// Fast scalar branch-conditioned binary32 `if (hypotf(x, y) < r) { ... }`:
// Boxless 2-FMA fast path (2 FP32 FMAs + 1 never-taken cold guard -> exact
// binary64 Sterbenz, zero libm calls, zero bounding-box branch mispredicts!).
static inline bool foldHypotF32Scalar2FMA(FCmpInst &Cmp, CallInst *CI,
                                          FCmpInst::Predicate P, bool Invert,
                                          uint32_t Rb) {
  int Re = static_cast<int>((Rb >> 23) & 0xffu) - 127;
  if (Re < -50 || Re > 60)
    return false;
  bool Upper = (P == FCmpInst::FCMP_OLT || P == FCmpInst::FCMP_OLE);
  bool UseAbove = (P == FCmpInst::FCMP_OLE || P == FCmpInst::FCMP_OGT);

  float RVal = bitsToF32(Rb);
  double M;
  if (!UseAbove) {
    double PrevR = static_cast<double>(bitsToF32(Rb - 1u));
    M = 0.5 * (static_cast<double>(RVal) + PrevR);
  } else {
    double Ulp = std::ldexp(1.0, Re - 23);
    M = static_cast<double>(RVal) + 0.5 * Ulp;
  }
  float Cut = static_cast<float>(M * M); // Single rounding from exact binary64!
  float Eps = std::ldexp(1.0f, 2 * Re - 20);

  IRBuilder<> B(&Cmp);
  Type *F32 = B.getFloatTy();
  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");

  // Boxless 2-FMA: for |x|>=r or |y|>=r, d > -eps ALWAYS; for NaN/Inf, d is NaN/+Inf.
  Value *T = B.CreateFMA(X, X, ConstantFP::get(F32, APFloat(-Cut)), {}, "asif.t");
  Value *D = B.CreateFMA(Y, Y, T, {}, "asif.d");
  Value *AD = B.CreateUnaryIntrinsic(Intrinsic::fabs, D, nullptr, "asif.ad");
  // For OLT/OLE: NaN stays on fast path (d < 0 is false = exact).
  // For OGT/OGE: ULE sends NaN to cold Sterbenz so hypot(+-Inf, NaN) = +Inf is exact!
  Value *Amb = B.CreateFCmp(Upper ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_ULE, AD,
                            ConstantFP::get(F32, APFloat(Eps)), "asif.amb");
  Value *FastRes = Upper
                       ? B.CreateFCmpOLT(D, ConstantFP::getZero(F32), "asif.fast")
                       : B.CreateFCmpOGT(D, ConstantFP::getZero(F32), "asif.fast");
  if (Invert)
    FastRes = B.CreateNot(FastRes, "asif.fast.inv");

  BasicBlock *EntryBB = Cmp.getParent();
  MDNode *Weights = MDBuilder(Cmp.getContext()).createBranchWeights(1, 1048576);
  Instruction *ThenTerm =
      SplitBlockAndInsertIfThen(Amb, &Cmp, /*Unreachable=*/false, Weights);
  BasicBlock *SlowBB = ThenTerm->getParent();
  SlowBB->setName("asif.hypot.slow");
  BasicBlock *MergeBB = Cmp.getParent();
  MergeBB->setName("asif.hypot.merge");

  IRBuilder<> SB(ThenTerm);
  Value *SlowRes = emitF32UpperBoundConst(SB, X, Y, Rb, UseAbove);
  if (!Upper)
    SlowRes = SB.CreateAnd(emitHypotOrdered(SB, X, Y), SB.CreateNot(SlowRes),
                           "asif.slow.gt");
  if (Invert)
    SlowRes = SB.CreateNot(SlowRes, "asif.slow.inv");

  IRBuilder<> MB(&Cmp);
  PHINode *Phi = MB.CreatePHI(Cmp.getType(), 2, "asif.hypot.res");
  Phi->addIncoming(FastRes, EntryBB);
  Phi->addIncoming(SlowRes, SlowBB);

  Cmp.replaceAllUsesWith(Phi);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(CI);
  return true;
}

static inline bool foldHypotF32(FCmpInst &Cmp, CallInst *CI,
                                FCmpInst::Predicate P, Value *Other) {
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OLE &&
      P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;

  if (auto *C = dyn_cast<ConstantFP>(Other)) {
    const APFloat &R = C->getValueAPF();
    if (R.isNaN())
      return false;
    uint32_t Rb = f32Bits(R);
    if ((Rb >> 31) != 0 || Rb == 0u || Rb >= 0x7f800000u)
      return false;

    // Scalar branch-only compares (e.g. `if (hypotf(dx, dy) < r) { ... }` in
    // non-vectorizable spatial/collision loops): use boxless 2-FMA fast path
    // with cold Sterbenz fallback (~3-5x faster than branchless Sterbenz!).
    if (Cmp.hasOneUse() && isa<CondBrInst>(*Cmp.user_begin())) {
      if (foldHypotF32Scalar2FMA(Cmp, CI, P, Invert, Rb))
        return true;
    }

    IRBuilder<> B(&Cmp);
    Value *X = CI->getArgOperand(0);
    Value *Y = CI->getArgOperand(1);
    if (!isGuaranteedNotToBeUndefOrPoison(X))
      X = B.CreateFreeze(X, "asif.x");
    if (!isGuaranteedNotToBeUndefOrPoison(Y))
      Y = B.CreateFreeze(Y, "asif.y");

    Value *Res = nullptr;
    if (P == FCmpInst::FCMP_OLT) {
      Res = emitF32UpperBoundConst(B, X, Y, Rb, /*Inclusive=*/false);
    } else if (P == FCmpInst::FCMP_OLE) {
      Res = emitF32UpperBoundConst(B, X, Y, Rb, /*Inclusive=*/true);
    } else if (P == FCmpInst::FCMP_OGT) {
      Value *Le = emitF32UpperBoundConst(B, X, Y, Rb, /*Inclusive=*/true);
      Res = B.CreateAnd(emitHypotOrdered(B, X, Y), B.CreateNot(Le), "asif.gt");
    } else { // FCMP_OGE
      Value *Lt = emitF32UpperBoundConst(B, X, Y, Rb, /*Inclusive=*/false);
      Res = B.CreateAnd(emitHypotOrdered(B, X, Y), B.CreateNot(Lt), "asif.ge");
    }
    if (Invert)
      Res = B.CreateNot(Res, "asif.inv");
    Cmp.replaceAllUsesWith(Res);
    Cmp.eraseFromParent();
    RecursivelyDeleteTriviallyDeadInstructions(CI);
    return true;
  }

  // Runtime (possibly loop-invariant) binary32 threshold r!
  IRBuilder<> B(&Cmp);
  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  Value *R = Other;
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  if (!isGuaranteedNotToBeUndefOrPoison(R))
    R = B.CreateFreeze(R, "asif.r");

  Value *Res = nullptr;
  if (P == FCmpInst::FCMP_OLT) {
    Res = emitF32UpperBoundRuntime(B, X, Y, R, /*Inclusive=*/false);
  } else if (P == FCmpInst::FCMP_OLE) {
    Res = emitF32UpperBoundRuntime(B, X, Y, R, /*Inclusive=*/true);
  } else if (P == FCmpInst::FCMP_OGT) {
    Value *Le = emitF32UpperBoundRuntime(B, X, Y, R, /*Inclusive=*/true);
    Value *ROrd = B.CreateFCmpORD(R, R, "asif.rord");
    Value *Ord = B.CreateAnd(emitHypotOrdered(B, X, Y), ROrd);
    Res = B.CreateAnd(Ord, B.CreateNot(Le), "asif.gt");
  } else { // FCMP_OGE
    Value *Lt = emitF32UpperBoundRuntime(B, X, Y, R, /*Inclusive=*/false);
    Value *ROrd = B.CreateFCmpORD(R, R, "asif.rord");
    Value *Ord = B.CreateAnd(emitHypotOrdered(B, X, Y), ROrd);
    Res = B.CreateAnd(Ord, B.CreateNot(Lt), "asif.ge");
  }
  if (Invert)
    Res = B.CreateNot(Res, "asif.inv");
  Cmp.replaceAllUsesWith(Res);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(CI);
  return true;
}

static inline bool foldHypotF64(FCmpInst &Cmp, CallInst *CI,
                                FCmpInst::Predicate P, Value *Other) {
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OLE &&
      P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;

  bool Upper = (P == FCmpInst::FCMP_OLT || P == FCmpInst::FCMP_OLE);
  bool UseAbove = (P == FCmpInst::FCMP_OLE || P == FCmpInst::FCMP_OGT);

  IRBuilder<> B(&Cmp);
  Type *F64 = B.getDoubleTy();
  Type *I64 = B.getInt64Ty();
  Value *NegCutV = nullptr;
  Value *EpsV = nullptr;
  Value *OutOfRange = nullptr;
  Value *RValIR = Other;

  if (auto *C = dyn_cast<ConstantFP>(Other)) {
    const APFloat &R = C->getValueAPF();
    if (R.isNaN())
      return false;
    uint64_t Rb = f64Bits(R);
    if ((Rb >> 63) != 0 || Rb == 0ULL || Rb >= 0x7ff0000000000000ULL)
      return false;
    int Re = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1023;
    if (Re < -450 || Re > 500)
      return false;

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
    NegCutV = ConstantFP::get(F64, APFloat(-Cut));
    EpsV = ConstantFP::get(F64, APFloat(Eps));
  } else {
    // Runtime binary64 threshold r: LICM-hoistable r^2 + exponent-band guard.
    if (!isGuaranteedNotToBeUndefOrPoison(RValIR))
      RValIR = B.CreateFreeze(RValIR, "asif.r");
    Value *Rb = B.CreateBitCast(RValIR, I64, "asif.rb");
    // Positive normal r with exponent in [-450, 500]:
    // biased exponent in [573, 1523] -> 0x23d0000000000000 <= rb < 0x5f40000000000000.
    Constant *LoBits = ConstantInt::get(I64, 0x23d0000000000000ULL);
    Constant *SpanBits = ConstantInt::get(I64, 0x3b70000000000000ULL);
    OutOfRange = B.CreateICmpUGE(B.CreateSub(Rb, LoBits), SpanBits, "asif.roor");
    // Safe r for computing r^2 and eps without overflow/NaN.
    Value *SafeRb =
        B.CreateSelect(OutOfRange, ConstantInt::get(I64, 0x3ff0000000000000ULL), Rb);
    Value *SafeR = B.CreateBitCast(SafeRb, F64);
    Value *R2 = B.CreateFMul(SafeR, SafeR, "asif.r2");
    NegCutV = B.CreateFNeg(R2, "asif.negcut");
    // eps = 2^(2*re - 46): biased exp = 2*(eb) - 1023 - 46 = (2*eb - 1069).
    Value *ExpBits =
        B.CreateAnd(SafeRb, ConstantInt::get(I64, 0x7ff0000000000000ULL));
    Value *EpsBits = B.CreateSub(
        B.CreateShl(ExpBits, ConstantInt::get(I64, 1)),
        ConstantInt::get(I64, static_cast<uint64_t>(1069ULL << 52)));
    EpsV = B.CreateBitCast(EpsBits, F64, "asif.eps");
  }

  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");

  // Boxless 2-FMA fast path: zero fabs(x)/fabs(y), zero InBox branch!
  Value *T = B.CreateFMA(X, X, NegCutV, {}, "asif.t");
  Value *D = B.CreateFMA(Y, Y, T, {}, "asif.d");
  Value *AD = B.CreateUnaryIntrinsic(Intrinsic::fabs, D, nullptr, "asif.ad");
  Value *Amb = B.CreateFCmp(Upper ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_ULE, AD,
                            EpsV, "asif.amb");
  if (OutOfRange)
    Amb = B.CreateOr(OutOfRange, Amb, "asif.amb.all");

  Value *FastRes = Upper
                       ? B.CreateFCmpOLT(D, ConstantFP::getZero(F64), "asif.fast")
                       : B.CreateFCmpOGT(D, ConstantFP::getZero(F64), "asif.fast");
  if (Invert)
    FastRes = B.CreateNot(FastRes, "asif.fast.inv");

  BasicBlock *EntryBB = Cmp.getParent();
  MDNode *Weights = MDBuilder(Cmp.getContext()).createBranchWeights(1, 1048576);
  Instruction *ThenTerm =
      SplitBlockAndInsertIfThen(Amb, &Cmp, /*Unreachable=*/false, Weights);
  BasicBlock *SlowBB = ThenTerm->getParent();
  SlowBB->setName("asif.hypot.slow");
  BasicBlock *MergeBB = Cmp.getParent();
  MergeBB->setName("asif.hypot.merge");

  CI->moveBefore(ThenTerm->getIterator());
  CI->setArgOperand(0, X);
  CI->setArgOperand(1, Y);
  IRBuilder<> SB(ThenTerm);
  FCmpInst::Predicate OrigP = Invert ? FCmpInst::getInversePredicate(P) : P;
  Value *SlowRes = SB.CreateFCmp(OrigP, CI, RValIR, "asif.slow.cmp");

  IRBuilder<> MB(&Cmp);
  PHINode *Phi = MB.CreatePHI(Cmp.getType(), 2, "asif.hypot.res");
  Phi->addIncoming(FastRes, EntryBB);
  Phi->addIncoming(SlowRes, SlowBB);

  Cmp.replaceAllUsesWith(Phi);
  Cmp.eraseFromParent();
  return true;
}

// 3D hypot3(x, y, z) comparison via boxless 3-FMA guarded fast path + cold
// fallback to original 3-arg call (AsIf/Optimizations/HypotCompare.lean:
// hypot3_lt_iff, fma3_residual_error).
static inline bool foldHypot3D(FCmpInst &Cmp, CallInst *CI, bool IsF32,
                               FCmpInst::Predicate P, Value *Other) {
  auto *C = dyn_cast<ConstantFP>(Other);
  if (!C)
    return false;
  const APFloat &R = C->getValueAPF();
  if (R.isNaN())
    return false;
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OLE &&
      P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE)
    return false;

  bool Upper = (P == FCmpInst::FCMP_OLT || P == FCmpInst::FCMP_OLE);
  bool UseAbove = (P == FCmpInst::FCMP_OLE || P == FCmpInst::FCMP_OGT);
  Type *Ty = CI->getType();
  Constant *NegCutC = nullptr;
  Constant *Eps3C = nullptr;

  if (IsF32) {
    uint32_t Rb = f32Bits(R);
    if ((Rb >> 31) != 0 || Rb == 0u || Rb >= 0x7f800000u)
      return false;
    int Re = static_cast<int>((Rb >> 23) & 0xffu) - 127;
    if (Re < -50 || Re > 60)
      return false;
    float RVal = bitsToF32(Rb);
    double M = !UseAbove
                   ? 0.5 * (static_cast<double>(RVal) +
                            static_cast<double>(bitsToF32(Rb - 1u)))
                   : static_cast<double>(RVal) + 0.5 * std::ldexp(1.0, Re - 23);
    float Cut = static_cast<float>(M * M);
    float Eps3 = std::ldexp(1.0f, 2 * Re - 18); // 4 * 2-FMA eps
    NegCutC = ConstantFP::get(Ty, APFloat(-Cut));
    Eps3C = ConstantFP::get(Ty, APFloat(Eps3));
  } else {
    uint64_t Rb = f64Bits(R);
    if ((Rb >> 63) != 0 || Rb == 0ULL || Rb >= 0x7ff0000000000000ULL)
      return false;
    int Re = static_cast<int>((Rb >> 52) & 0x7ffULL) - 1023;
    if (Re < -450 || Re > 500)
      return false;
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
    double Eps3 = std::ldexp(1.0, 2 * Re - 47); // 4 * 2-FMA eps
    NegCutC = ConstantFP::get(Ty, APFloat(-Cut));
    Eps3C = ConstantFP::get(Ty, APFloat(Eps3));
  }

  IRBuilder<> B(&Cmp);
  Value *X = CI->getArgOperand(0);
  Value *Y = CI->getArgOperand(1);
  Value *Z = CI->getArgOperand(2);
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  if (!isGuaranteedNotToBeUndefOrPoison(Z))
    Z = B.CreateFreeze(Z, "asif.z");

  Value *T0 = B.CreateFMA(X, X, NegCutC, {}, "asif.t0");
  Value *T1 = B.CreateFMA(Y, Y, T0, {}, "asif.t1");
  Value *D = B.CreateFMA(Z, Z, T1, {}, "asif.d");
  Value *AD = B.CreateUnaryIntrinsic(Intrinsic::fabs, D, nullptr, "asif.ad");
  Value *Amb = B.CreateFCmp(Upper ? FCmpInst::FCMP_OLE : FCmpInst::FCMP_ULE, AD,
                            Eps3C, "asif.amb");
  Value *FastRes = Upper
                       ? B.CreateFCmpOLT(D, ConstantFP::getZero(Ty), "asif.fast")
                       : B.CreateFCmpOGT(D, ConstantFP::getZero(Ty), "asif.fast");
  if (Invert)
    FastRes = B.CreateNot(FastRes, "asif.fast.inv");

  BasicBlock *EntryBB = Cmp.getParent();
  MDNode *Weights = MDBuilder(Cmp.getContext()).createBranchWeights(1, 1048576);
  Instruction *ThenTerm =
      SplitBlockAndInsertIfThen(Amb, &Cmp, /*Unreachable=*/false, Weights);
  BasicBlock *SlowBB = ThenTerm->getParent();
  SlowBB->setName("asif.hypot3.slow");
  BasicBlock *MergeBB = Cmp.getParent();
  MergeBB->setName("asif.hypot3.merge");

  CI->moveBefore(ThenTerm->getIterator());
  CI->setArgOperand(0, X);
  CI->setArgOperand(1, Y);
  CI->setArgOperand(2, Z);
  IRBuilder<> SB(ThenTerm);
  FCmpInst::Predicate OrigP = Invert ? FCmpInst::getInversePredicate(P) : P;
  Value *SlowRes = SB.CreateFCmp(OrigP, CI, C, "asif.slow.cmp");

  IRBuilder<> MB(&Cmp);
  PHINode *Phi = MB.CreatePHI(Cmp.getType(), 2, "asif.hypot3.res");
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
  auto M = hypot_detail::matchHypotCall(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!M.CI) {
    M = hypot_detail::matchHypotCall(Other);
    if (!M.CI)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  if (M.Is3D)
    return hypot_detail::foldHypot3D(Cmp, M.CI, M.IsF32, P, Other);
  if (M.IsF32)
    return hypot_detail::foldHypotF32(Cmp, M.CI, P, Other);
  return hypot_detail::foldHypotF64(Cmp, M.CI, P, Other);
}

} // namespace asif

#endif // AS_IF_LLVM_HYPOT_H
