// Exact narrow FMA on x86-64. The two directed results bracket the
// infinite-precision result. See docs/odd.md and OddBits.lean.
#ifndef AS_IF_ODD_H
#define AS_IF_ODD_H

#include "HardwareFP.h"
#include "Lowering.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/Analysis/VectorUtils.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"

namespace asif {
using namespace llvm;

// Common eligibility checks for the two narrow FMA lowerings.
inline bool ordinaryFMA(const IntrinsicInst &C) {
  if (C.getIntrinsicID() != Intrinsic::fma || C.getFastMathFlags().any() ||
      C.hasOperandBundles() || C.isMustTailCall() || C.hasFnAttr(Attribute::StrictFP) ||
      C.getMetadata(LLVMContext::MD_fpmath) || isa<ScalableVectorType>(C.getType()) ||
      oneLaneBF16Freeze(C))
    return false;
  auto *V = dyn_cast<FixedVectorType>(C.getType());
  unsigned N = V ? V->getNumElements() : 1;
  return N <= 16 || N == 32 || N == 64;
}

struct OddPass : OptionalPassInfoMixin<OddPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    if (F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        !F.hasFnAttribute("target-features") ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE())
      return PreservedAnalyses::all();
    SmallVector<StringRef> Features;
    F.getFnAttribute("target-features").getValueAsString().split(Features, ',');
    if (!hardwareFP(F, Features))
      return PreservedAnalyses::all();
    auto has = [&](StringRef S) { return llvm::is_contained(Features, S); };
    // Require explicit Clang features. Leave native half FMA to the target.
    if (!has("+avx512f") || !has("+fma") || has("-avx512f") || has("-fma"))
      return PreservedAnalyses::all();
    bool Half = has("+f16c") && !has("-f16c") && !has("+avx512fp16");
    bool BF = has("+avx512bf16") && has("+avx512bw") && has("+avx512vl") &&
              !has("-avx512bf16") && !has("-avx512bw") && !has("-avx512vl");
    bool Changed = false;
    for (Instruction &I : make_early_inc_range(instructions(F))) {
      auto *C = dyn_cast<IntrinsicInst>(&I);
      if (!C || !ordinaryFMA(*C))
        continue;
      Type *T = C->getType(), *E = T->getScalarType();
      if (!((Half && E->isHalfTy()) || (BF && E->isBFloatTy())) ||
          F.getDenormalMode(E->getFltSemantics()) != DenormalMode::getIEEE())
        continue;
      unsigned N = T->isVectorTy() ? cast<FixedVectorType>(T)->getNumElements() : 1;
      IRBuilder<> B(C);
      // Share one choice of every operand between both roundings.
      SmallVector<Value *, 3> Args;
      for (Value *V : C->args())
        Args.push_back(isGuaranteedNotToBeUndefOrPoison(V) ? V : B.CreateFreeze(V));
      Value *Result = lower(B, Args, N);
      C->replaceAllUsesWith(Result);
      C->eraseFromParent();
      Changed = true;
    }
    if (!Changed)
      return PreservedAnalyses::all();
    requireZMM(F);
    return PreservedAnalyses::none();
  }

private:
  static Value *wide(IRBuilder<> &B, Value *V) {
    Type *T = V->getType();
    Type *W = T->getWithNewType(B.getFloatTy());
    if (T->getScalarType()->isHalfTy())
      return B.CreateFPExt(V, W);
    auto *Bits = B.CreateBitCast(V, T->getWithNewType(B.getInt16Ty()));
    auto *U = B.CreateZExt(Bits, T->getWithNewType(B.getInt32Ty()));
    return B.CreateBitCast(B.CreateShl(U, 16), W);
  }

  static Value *odd(IRBuilder<> &B, Value *A, Value *D, Value *C) {
    Type *T = A->getType();
    auto ID = T->isVectorTy() ? Intrinsic::x86_avx512_vfmadd_ps_512
                              : Intrinsic::x86_avx512_vfmadd_f32;
    // Rounding immediates = SAE (8) | downward (1) or upward (2).
    auto *L = B.CreateIntrinsic(ID, {A, D, C, B.getInt32(9)}, {}, "asif.rd");
    auto *U = B.CreateIntrinsic(ID, {A, D, C, B.getInt32(10)}, {}, "asif.ru");
    auto *Bits = B.CreateBitCast(L, T->getWithNewType(B.getInt32Ty()));
    auto *Even = B.CreateIsNull(B.CreateAnd(Bits, 1));
    return B.CreateSelect(Even, U, L, "asif.odd");
  }

  // Lift exponent-zero lanes out of the instruction's DAZ range.
  static Value *bfloat(IRBuilder<> &B, Value *X) {
    auto *F = X->getType();
    auto *D = F->getWithNewType(B.getInt32Ty());
    auto *W = F->getWithNewType(B.getInt16Ty());
    auto *U = B.CreateBitCast(X, D);
    auto *Tiny = B.CreateIsNull(B.CreateAnd(U, 0x7f800000));
    auto *Raised = B.CreateSelect(Tiny, B.CreateAdd(U, ConstantInt::get(D, 0x800000)), U);
    auto *Y = B.CreateIntrinsic(Intrinsic::x86_avx512bf16_cvtneps2bf16_512,
                                {B.CreateBitCast(Raised, F)});
    auto *R = B.CreateBitCast(Y, W);
    auto *Bits = B.CreateSelect(Tiny, B.CreateSub(R, ConstantInt::get(W, 128)), R);
    return B.CreateBitCast(Bits, Y->getType());
  }

  static Value *lower(IRBuilder<> &B, ArrayRef<Value *> Args, unsigned N) {
    Type *T = Args.front()->getType();
    if (!T->isVectorTy()) {
      Value *A = wide(B, Args[0]), *D = wide(B, Args[1]), *C = wide(B, Args[2]);
      Value *X = odd(B, A, D, C);
      if (T->isHalfTy())
        return B.CreateFPTrunc(X, T);
      // Packing a scalar bfloat into a vector can introduce a flushing
      // conversion during legalization. Insert the binary32 result instead.
      auto *Zero = Constant::getNullValue(FixedVectorType::get(B.getFloatTy(), 16));
      auto *R = bfloat(B, B.CreateInsertElement(Zero, X, uint64_t(0)));
      auto *Bits = B.CreateBitCast(R, FixedVectorType::get(B.getInt16Ty(), 16));
      return B.CreateBitCast(B.CreateExtractElement(Bits, uint64_t(0)), T);
    }
    auto *Slice = FixedVectorType::get(T->getScalarType(), 16);
    // Only a ZMM register source supports packed embedded rounding.
    // Pad the unused lanes with zeros; no further memory is accessed.
    auto slice = [&](Value *V, unsigned Base) {
      if (N == 16)
        return V;
      SmallVector<int, 16> Mask;
      for (unsigned I = 0; I < 16; ++I)
        Mask.push_back(std::min(Base + I, N));
      return B.CreateShuffleVector(V, Constant::getNullValue(T), Mask);
    };
    SmallVector<Value *, 4> Results;
    for (unsigned Base = 0; Base < N; Base += 16) {
      auto *A = wide(B, slice(Args[0], Base));
      auto *D = wide(B, slice(Args[1], Base));
      auto *C = wide(B, slice(Args[2], Base));
      auto *X = odd(B, A, D, C);
      Results.push_back(T->getScalarType()->isHalfTy() ? B.CreateFPTrunc(X, Slice)
                                                       : bfloat(B, X));
    }
    if (N < 16)
      return B.CreateShuffleVector(Results.front(), createSequentialMask(0, N, 0));
    for (unsigned W = 32; Results.size() > 1; W *= 2) {
      for (unsigned I = 0; I < Results.size(); I += 2)
        Results[I / 2] = B.CreateShuffleVector(Results[I], Results[I + 1],
                                               createSequentialMask(0, W, 0));
      Results.resize(Results.size() / 2);
    }
    return Results.front();
  }
};
} // namespace asif

#endif
