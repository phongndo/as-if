// Exact BF16 FMA via one ordinary binary32 FMA. See docs/bfone.md
// and AsIf/Optimizations/BFOne/LLVM.lean.
#ifndef AS_IF_BFONE_H
#define AS_IF_BFONE_H

#include "Odd.h"

namespace asif {
using namespace llvm;

struct BFOnePass : OptionalPassInfoMixin<BFOnePass> {
  explicit BFOnePass(bool Packed = false) : Packed(Packed) {}

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    // Ordinary x86-64 arithmetic: no extra NaN payloads, gradual underflow.
    if (F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        (Packed && !F.getDataLayout().isLittleEndian()) ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        !F.hasFnAttribute("target-features") ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
        F.getDenormalMode(APFloat::BFloat()) != DenormalMode::getIEEE())
      return PreservedAnalyses::all();
    SmallVector<StringRef> Features;
    F.getFnAttribute("target-features").getValueAsString().split(Features, ',');
    if (!hardwareFP(F, Features))
      return PreservedAnalyses::all();
    if (!llvm::is_contained(Features, "+fma") || llvm::is_contained(Features, "-fma"))
      return PreservedAnalyses::all();
    bool Changed = false;
    for (Instruction &I : make_early_inc_range(instructions(F))) {
      auto *Call = dyn_cast<IntrinsicInst>(&I);
      if (!Call || !ordinaryFMA(*Call) || !Call->getType()->getScalarType()->isBFloatTy())
        continue;
      auto *V = dyn_cast<FixedVectorType>(Call->getType());
      unsigned N = V ? V->getNumElements() : 1;
      Call->replaceAllUsesWith(Packed && (N == 8 || N == 16 || N == 32 || N == 64)
                                  ? interleaved(*Call, N)
                                  : lower(*Call));
      Call->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }

private:
  bool Packed;

  // Freeze before sharing or combining adjacent lanes. A poison element
  // must not contaminate its defined neighbor when bitcast to i32.
  static Value *word(IRBuilder<> &B, Value *V) {
    Value *W = B.CreateBitCast(V, V->getType()->getWithNewType(B.getInt16Ty()));
    return isGuaranteedNotToBeUndefOrPoison(V) ? W : B.CreateFreeze(W);
  }

  // Two groups of N/2 FMAs. Interpret adjacent BF16 inputs as dwords
  // and gather their high and low results back into input order.
  static Value *interleaved(IntrinsicInst &Call, unsigned N) {
    IRBuilder<> B(&Call);
    Type *T = Call.getType(), *W = T->getWithNewType(B.getInt16Ty());
    Type *D = FixedVectorType::get(B.getInt32Ty(), N / 2);
    Type *F = D->getWithNewType(B.getFloatTy());
    Value *A = word(B, Call.getArgOperand(0));
    Value *Y = word(B, Call.getArgOperand(1));
    Value *C = word(B, Call.getArgOperand(2));
    auto group = [&](bool Odd) {
      auto expand = [&](Value *V) {
        Value *X = B.CreateBitCast(V, D);
        return B.CreateBitCast(Odd ? B.CreateAnd(X, 0xffff0000) : B.CreateShl(X, 16), F);
      };
      Value *X = expand(A), *Z = expand(Y), *Add = expand(C);
      return B.CreateBitCast(B.CreateFMA(X, Z, Add), D);
    };
    Value *E = group(false), *O = group(true);
    Value *H = B.CreateBitCast(B.CreateOr(B.CreateLShr(E, 16), B.CreateAnd(O, 0xffff0000)), W);
    Value *L = B.CreateBitCast(B.CreateOr(B.CreateAnd(E, 0xffff), B.CreateShl(O, 16)), W);
    Value *Z = B.CreateAnd(C, 0x7fff);
    Value *Diff = B.CreateSub(B.CreateAnd(H, 0x7fff), Z);
    Value *Far = B.CreateAnd(B.CreateIsNotNull(Z),
                             B.CreateICmpSGT(Diff, ConstantInt::get(W, 2047)));
    Value *Sel = B.CreateSelect(Far, B.CreateNot(B.CreateXor(H, C)), B.CreateShl(H, 15));
    Value *Carry = B.CreateICmpSLT(B.CreateAShr(Sel, 15),
                                   B.CreateAdd(L, ConstantInt::get(W, 0x8000)));
    return B.CreateBitCast(B.CreateAdd(H, B.CreateZExt(Carry, W)), T);
  }

  static Value *lower(IntrinsicInst &Call) {
    IRBuilder<> B(&Call);
    Type *T = Call.getType(), *W = T->getWithNewType(B.getInt16Ty());
    Type *F = T->getWithNewType(B.getFloatTy()), *D = T->getWithNewType(B.getInt32Ty());
    auto widen = [&](Value *V) {
      // Freeze the integer representation before sharing it. In particular
      // avoid introducing a freeze on a vector of bfloat inserts.
      return B.CreateShl(B.CreateZExt(word(B, V), D), 16);
    };
    auto *A = B.CreateBitCast(widen(Call.getArgOperand(0)), F);
    auto *Y = B.CreateBitCast(widen(Call.getArgOperand(1)), F);
    auto *C = widen(Call.getArgOperand(2));
    auto *R = B.CreateBitCast(B.CreateFMA(A, Y, B.CreateBitCast(C, F)), D);
    auto *M = B.CreateAnd(R, 0x7fffffff);
    auto *Z = B.CreateAnd(C, 0x7fffffff);
    auto *Far = B.CreateAnd(B.CreateIsNotNull(Z),
                            B.CreateICmpULE(B.CreateAdd(Z, ConstantInt::get(D, 0x08000000)), M));
    auto *Same = B.CreateICmpULT(B.CreateXor(R, C), ConstantInt::get(D, 0x80000000));
    auto *Parity = B.CreateAnd(B.CreateLShr(R, 16), 1);
    auto *Inc = B.CreateSelect(Far, B.CreateZExt(Same, D), Parity);
    // An allowed NaN result already has sixteen zero low bits.
    auto *Sum = B.CreateAdd(B.CreateAdd(R, ConstantInt::get(D, 32767)), Inc);
    return B.CreateBitCast(B.CreateTrunc(B.CreateLShr(Sum, 16), W), T);
  }
};
} // namespace asif

#endif
