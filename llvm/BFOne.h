// Exact BF16 FMA via one ordinary binary32 FMA. See docs/bfone.md
// and AsIf/Optimizations/BFOne/LLVM.lean.
#ifndef AS_IF_BFONE_H
#define AS_IF_BFONE_H

#include "Odd.h"

namespace asif {
using namespace llvm;

struct BFOnePass : OptionalPassInfoMixin<BFOnePass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    // Ordinary x86-64 arithmetic: no extra NaN payloads, gradual underflow.
    if (F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        !F.hasFnAttribute("target-features") ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
        F.getDenormalMode(APFloat::BFloat()) != DenormalMode::getIEEE())
      return PreservedAnalyses::all();
    SmallVector<StringRef> Features;
    F.getFnAttribute("target-features").getValueAsString().split(Features, ',');
    if (!llvm::is_contained(Features, "+fma") || llvm::is_contained(Features, "-fma"))
      return PreservedAnalyses::all();
    bool Changed = false;
    for (Instruction &I : make_early_inc_range(instructions(F))) {
      auto *Call = dyn_cast<IntrinsicInst>(&I);
      if (!Call || !ordinaryFMA(*Call) || !Call->getType()->getScalarType()->isBFloatTy())
        continue;
      Call->replaceAllUsesWith(lower(*Call));
      Call->eraseFromParent();
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }

private:
  static Value *lower(IntrinsicInst &Call) {
    IRBuilder<> B(&Call);
    Type *T = Call.getType(), *W = T->getWithNewType(B.getInt16Ty());
    Type *F = T->getWithNewType(B.getFloatTy()), *D = T->getWithNewType(B.getInt32Ty());
    auto widen = [&](Value *V) {
      // Freeze the integer representation before sharing it. In particular
      // avoid introducing a freeze on a vector of bfloat inserts.
      Value *Word = B.CreateBitCast(V, W);
      if (!isGuaranteedNotToBeUndefOrPoison(V))
        Word = B.CreateFreeze(Word);
      return B.CreateShl(B.CreateZExt(Word, D), 16);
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
