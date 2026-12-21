// Experimental late vector lowering. See docs/staged-root.md and
// AsIf.Optimizations.UpInverse. Only ordinary nearest-even division.
// Explicitly selected for throughput experiments, no scalar expansion.
#ifndef AS_IF_UP_INVERSE_PASS_H
#define AS_IF_UP_INVERSE_PASS_H

#include "HardwareFP.h"
#include "Lowering.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"

namespace asif {
using namespace llvm;

struct UpInversePass : OptionalPassInfoMixin<UpInversePass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    if (!eligible(F))
      return PreservedAnalyses::all();

    bool Changed = false;
    for (Instruction &I : make_early_inc_range(instructions(F))) {
      if (!division(I))
        continue;
      auto *Root = dyn_cast<IntrinsicInst>(I.getOperand(1));
      if (!Root || Root->getIntrinsicID() != Intrinsic::sqrt ||
          Root->getFastMathFlags().any() || Root->hasOperandBundles() ||
          Root->hasFnAttr(Attribute::StrictFP) || Root->isMustTailCall() ||
          Root->getMetadata(LLVMContext::MD_fpmath))
        continue;
      IRBuilder<> B(&I);
      // Preserve the original sqrt and all its other uses. Pick one
      // value per lane before feeding the additional uses and fixup.
      Value *Y = stable(B, Root);
      auto *Z = inverse(B, Y);
      // Copy quiet root NaNs, +/-0 -> +/-inf, +inf -> +0. Preserve
      // the result of the update for positive finite roots including 1.
      auto *Codes = ConstantInt::get(Y->getType()->getWithNewType(B.getInt32Ty()), 0x00800611);
      Value *Result = B.CreateIntrinsic(
          Intrinsic::x86_avx512_mask_fixupimm_ps_512,
          {Z, Y, Codes, B.getInt32(0), B.getInt16(0xffff), B.getInt32(4)}, {}, "asif.fixed");
      I.replaceAllUsesWith(Result);
      I.eraseFromParent();
      Changed = true;
    }
    if (!Changed)
      return PreservedAnalyses::all();
    requireZMM(F);
    return PreservedAnalyses::none();
  }

private:
  static bool eligible(Function &F) {
    if (F.getParent()->getTargetTriple().getArch() != Triple::x86_64 ||
        F.hasFnAttribute(Attribute::StrictFP) ||
        !F.hasFnAttribute("target-features") ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE())
      return false;
    SmallVector<StringRef> Features;
    F.getFnAttribute("target-features").getValueAsString().split(Features, ',');
    if (!hardwareFP(F, Features))
      return false;
    // Decline feature overrides. They can change transitive
    // dependencies or leave conflicting feature strings.
    return llvm::is_contained(Features, "+avx512f") && llvm::is_contained(Features, "+fma") &&
           llvm::all_of(Features, [](StringRef S) { return S.starts_with("+"); });
  }

  static bool division(Instruction &I) {
    auto *V = dyn_cast<FixedVectorType>(I.getType());
    return I.getOpcode() == Instruction::FDiv && V && V->getNumElements() == 16 &&
           V->getElementType()->isFloatTy() && !I.getFastMathFlags().any() &&
           !I.getMetadata(LLVMContext::MD_fpmath) &&
           I.getOperand(0) == ConstantFP::get(V, 1.0);
  }

  static Value *stable(IRBuilder<> &B, Value *V) {
    return isGuaranteedNotToBeUndefOrPoison(V) ? V : B.CreateFreeze(V);
  }

  // Positive y in [2^-126,2^126). Root fixup handles the exceptional
  // classes produced by llvm.sqrt. No special value feeds control flow.
  static Value *inverse(IRBuilder<> &B, Value *Y) {
    Type *T = Y->getType();
    auto *One = ConstantFP::get(T, 1.0);
    auto *R = B.CreateIntrinsic(Intrinsic::x86_avx512_rcp14_ps_512,
                                {Y, Constant::getNullValue(T), B.getInt16(0xffff)}, {}, "asif.seed");
    auto *Neg = B.CreateFNeg(Y);
    auto *D = B.CreateFMA(Neg, R, One);
    // 10 selects embedded round toward +infinity with SAE.
    auto *G = B.CreateIntrinsic(Intrinsic::x86_avx512_vfmadd_ps_512,
                                {R, D, R, B.getInt32(10)}, {}, "asif.up");
    return B.CreateFMA(G, B.CreateFMA(Neg, G, One), G, {}, "asif.reciprocal");
  }
};
} // namespace asif

#endif
