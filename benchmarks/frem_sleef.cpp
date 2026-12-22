// Benchmark arm: the loops that FRem vectorizes, with SLEEF's vector fmod in
// place of the inline step and libm for single elements. This is what a SLEEF
// mapping for x86 would give, which LLVM 23 has only for Arm and RISC-V. Load it
// before FRem: its callback then runs first and leaves FRem nothing to expand.
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
using namespace llvm;
namespace {
struct Sleef : PassInfoMixin<Sleef> {
  static bool isRequired() { return true; }

  static bool has(const Function &F, StringRef Feature) {
    return F.getFnAttribute("target-features").getValueAsString().contains(Feature);
  }

  static Value *native(IRBuilder<> &B, Module &M, Value *X, Value *Y) {
    auto *T = cast<FixedVectorType>(X->getType());
    unsigned N = T->getNumElements(), Bits = N * T->getScalarSizeInBits();
    bool F32 = T->getElementType()->isFloatTy();
    if (Bits != 128 && Bits != 256 && Bits != 512)
      return B.CreateFRem(X, Y);
    bool Fused = has(*B.GetInsertBlock()->getParent(), "+avx2");
    std::string Name = std::string("Sleef_fmod") + (F32 ? "f" : "d") + std::to_string(N) +
                       (Bits == 512 ? "_avx512f" : Bits == 256 ? "_avx2" : Fused ? "_avx2128" : "_sse2");
    auto *S = cast<Function>(
        M.getOrInsertFunction(Name, FunctionType::get(T, {T, T}, false)).getCallee());
    S->setDoesNotAccessMemory();
    S->setDoesNotThrow();
    return B.CreateCall(S, {X, Y});
  }

  // Halve vectors that are wider than a register, as legalization would.
  static Value *split(IRBuilder<> &B, Module &M, Value *X, Value *Y, unsigned Register) {
    auto *T = cast<FixedVectorType>(X->getType());
    unsigned N = T->getNumElements();
    if (N * T->getScalarSizeInBits() <= Register)
      return native(B, M, X, Y);
    SmallVector<int> Low, High, All;
    for (unsigned I = 0; I < N; ++I) {
      (I < N / 2 ? Low : High).push_back(I);
      All.push_back(I);
    }
    auto Half = [&](ArrayRef<int> Mask) {
      return split(B, M, B.CreateShuffleVector(X, Mask), B.CreateShuffleVector(Y, Mask), Register);
    };
    Value *A = Half(Low), *C = Half(High);
    return B.CreateShuffleVector(A, C, All);
  }

  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    for (Function &F : M) {
      SmallVector<CallInst *> Work;
      for (Instruction &I : instructions(F))
        if (auto *C = dyn_cast<CallInst>(&I))
          if (auto *G = C->getCalledFunction(); G && G->getName().starts_with("asif.frem."))
            Work.push_back(C);
      unsigned Register = has(F, "+avx512f") ? 512 : has(F, "+avx2") ? 256 : 128;
      for (CallInst *C : Work) {
        IRBuilder<> B(C);
        Value *X = C->getArgOperand(0), *Y = C->getArgOperand(1);
        C->replaceAllUsesWith(C->getType()->isVectorTy() ? split(B, M, X, Y, Register)
                                                         : B.CreateFRem(X, Y));
        C->eraseFromParent();
      }
    }
    return PreservedAnalyses::none();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "FRemSleef", LLVM_VERSION_STRING, [](PassBuilder &PB) {
            PB.registerOptimizerLastEPCallback(
                [](ModulePassManager &PM, OptimizationLevel, ThinOrFullLTOPhase) { PM.addPass(Sleef()); });
          }};
}
