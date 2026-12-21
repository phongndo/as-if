// Negative control for OrderedMean.cpp. Use the same pipeline hook and
// prepare the same canonical loop form. Omit only the versioning pass.
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/LCSSA.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"

using namespace llvm;
extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "PrepareOnly", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerVectorizerStartEPCallback(
                [](FunctionPassManager &PM, OptimizationLevel L) {
                  if (L == OptimizationLevel::O3) {
                    PM.addPass(LoopSimplifyPass());
                    PM.addPass(LCSSAPass());
                  }
                });
          }};
}
