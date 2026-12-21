#ifndef AS_IF_LLVM_MATH_CONTRACT_H
#define AS_IF_LLVM_MATH_CONTRACT_H

#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/Support/CommandLine.h"
#include <cfenv>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif

namespace asif {

// Opt-in for controlled experiments. A normal invocation must not infer
// the rounding of a library routine from its spelling or purity.
// See docs/compiler-audit.md for the exact additional assumptions.
inline llvm::cl::opt<bool> AssumeMathContract(
    "as-if-assume-math-contract", llvm::cl::init(false),
    llvm::cl::desc("Assume as-if rne-v1 math bindings throughout the module"));

// A preimage may require several comparisons. Give them the same choice
// for every bit that would otherwise be undef at the original single use.
inline llvm::Value *stableInput(llvm::IRBuilder<> &B, llvm::Value *X) {
  return llvm::isGuaranteedNotToBeUndefOrPoison(X)
             ? X
             : B.CreateFreeze(X, "asif.input");
}

// Freezing at the comparison binds one choice per dynamic comparison.
// This is insufficient for an earlier call observed repeatedly in a loop.
// Require the entire matched use chain (including e.g. the reciprocal)
// in one block if any argument is potentially unstable. Stop at the
// comparator: its own users consume a defined bit. Reject cycles.
inline bool stableChoiceScope(const llvm::CallInst &Call) {
  using namespace llvm;
  if (llvm::all_of(Call.args(), [](const Use &Arg) {
        return isGuaranteedNotToBeUndefOrPoison(Arg.get());
      }))
    return true;
  const Instruction *It = &Call;
  while (It->hasOneUse()) {
    const auto *Next = dyn_cast<Instruction>(*It->user_begin());
    if (!Next || Next->getParent() != Call.getParent() || isa<PHINode>(Next))
      return false;
    if (isa<FCmpInst>(Next))
      return true;
    It = Next;
  }
  return false;
}

// For scalar comparisons, the constant predicates and a NaN threshold
// need no range search. LLVM isUnordered deliberately excludes FCMP_TRUE.
// Call only after the call eligibility and single-use checks.
inline bool foldTrivialComparison(llvm::FCmpInst *Cmp, llvm::CallInst *Call,
                                  const llvm::APFloat &Threshold) {
  using namespace llvm;
  auto P = Cmp->getPredicate();
  if (P != FCmpInst::FCMP_TRUE && P != FCmpInst::FCMP_FALSE && !Threshold.isNaN())
    return false;
  bool Result = P == FCmpInst::FCMP_TRUE || FCmpInst::isUnordered(P);
  Cmp->replaceAllUsesWith(ConstantInt::get(Cmp->getType(), Result));
  Cmp->eraseFromParent();
  Call->eraseFromParent();
  return true;
}

// Shared gate for named functions and libm-like intrinsics. Individual
// matchers must additionally check the particular symbol, arity and shape.
inline llvm::Function *mathFunction(const llvm::CallInst *Call) {
  using namespace llvm;
  if (!Call || !Call->hasOneUse() || Call->hasOperandBundles() ||
      Call->isMustTailCall() || Call->isNoBuiltin() || Call->isConvergent() ||
      Call->hasFnAttr(Attribute::StrictFP) ||
      Call->hasFnAttr(Attribute::NoReturn) ||
      Call->hasFnAttr(Attribute::ReturnsTwice) ||
      !Call->doesNotAccessMemory() || !Call->willReturn() ||
      !Call->doesNotThrow() || Call->getMetadata(LLVMContext::MD_fpmath))
    return nullptr;

  Function *Callee = Call->getCalledFunction();
  if (!Callee || !Callee->isDeclaration() || Callee->isInterposable() ||
      Callee->isVarArg() || Callee->getCallingConv() != CallingConv::C ||
      Call->getCallingConv() != CallingConv::C)
    return nullptr;

  Type *Ty = Call->getType()->getScalarType();
  if (!(Ty->isFloatTy() || Ty->isDoubleTy()) || Call->getFastMathFlags().any())
    return nullptr;
  for (const Use &Arg : Call->args())
    if (Arg->getType() != Call->getType())
      return nullptr;
  const Function *Caller = Call->getFunction();
  if (Caller->hasFnAttribute(Attribute::StrictFP) ||
      Caller->getDenormalMode(Ty->getFltSemantics()) != DenormalMode::getIEEE() ||
      Callee->getDenormalMode(Ty->getFltSemantics()) != DenormalMode::getIEEE())
    return nullptr;
  if (auto *Cmp = dyn_cast<FCmpInst>(*Call->user_begin()))
    if (Cmp->getFastMathFlags().any())
      return nullptr;

  if (!stableChoiceScope(*Call))
    return nullptr;
  // This includes the search for comparisons of 1 / llvm.sqrt(x).
  if (std::fegetround() != FE_TONEAREST)
    return nullptr;
#if defined(__SSE__)
  if (_mm_getcsr() & 0xe040u) // rounding control, FTZ, DAZ
    return nullptr;
#endif
  if (Callee->getIntrinsicID() == Intrinsic::sqrt ||
      Callee->getIntrinsicID() == Intrinsic::fabs)
    return Callee;
  Attribute Binding = Call->getFnAttr("as-if-math");
  if (Binding.isValid() ? Binding.getValueAsString() != "rne-v1"
                        : !AssumeMathContract)
    return nullptr;
  return Callee;
}

} // namespace asif
#endif
