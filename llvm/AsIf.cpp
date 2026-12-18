// Exact preimages of comparisons in ordinary (unconstrained) LLVM IR.
// See docs/root.md for the numerical rule and its scope.
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/Local.h"
#include <optional>

using namespace llvm;

namespace {
using Pred = FCmpInst::Predicate;
using Edge = std::optional<APFloat>;

// Edges are inclusive upper bounds on the inputs giving a result < C
// and <= C, respectively. An empty edge means no such ordered input.
struct Cuts {
  Edge Strict, Inclusive;
};

// Endpoints have to be handled before applying the product rule:
// infinity times the largest finite number is infinity in IEEE arithmetic.
static APFloat rootCut(APFloat A) {
  if (A.isInfinity() || A.isLargest())
    return A;
  APFloat B = A;
  B.next(/*nextDown=*/false);
  A.multiply(B, APFloat::rmTowardNegative);
  return A;
}

static Cuts rootCuts(APFloat Y) {
  assert(!Y.isNaN());
  if (Y.isZero())
    return {std::nullopt, APFloat::getZero(Y.getSemantics())};
  if (Y.isNegative())
    return {};
  APFloat Prev = Y;
  Prev.next(/*nextDown=*/true);
  return {rootCut(Prev), rootCut(Y)};
}

static Constant *truth(Type *Ty, bool V) {
  return V ? Constant::getAllOnesValue(Ty) : Constant::getNullValue(Ty);
}

// Emit ordinary IR comparisons. In particular, `!(X <= bound)` and
// `X > bound` behave differently for unordered X.
static Value *emit(IRBuilder<> &B, Value *X, Pred P, const Cuts &C,
                   bool NonnegativeDomain) {
  Type *T = X->getType();
  Type *R = T->getWithNewType(B.getInt1Ty());
  // The original had one use of X. Multiple independent choices of an
  // undef operand could violate the interval test. Share one choice.
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  Value *Valid = nullptr;
  auto valid = [&]() -> Value * {
    if (!Valid)
      Valid = B.CreateFCmp(NonnegativeDomain ? FCmpInst::FCMP_OGE
                                             : FCmpInst::FCMP_ORD,
                           X, ConstantFP::getZero(T), "asif.valid");
    return Valid;
  };
  auto le = [&](const Edge &K) -> Value * {
    if (!K)
      return truth(R, false);
    if (K->isInfinity() && !K->isNegative())
      return valid();
    Value *Below = B.CreateFCmpOLE(X, ConstantFP::get(T, *K), "asif.le");
    return NonnegativeDomain ? B.CreateAnd(valid(), Below) : Below;
  };
  auto gt = [&](const Edge &K) -> Value * {
    if (!K)
      return valid();
    if (K->isInfinity() && !K->isNegative())
      return truth(R, false);
    // All nonempty root cuts are >= 0. The strict comparison by itself
    // excludes the invalid (negative or unordered) part of the domain.
    return B.CreateFCmpOGT(X, ConstantFP::get(T, *K), "asif.gt");
  };
  bool Negate = FCmpInst::isUnordered(P);
  if (Negate)
    P = FCmpInst::getInversePredicate(P);
  Value *V;
  switch (P) {
  case FCmpInst::FCMP_FALSE: V = truth(R, false); break;
  case FCmpInst::FCMP_OEQ: V = B.CreateAnd(gt(C.Strict), le(C.Inclusive)); break;
  case FCmpInst::FCMP_OGT: V = gt(C.Inclusive); break;
  case FCmpInst::FCMP_OGE: V = gt(C.Strict); break;
  case FCmpInst::FCMP_OLT: V = le(C.Strict); break;
  case FCmpInst::FCMP_OLE: V = le(C.Inclusive); break;
  case FCmpInst::FCMP_ONE: V = B.CreateOr(le(C.Strict), gt(C.Inclusive)); break;
  case FCmpInst::FCMP_ORD: V = valid(); break;
  case FCmpInst::FCMP_TRUE: V = truth(R, true); break;
  default: llvm_unreachable("expected an ordered predicate");
  }
  return Negate ? B.CreateNot(V) : V;
}

static bool fold(FCmpInst &Cmp) {
  Type *T = Cmp.getOperand(0)->getType()->getScalarType();
  if (!(T->isFloatTy() || T->isDoubleTy() || T->isHalfTy() || T->isBFloatTy()) ||
      Cmp.getFunction()->getDenormalMode(T->getFltSemantics()) !=
          DenormalMode::getIEEE() ||
      Cmp.getFastMathFlags().any())
    return false;
  Pred P = Cmp.getPredicate();
  Value *Arg = Cmp.getOperand(0);
  auto *Y = dyn_cast<ConstantFP>(Cmp.getOperand(1));
  if (!Y) {
    Y = dyn_cast<ConstantFP>(Arg);
    if (!Y)
      return false;
    Arg = Cmp.getOperand(1);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *S = dyn_cast<IntrinsicInst>(Arg);
  if (!S || S->getIntrinsicID() != Intrinsic::sqrt || !S->hasOneUse() ||
      S->hasOperandBundles() || S->isMustTailCall() ||
      S->hasFnAttr(Attribute::StrictFP) || S->getFastMathFlags().any() ||
      S->getMetadata(LLVMContext::MD_fpmath))
    return false;
  IRBuilder<> B(&Cmp);
  Value *Result =
      Y->isNaN() ? truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0)
                 : emit(B, S->getArgOperand(0), P, rootCuts(Y->getValueAPF()),
                        /*NonnegativeDomain=*/true);
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(S);
  return true;
}

struct AsIfPass : OptionalPassInfoMixin<AsIfPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    if (F.hasFnAttribute(Attribute::StrictFP))
      return PreservedAnalyses::all();
    // Folding a comparison can delete other dead instructions.
    SmallVector<WeakTrackingVH> Worklist;
    for (Instruction &I : instructions(F))
      if (isa<FCmpInst>(I))
        Worklist.push_back(&I);
    bool Changed = false;
    for (Value *V : Worklist)
      if (auto *Cmp = dyn_cast_if_present<FCmpInst>(V))
        Changed |= fold(*Cmp);
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "as-if", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &FPM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name != "as-if")
                    return false;
                  FPM.addPass(AsIfPass());
                  return true;
                });
          }};
}
