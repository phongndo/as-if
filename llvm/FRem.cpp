// Optional LLVM 23 plugin that computes `frem` inline and in vectors.
//
// LLVM lowers frem to one fmod call per element. For nonnegative finite words
// a and c with RN(a / c) < 2^(p+1), one division, one truncation, one fused
// multiply-add and one conditional addition give the exact remainder
// (AsIf.Optimizations.Remainder). Other lanes reduce by c 2^k first.
//
// Before LoopVectorize a scalar frem in an innermost loop becomes a call that
// names its vector variants, unless it feeds itself: such a loop would wait for
// each division, where fmod returns early. Afterwards vector calls are expanded,
// and so are scalar calls in the remainder of a vectorized loop. Any other
// scalar call becomes frem again.
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/IR/Module.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include <cmath>
using namespace llvm;
namespace {
constexpr StringLiteral Prefix("asif.frem.");

static std::string name(Type *T) {
  std::string S(Prefix);
  if (auto *V = dyn_cast<FixedVectorType>(T))
    S += "v" + std::to_string(V->getNumElements());
  return S + "f" + std::to_string(T->getScalarSizeInBits());
}

static Function *declare(Module &M, Type *T) {
  auto *F = cast<Function>(
      M.getOrInsertFunction(name(T), FunctionType::get(T, {T, T}, false))
          .getCallee());
  F->setDoesNotAccessMemory();
  F->setDoesNotThrow();
  F->setWillReturn();
  F->addFnAttr(Attribute::NoFree);
  F->addFnAttr(Attribute::NoSync);
  F->addFnAttr(Attribute::Speculatable);
  return F;
}

// Without a fused multiply-add instruction the step would call fmaf.
static bool target(Function &F, const TargetTransformInfo &TTI, Type *T) {
  for (auto A : {Attribute::StrictFP, Attribute::OptimizeForSize,
                 Attribute::MinSize, Attribute::OptimizeNone})
    if (F.hasFnAttribute(A))
      return false;
  IntrinsicCostAttributes C(Intrinsic::fma, T, {T, T, T});
  auto Cost = TTI.getIntrinsicInstrCost(C, TargetTransformInfo::TCK_RecipThroughput);
  return Cost.isValid() && Cost <= 4;
}

// Does I use its own result from an earlier iteration of L?
static bool feedsItself(const Instruction *I, const Loop *L) {
  SmallPtrSet<const Instruction *, 16> Seen;
  SmallVector<const Instruction *> Work{I};
  while (!Work.empty())
    for (const Use &U : Work.pop_back_val()->operands())
      if (auto *D = dyn_cast<Instruction>(U); D && L->contains(D)) {
        if (D == I)
          return true;
        if (Seen.insert(D).second)
          Work.push_back(D);
      }
  return false;
}

struct Mark : PassInfoMixin<Mark> {
  // Binary16 is for tests, which can try every pair of words.
  bool Half;
  explicit Mark(bool Half = false) : Half(Half) {}
  bool takes(Function &F, const TargetTransformInfo &TTI, Type *T) const {
    if (Half)
      return T->isHalfTy();
    return (T->isFloatTy() || T->isDoubleTy()) && target(F, TTI, T);
  }
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    auto &TTI = AM.getResult<TargetIRAnalysis>(F);
    auto &LI = AM.getResult<LoopAnalysis>(F);
    SmallVector<BinaryOperator *> Work;
    for (auto &I : instructions(F))
      if (I.getOpcode() == Instruction::FRem &&
          takes(F, TTI, I.getType()))
        if (const Loop *L = LI.getLoopFor(I.getParent());
            L && L->isInnermost() && !feedsItself(&I, L))
          Work.push_back(cast<BinaryOperator>(&I));
    for (auto *I : Work) {
      Type *T = I->getType();
      Module &M = *F.getParent();
      Function *Fn = declare(M, T);
      std::string Map;
      for (unsigned N = 2; N <= (T->isDoubleTy() ? 32u : 64u); N *= 2) {
        Function *V = declare(M, FixedVectorType::get(T, N));
        Map += (Map.empty() ? "" : ",") + ("_ZGV_LLVM_N" + std::to_string(N)) +
               "vv_" + Fn->getName().str() + "(" + V->getName().str() + ")";
      }
      IRBuilder<> B(I);
      auto *C = B.CreateCall(Fn, {I->getOperand(0), I->getOperand(1)});
      C->copyFastMathFlags(I);
      C->addFnAttr(Attribute::get(F.getContext(), "vector-function-abi-variant", Map));
      C->takeName(I);
      I->replaceAllUsesWith(C);
      I->eraseFromParent();
    }
    return Work.empty() ? PreservedAnalyses::all() : PreservedAnalyses::none();
  }
};

struct Expand {
  Type *T;
  unsigned P;
  explicit Expand(Type *T)
      : T(T), P(APFloat::semanticsPrecision(T->getScalarType()->getFltSemantics())) {}
  static Type *ints(Type *T) {
    Type *I = IntegerType::get(T->getContext(), T->getScalarSizeInBits());
    if (auto *V = dyn_cast<FixedVectorType>(T))
      return FixedVectorType::get(I, V->getNumElements());
    return I;
  }
  Constant *fp(double V) const { return ConstantFP::get(T, V); }
  Constant *inf() const { return ConstantFP::getInfinity(T); }
  Constant *limit() const { return fp(std::ldexp(1.0, P + 1)); }

  // The proved step. Q is the truncated quotient.
  Value *step(IRBuilder<> &B, Value *A, Value *C, Value *&Q) const {
    Q = B.CreateUnaryIntrinsic(Intrinsic::trunc, B.CreateFDiv(A, C));
    Value *R = B.CreateIntrinsic(Intrinsic::fma, {T}, {B.CreateFNeg(Q), C, A});
    return B.CreateSelect(B.CreateFCmpOLT(R, fp(0)), B.CreateFAdd(R, C), R);
  }

  Function *wide(Module &M, const Function &Like) const {
    std::string N = "asif.wide." + name(T);
    // Target features decide how vectors are passed, so do not share.
    N += "." + Like.getName().str();
    if (auto *F = M.getFunction(N))
      return F;
    auto *F = Function::Create(FunctionType::get(T, {T, T}, false),
                               GlobalValue::InternalLinkage, N, M);
    for (StringRef K : {"target-cpu", "target-features", "tune-cpu",
                        "min-legal-vector-width", "prefer-vector-width"})
      if (Like.hasFnAttribute(K))
        F->addFnAttr(Like.getFnAttribute(K));
    F->addFnAttr(Attribute::NoInline);
    F->addFnAttr(Attribute::Cold);
    F->setDoesNotThrow();
    F->setDoesNotAccessMemory();
    auto &Ctx = M.getContext();
    auto *Entry = BasicBlock::Create(Ctx, "entry", F),
         *Loop = BasicBlock::Create(Ctx, "loop", F),
         *Body = BasicBlock::Create(Ctx, "body", F),
         *Exit = BasicBlock::Create(Ctx, "exit", F);
    Value *X = F->getArg(0), *Y = F->getArg(1), *Q;
    Type *I = ints(T);
    IRBuilder<> B(Entry);
    Value *A = B.CreateUnaryIntrinsic(Intrinsic::fabs, X), *C0 = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y);
    Value *Ok = B.CreateAnd(B.CreateFCmpOLT(A, inf()),
                            B.CreateAnd(B.CreateFCmpOGT(C0, fp(0)), B.CreateFCmpOLE(C0, inf())));
    Value *Run = B.CreateAnd(Ok, B.CreateFCmpOLT(C0, inf()));
    Value *A0 = B.CreateSelect(Run, A, fp(0)), *C = B.CreateSelect(Run, C0, fp(1));
    Value *Up = B.CreateBitCast(B.CreateFMul(C, fp(std::ldexp(1.0, P))), I);
    B.CreateBr(Loop);
    B.SetInsertPoint(Loop);
    PHINode *R = B.CreatePHI(T, 2);
    R->addIncoming(A0, Entry);
    Value *Big = B.CreateFCmpOGE(B.CreateFDiv(R, C), limit());
    B.CreateCondBr(T->isVectorTy() ? B.CreateOrReduce(Big) : Big, Body, Exit);
    B.SetInsertPoint(Body);
    Value *K = B.CreateSub(B.CreateSub(B.CreateLShr(B.CreateBitCast(R, I), P - 1),
                                       B.CreateLShr(Up, P - 1)),
                           ConstantInt::get(I, P - 1));
    K = B.CreateBinaryIntrinsic(Intrinsic::smax, K, ConstantInt::get(I, 0));
    Value *S = B.CreateBitCast(B.CreateAdd(Up, B.CreateShl(K, P - 1)), T);
    R->addIncoming(B.CreateSelect(Big, step(B, R, S, Q), R), Body);
    B.CreateBr(Loop);
    B.SetInsertPoint(Exit);
    Value *Z = B.CreateSelect(Run, step(B, R, C, Q), A);
    // The invalid cases, as libm computes them. The sign of a NaN is visible
    // when it is printed, so it must not come from X.
    Value *N0 = B.CreateFMul(X, Y);
    B.CreateRet(B.CreateSelect(Ok, B.CreateBinaryIntrinsic(Intrinsic::copysign, Z, X),
                               B.CreateFDiv(N0, N0)));
    return F;
  }

  void call(CallInst *CI) const {
    IRBuilder<> B(CI);
    Value *X = B.CreateFreeze(CI->getArgOperand(0)), *Y = B.CreateFreeze(CI->getArgOperand(1)), *Q;
    Value *A = B.CreateUnaryIntrinsic(Intrinsic::fabs, X), *C = B.CreateUnaryIntrinsic(Intrinsic::fabs, Y);
    Value *R = B.CreateBinaryIntrinsic(Intrinsic::copysign, step(B, A, C, Q), X);
    Value *Bad = B.CreateOr(B.CreateFCmpUGE(Q, limit()), B.CreateFCmpUGE(C, inf()));
    if (T->isVectorTy())
      Bad = B.CreateOrReduce(Bad);
    BasicBlock *Fast = CI->getParent();
    auto *Term = SplitBlockAndInsertIfThen(Bad, CI, false, MDBuilder(CI->getContext()).createUnlikelyBranchWeights());
    IRBuilder<> S(Term);
    Value *W = T->isVectorTy()
                   ? cast<Value>(S.CreateCall(wide(*CI->getModule(), *CI->getFunction()), {X, Y}))
                   : S.CreateFRem(X, Y);
    B.SetInsertPoint(CI);
    PHINode *Phi = B.CreatePHI(T, 2);
    Phi->addIncoming(R, Fast);
    Phi->addIncoming(W, Term->getParent());
    CI->replaceAllUsesWith(Phi);
    CI->eraseFromParent();
  }
};

static bool besideVector(CallInst *C, const LoopInfo &LI) {
  const Loop *L = LI.getLoopFor(C->getParent());
  return L && getBooleanLoopAttribute(L, "llvm.loop.isvectorized");
}

static void restore(CallInst *C) {
  IRBuilder<> B(C);
  Value *R = B.CreateFRem(C->getArgOperand(0), C->getArgOperand(1));
  if (auto *I = dyn_cast<Instruction>(R)) {
    I->copyFastMathFlags(C);
    I->takeName(C);
  }
  C->replaceAllUsesWith(R);
  C->eraseFromParent();
}

struct Lower : PassInfoMixin<Lower> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    SmallVector<CallInst *> Work;
    SmallVector<Function *> Dead;
    for (Function &F : M)
      if (F.isDeclaration() && F.getName().starts_with(Prefix)) {
        Dead.push_back(&F);
        for (User *U : F.users())
          if (auto *C = dyn_cast<CallInst>(U); C && C->getCalledFunction() == &F)
            Work.push_back(C);
      }
    // Decide before expanding, since expansion splits blocks.
    DenseMap<Function *, SmallVector<CallInst *>> Scalar;
    SmallVector<CallInst *> Inline;
    for (auto *C : Work)
      if (C->getType()->isVectorTy())
        Inline.push_back(C);
      else
        Scalar[C->getFunction()].push_back(C);
    for (auto &[F, Calls] : Scalar) {
      DominatorTree DT(*F);
      LoopInfo LI(DT);
      for (auto *C : Calls)
        if (besideVector(C, LI))
          Inline.push_back(C);
        else
          restore(C);
    }
    for (auto *C : Inline)
      Expand(C->getType()).call(C);
    for (auto *F : Dead)
      if (F->use_empty())
        F->eraseFromParent();
    return Dead.empty() ? PreservedAnalyses::all() : PreservedAnalyses::none();
  }
  static bool isRequired() { return true; }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfFRem", LLVM_VERSION_STRING, [](PassBuilder &PB) {
            PB.registerVectorizerStartEPCallback([](FunctionPassManager &PM, OptimizationLevel L) {
              if (L == OptimizationLevel::O2 || L == OptimizationLevel::O3)
                PM.addPass(Mark());
            });
            PB.registerOptimizerLastEPCallback([](ModulePassManager &PM, OptimizationLevel, ThinOrFullLTOPhase) {
              PM.addPass(Lower());
            });
            PB.registerPipelineParsingCallback([](StringRef N, ModulePassManager &PM, ArrayRef<PassBuilder::PipelineElement>) {
              if (N == "as-if-frem-mark" || N == "as-if-frem-mark-half")
                PM.addPass(createModuleToFunctionPassAdaptor(Mark(N.ends_with("half"))));
              else if (N == "as-if-frem-lower")
                PM.addPass(Lower());
              else
                return false;
              return true;
            });
          }};
}
