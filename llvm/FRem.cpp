// Optional LLVM 23 plugin that computes fmod inline and in vectors.
//
// LLVM lowers frem to one fmod call per element. For nonnegative finite words
// a and c with a small enough quotient, one division, one truncation, one exact
// residual and one conditional addition give the exact remainder
// (AsIf.Optimizations.Remainder). With a fused multiply-add the residual is one
// operation, and the quotient may reach 2^(p+1). Without it a binary64 divisor is
// split in two and binary32 computes in binary64, for quotients below 2^26 and 2^29.
// A second step extends either range. libm computes everything else.
//
// Before LoopVectorize a scalar frem or fmod call in an innermost loop becomes a
// call that names its vector variants, unless it feeds itself: such a loop would
// wait for each division, where fmod returns early. Afterwards vector calls are
// expanded, and so are scalar calls in the remainder of a vectorized loop. Any
// other scalar call is restored.
//
// fmod sets errno to EDOM for an infinite dividend or a zero divisor. libm computes
// those lanes, so it sets errno too. The marked call keeps its effect on errno, so nothing that
// reads errno can move across it.
#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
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
// Calls without and with an effect on errno.
constexpr StringLiteral Pure("asif.frem."), Errno("asif.fmod.");
constexpr StringLiteral Variants("vector-function-abi-variant");

static std::string name(Type *T, bool SetsErrno = false, bool Masked = false) {
  std::string S(SetsErrno ? Errno : Pure);
  if (Masked)
    S += "m.";
  if (auto *V = dyn_cast<FixedVectorType>(T))
    S += "v" + std::to_string(V->getNumElements());
  return S + "f" + std::to_string(T->getScalarSizeInBits());
}

static Type *like(Type *T, Type *Element) {
  if (auto *V = dyn_cast<FixedVectorType>(T))
    return FixedVectorType::get(Element, V->getNumElements());
  return Element;
}

static Function *declare(Module &M, Type *T, bool SetsErrno, bool Masked = false) {
  SmallVector<Type *> Args{T, T};
  if (Masked)
    Args.push_back(like(T, Type::getInt1Ty(M.getContext())));
  auto *F = cast<Function>(
      M.getOrInsertFunction(name(T, SetsErrno, Masked), FunctionType::get(T, Args, false))
          .getCallee());
  F->setDoesNotThrow();
  F->setWillReturn();
  F->addFnAttr(Attribute::NoFree);
  F->addFnAttr(Attribute::NoSync);
  if (SetsErrno) {
    // Loop access analysis accepts a call with vector variants only if it may read.
    F->setMemoryEffects(MemoryEffects::errnoMemOnly());
  } else {
    F->setDoesNotAccessMemory();
    F->addFnAttr(Attribute::Speculatable);
  }
  return F;
}

enum class Step { None, Fused, Split };

static Step choose(const Function &F, const TargetTransformInfo &TTI, Type *T) {
  for (auto A : {Attribute::StrictFP, Attribute::OptimizeForSize,
                 Attribute::MinSize, Attribute::OptimizeNone})
    if (F.hasFnAttribute(A))
      return Step::None;
  // libm keeps subnormal remainders even where the step would flush them.
  for (auto *S : {&T->getFltSemantics(), &APFloat::IEEEdouble()})
    if (F.getDenormalMode(*S) != DenormalMode::getIEEE())
      return Step::None;
  IntrinsicCostAttributes C(Intrinsic::fma, T, {T, T, T});
  auto Cost = TTI.getIntrinsicInstrCost(C, TargetTransformInfo::TCK_RecipThroughput);
  if (Cost.isValid() && Cost <= 4)
    return Step::Fused;
  auto Width = TTI.getRegisterBitWidth(TargetTransformInfo::RGK_FixedWidthVector);
  return Width.getFixedValue() >= 128 ? Step::Split : Step::None;
}

static bool isFmod(const Instruction &I, const TargetLibraryInfo &TLI) {
  auto *C = dyn_cast<CallInst>(&I);
  LibFunc F;
  return C && !C->isNoBuiltin() && !C->isStrictFP() && !C->isMustTailCall() &&
         !C->hasOperandBundles() && TLI.getLibFunc(*C, F) && TLI.has(F) &&
         (F == LibFunc_fmod || F == LibFunc_fmodf);
}

// Can nothing else in L read or write errno?
static bool ownsErrno(const Loop *L, const TargetLibraryInfo &TLI, AAResults &AA) {
  const Module *M = L->getHeader()->getModule();
  for (const BasicBlock *BB : L->blocks())
    for (const Instruction &I : *BB) {
      if (!I.mayReadOrWriteMemory() || isFmod(I, TLI))
        continue;
      if (isa<LoadInst, StoreInst>(I)) {
        if (I.isVolatile() || I.isAtomic() ||
            AA.aliasErrno(MemoryLocation::get(&I), M) != AliasResult::NoAlias)
          return false;
        continue;
      }
      auto *C = dyn_cast<CallBase>(&I);
      if (!C || isModOrRefSet(AA.getMemoryEffects(C).getModRef(IRMemLocation::ErrnoMem)))
        return false;
    }
  return true;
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
    return (T->isFloatTy() || T->isDoubleTy()) && choose(F, TTI, T) != Step::None;
  }
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    auto &TTI = AM.getResult<TargetIRAnalysis>(F);
    auto &LI = AM.getResult<LoopAnalysis>(F);
    auto &TLI = AM.getResult<TargetLibraryAnalysis>(F);
    auto &AA = AM.getResult<AAManager>(F);
    SmallVector<Instruction *> Work;
    for (auto &I : instructions(F)) {
      bool Call = isFmod(I, TLI);
      if ((Call || I.getOpcode() == Instruction::FRem) && takes(F, TTI, I.getType()))
        if (const Loop *L = LI.getLoopFor(I.getParent());
            L && L->isInnermost() && !feedsItself(&I, L) && (!Call || ownsErrno(L, TLI, AA)))
          Work.push_back(&I);
    }
    for (auto *I : Work) {
      Type *T = I->getType();
      Module &M = *F.getParent();
      auto *Old = dyn_cast<CallInst>(I);
      Function *Fn = declare(M, T, Old);
      std::string Map;
      auto Add = [&](unsigned N, bool Masked) {
        Function *V = declare(M, FixedVectorType::get(T, N), Old, Masked);
        Map += (Map.empty() ? "" : ",") + std::string("_ZGV_LLVM_") + (Masked ? "M" : "N") +
               std::to_string(N) + "vv_" + Fn->getName().str() + "(" + V->getName().str() + ")";
      };
      for (unsigned N = 2; N <= (T->isDoubleTy() ? 32u : 64u); N *= 2) {
        Add(N, false);
        // A pure call may run on every lane. One that sets errno may not.
        if (Old)
          Add(N, true);
      }
      IRBuilder<> B(I);
      auto *C = B.CreateCall(Fn, {I->getOperand(0), I->getOperand(1)});
      if (Old) {
        C->setAttributes(Old->getAttributes());
        C->setTailCallKind(Old->getTailCallKind());
      }
      C->copyFastMathFlags(I);
      C->addFnAttr(Attribute::get(F.getContext(), Variants, Map));
      C->takeName(I);
      I->replaceAllUsesWith(C);
      I->eraseFromParent();
    }
    return Work.empty() ? PreservedAnalyses::all() : PreservedAnalyses::none();
  }
};

struct Expand {
  Type *T;
  bool SetsErrno;
  Step How;
  // The steps compute in W, which holds every value of T.
  Type *W;
  // A quotient must stay below 2^Limit.
  unsigned Limit;
  Expand(Type *T, bool SetsErrno, Step How) : T(T), SetsErrno(SetsErrno), How(How) {
    // Without a fused operation a binary64 product still holds a binary32
    // divisor times a quotient.
    W = How == Step::Split && T->getScalarType()->isFloatTy()
            ? like(T, Type::getDoubleTy(T->getContext()))
            : T;
    auto Bits = [](Type *V) {
      return APFloat::semanticsPrecision(V->getScalarType()->getFltSemantics());
    };
    unsigned P = Bits(W);
    Limit = How == Step::Fused ? P + 1 : W != T ? P - Bits(T) : P / 2;
  }
  Constant *fp(double V) const { return ConstantFP::get(W, V); }
  Value *magnitude(IRBuilder<> &B, Value *X) const {
    X = B.CreateUnaryIntrinsic(Intrinsic::fabs, X);
    return W == T ? X : B.CreateFPExt(X, W);
  }
  Value *result(IRBuilder<> &B, Value *R, Value *X) const {
    if (W != T)
      R = B.CreateFPTrunc(R, T);
    return B.CreateBinaryIntrinsic(Intrinsic::copysign, R, X);
  }

  // The proved steps. A lane is good if its result is right.
  Value *step(IRBuilder<> &B, Value *A, Value *C, Value *&Good) const {
    Value *Q = B.CreateFDiv(A, C), *R;
    Value *Small = B.CreateFCmpOLT(Q, fp(std::ldexp(1.0, Limit)));
    Good = B.CreateAnd(Small, B.CreateFCmpOLT(C, ConstantFP::getInfinity(W)));
    if (How == Step::Fused) {
      Q = B.CreateUnaryIntrinsic(Intrinsic::trunc, Q);
      R = B.CreateIntrinsic(Intrinsic::fma, {W}, {B.CreateFNeg(Q), C, A});
      return B.CreateSelect(B.CreateFCmpOLT(R, fp(0)), B.CreateFAdd(R, C), R);
    }
    Q = B.CreateFPToSI(B.CreateSelect(Small, Q, fp(0)), like(T, B.getInt32Ty()));
    Q = B.CreateSIToFP(Q, W);
    if (W != T) {
      R = B.CreateFSub(A, B.CreateFMul(Q, C));
    } else {
      // The divisor loses its low bits, so that a small quotient has an exact
      // product with either part.
      unsigned Size = W->getScalarSizeInBits();
      Type *I = like(T, B.getIntNTy(Size));
      Constant *Top = ConstantInt::get(I, APInt::getHighBitsSet(Size, Size - Limit));
      Value *High = B.CreateBitCast(B.CreateAnd(B.CreateBitCast(C, I), Top), W);
      Value *Low = B.CreateFSub(C, High);
      R = B.CreateFSub(B.CreateFSub(A, B.CreateFMul(Q, High)), B.CreateFMul(Q, Low));
    }
    // R is never -0, so adding 0 keeps it.
    return B.CreateFAdd(R, B.CreateSelect(B.CreateFCmpOLT(R, fp(0)), C, fp(0)));
  }

  Value *library(IRBuilder<> &B, Value *X, Value *Y) const {
    if (!SetsErrno)
      return B.CreateFRem(X, Y);
    Type *S = X->getType();
    auto *C = B.CreateCall(B.GetInsertBlock()->getModule()->getOrInsertFunction(
                               S->isFloatTy() ? "fmodf" : "fmod", FunctionType::get(S, {S, S}, false)),
                           {X, Y});
    C->setDoesNotThrow();
    return C;
  }

  // Large quotients take a step by Y 2^K and then one by Y. libm computes every
  // lane that is still not good: larger quotients and all special operands.
  Function *slow(const Function &Like) const {
    Module &M = *const_cast<Module *>(Like.getParent());
    auto &Ctx = T->getContext();
    // Target features decide how vectors are passed, so functions do not share it.
    std::string N = ("asif.slow." + name(T, SetsErrno) + "." + Like.getName()).str();
    Function *F = M.getFunction(N);
    if (F)
      return F;
    F = Function::Create(FunctionType::get(T, {T, T}, false), GlobalValue::InternalLinkage, N, M);
    for (StringRef K : {"target-cpu", "target-features", "tune-cpu",
                        "min-legal-vector-width", "prefer-vector-width"})
      if (Like.hasFnAttribute(K))
        F->addFnAttr(Like.getFnAttribute(K));
    F->addFnAttr(Attribute::NoInline);
    F->addFnAttr(Attribute::Cold);
    F->setDoesNotThrow();
    auto *Entry = BasicBlock::Create(Ctx, "entry", F), *Exit = BasicBlock::Create(Ctx, "exit", F);
    IRBuilder<> B(Entry);
    Value *X = F->getArg(0), *Y = F->getArg(1), *First, *Last;
    Value *A = magnitude(B, X), *C = magnitude(B, Y);
    A = step(B, A, B.CreateFMul(C, fp(std::ldexp(1.0, Limit - 1))), First);
    Value *R = result(B, step(B, A, C, Last), X), *Good = B.CreateAnd(First, Last);
    BasicBlock *Next = BasicBlock::Create(Ctx, "lane", F, Exit);
    B.CreateCondBr(B.CreateAndReduce(Good), Exit, Next);
    IRBuilder<> E(Exit);
    PHINode *Out = E.CreatePHI(T, 2);
    E.CreateRet(Out);
    Out->addIncoming(R, Entry);
    B.SetInsertPoint(Next);
    for (unsigned I = 0, N = cast<FixedVectorType>(T)->getNumElements(); I < N; ++I) {
      BasicBlock *Here = B.GetInsertBlock(), *Call = BasicBlock::Create(Ctx, "call", F, Exit),
                 *Join = BasicBlock::Create(Ctx, "join", F, Exit);
      B.CreateCondBr(B.CreateExtractElement(Good, I), Join, Call);
      B.SetInsertPoint(Call);
      Value *V = library(B, B.CreateExtractElement(X, I), B.CreateExtractElement(Y, I));
      V = B.CreateInsertElement(R, V, I);
      B.CreateBr(Join);
      B.SetInsertPoint(Join);
      PHINode *Phi = B.CreatePHI(T, 2);
      Phi->addIncoming(R, Here);
      Phi->addIncoming(V, Call);
      R = Phi;
    }
    Out->addIncoming(R, B.GetInsertBlock());
    B.CreateBr(Exit);
    return F;
  }

  void call(CallInst *CI) const {
    IRBuilder<> B(CI);
    Value *X = B.CreateFreeze(CI->getArgOperand(0)), *Y = B.CreateFreeze(CI->getArgOperand(1));
    if (CI->arg_size() == 3) {
      // An idle lane computes the remainder of 0 by 1.
      Value *Mask = B.CreateFreeze(CI->getArgOperand(2));
      X = B.CreateSelect(Mask, X, ConstantFP::get(T, 0));
      Y = B.CreateSelect(Mask, Y, ConstantFP::get(T, 1));
    }
    Value *A = magnitude(B, X), *C = magnitude(B, Y), *Good;
    // One element that is already reduced returns early, as in libm. The slower
    // step would lose to that.
    bool Early = How == Step::Split && !T->isVectorTy();
    BasicBlock *Start = CI->getParent();
    Instruction *At = CI;
    if (Early) {
      At = SplitBlockAndInsertIfThen(B.CreateNot(B.CreateFCmpOLT(A, C)), CI, false);
      B.SetInsertPoint(At);
    }
    Value *R = result(B, step(B, A, C, Good), X);
    Value *Any = B.CreateNot(T->isVectorTy() ? B.CreateAndReduce(Good) : Good);
    BasicBlock *Fast = At->getParent();
    auto *Term = SplitBlockAndInsertIfThen(Any, At, false, MDBuilder(CI->getContext()).createUnlikelyBranchWeights());
    IRBuilder<> S(Term);
    Value *V = T->isVectorTy() ? cast<Value>(S.CreateCall(slow(*CI->getFunction()), {X, Y}))
                               : library(S, X, Y);
    auto Join = [&](Value *V0, BasicBlock *B0, Value *V1, Instruction *From, Instruction *To) {
      B.SetInsertPoint(To);
      PHINode *Phi = B.CreatePHI(T, 2);
      Phi->addIncoming(V0, B0);
      Phi->addIncoming(V1, From->getParent());
      return Phi;
    };
    R = Join(R, Fast, V, Term, At);
    if (Early)
      R = Join(X, Start, R, At, CI);
    CI->replaceAllUsesWith(R);
    CI->eraseFromParent();
  }
};

static bool besideVector(CallInst *C, const LoopInfo &LI) {
  const Loop *L = LI.getLoopFor(C->getParent());
  return L && getBooleanLoopAttribute(L, "llvm.loop.isvectorized");
}

static void restore(CallInst *C, bool SetsErrno) {
  IRBuilder<> B(C);
  Value *R = Expand(C->getType(), SetsErrno, Step::Fused)
                 .library(B, C->getArgOperand(0), C->getArgOperand(1));
  if (auto *New = dyn_cast<CallInst>(R)) {
    New->setAttributes(C->getAttributes().removeFnAttribute(C->getContext(), Variants));
    New->setTailCallKind(C->getTailCallKind());
  }
  if (auto *I = dyn_cast<Instruction>(R)) {
    I->copyFastMathFlags(C);
    I->takeName(C);
  }
  C->replaceAllUsesWith(R);
  C->eraseFromParent();
}

struct Lower : PassInfoMixin<Lower> {
  // For tests: use the split step even where a fused one exists.
  bool Split;
  explicit Lower(bool Split = false) : Split(Split) {}
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &AM) {
    auto &FAM = AM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();
    SmallVector<std::pair<CallInst *, bool>> Work;
    SmallVector<Function *> Dead;
    for (Function &F : M)
      if (bool E = F.getName().starts_with(Errno);
          F.isDeclaration() && (E || F.getName().starts_with(Pure))) {
        Dead.push_back(&F);
        for (User *U : F.users())
          if (auto *C = dyn_cast<CallInst>(U); C && C->getCalledFunction() == &F)
            Work.push_back({C, E});
      }
    // Decide before expanding, since expansion splits blocks.
    DenseMap<Function *, SmallVector<std::pair<CallInst *, bool>>> Scalar;
    SmallVector<std::tuple<CallInst *, bool, Step>> Inline;
    auto Take = [&](CallInst *C, bool E) {
      Type *S = C->getType()->getScalarType();
      Function &F = *C->getFunction();
      Step How = Split ? Step::Split
                 : S->isHalfTy() ? Step::Fused
                                 : choose(F, FAM.getResult<TargetIRAnalysis>(F), S);
      Inline.push_back({C, E, How});
    };
    for (auto [C, E] : Work)
      if (C->getType()->isVectorTy())
        Take(C, E);
      else
        Scalar[C->getFunction()].push_back({C, E});
    for (auto &[F, Calls] : Scalar) {
      DominatorTree DT(*F);
      LoopInfo LI(DT);
      for (auto [C, E] : Calls)
        if (besideVector(C, LI))
          Take(C, E);
        else
          restore(C, E);
    }
    for (auto [C, E, How] : Inline)
      Expand(C->getType(), E, How).call(C);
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
              else if (N == "as-if-frem-lower" || N == "as-if-frem-lower-split")
                PM.addPass(Lower(N.ends_with("split")));
              else
                return false;
              return true;
            });
          }};
}
