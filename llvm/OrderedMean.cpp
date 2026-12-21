// Stand-alone plugin. Loading it explicitly registers a pre-vectorizer
// versioning pass. No run-time library, external symbols or target intrinsics.
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/LCSSA.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"

using namespace llvm;
using namespace llvm::PatternMatch;
namespace {
// One rotated loop with exactly two phis, an inbounds address, a
// simple load, a square, a widening, an add, an increment, a comparison
// and a branch. Account for every instruction and every live-out.
// The slow path keeps this loop intact.
struct Pattern {
  BasicBlock *Pre;
  PHINode *Exit;
  Value *Base;
  Value *Count;
  bool Divide;
};

static bool strict(const Instruction &I) {
  return !I.getFastMathFlags().any() && !I.getMetadata(LLVMContext::MD_fpmath);
}

// Accept an argument or a constant count, optionally zero extended.
// There is one value across all uses, including the exit division.
static Value *source(Value *N) {
  if (auto *Z = dyn_cast<ZExtInst>(N))
    N = Z->getOperand(0);
  if (isa<ConstantInt>(N))
    return N;
  if (auto *A = dyn_cast<Argument>(N))
    if (A->hasAttribute(Attribute::NoUndef))
      return N;
  return nullptr;
}

static Instruction *sole(Value *V) {
  return V && V->hasOneUse() ? dyn_cast<Instruction>(*V->user_begin())
                             : nullptr;
}

// There must be no other observation of the sum. In the mean case
// only use a conversion of the very same trip count. An intervening
// phi can merge the zero-trip value from outside the original loop.
static bool observation(Pattern &P) {
  Instruction *I = sole(P.Exit);
  if (isa_and_nonnull<PHINode>(I)) {
    if (!strict(*I))
      return false;
    I = sole(I);
  }
  if (!I)
    return false;
  P.Divide = I->getOpcode() == Instruction::FDiv;
  if (P.Divide) {
    auto *D = dyn_cast<UIToFPInst>(I->getOperand(1));
    if (!D || !strict(*I) || !strict(*D) || !D->getSrcTy()->isIntegerTy() ||
        source(D->getOperand(0)) != source(P.Count))
      return false;
    I = sole(I);
  }
  return isa_and_nonnull<FPTruncInst>(I) && I->getType()->isFloatTy() &&
         strict(*I);
}

static bool find(BasicBlock &BB, Pattern &P) {
  auto *Br = dyn_cast<CondBrInst>(BB.getTerminator());
  if (!Br || Br->getMetadata("asif.ordered") || BB.size() != 10 ||
      BB.hasAddressTaken())
    return false;
  auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
  if (!Cmp || !Cmp->isEquality() || Cmp->getParent() != &BB)
    return false;
  bool Eq = Cmp->getPredicate() == ICmpInst::ICMP_EQ;
  if (Br->getSuccessor(Eq) != &BB)
    return false;
  BasicBlock *End = Br->getSuccessor(!Eq);
  if (End == &BB || End->getSinglePredecessor() != &BB || End->phis().empty())
    return false;
  P.Exit = &*End->phis().begin();
  if (!P.Exit->getType()->isDoubleTy() || !P.Exit->hasOneUse() ||
      !strict(*P.Exit) || std::next(End->phis().begin()) != End->phis().end())
    return false;
  auto *Add = dyn_cast<BinaryOperator>(P.Exit->getIncomingValue(0));
  if (!Add || Add->getParent() != &BB ||
      Add->getOpcode() != Instruction::FAdd || !strict(*Add) ||
      !Add->hasNUses(2))
    return false;
  auto *S = dyn_cast<PHINode>(Add->getOperand(0));
  auto *Ext = dyn_cast<FPExtInst>(Add->getOperand(1));
  if (!S) {
    S = dyn_cast<PHINode>(Add->getOperand(1));
    Ext = dyn_cast<FPExtInst>(Add->getOperand(0));
  }
  if (!S || S->getParent() != &BB || !S->hasOneUse() || !strict(*S) ||
      S->getNumIncomingValues() != 2 ||
      S->getIncomingValueForBlock(&BB) != Add || !Ext ||
      Ext->getParent() != &BB || !Ext->hasOneUse() ||
      !Ext->getSrcTy()->isFloatTy() || !strict(*Ext))
    return false;
  P.Pre = S->getIncomingBlock(S->getIncomingBlock(0) == &BB);
  if (P.Pre == &BB || !isa<UncondBrInst>(P.Pre->getTerminator()) ||
      !match(S->getIncomingValueForBlock(P.Pre), m_PosZeroFP()))
    return false;
  auto *Mul = dyn_cast<BinaryOperator>(Ext->getOperand(0));
  if (!Mul || Mul->getParent() != &BB ||
      Mul->getOpcode() != Instruction::FMul || !Mul->hasOneUse() ||
      !strict(*Mul) || Mul->getOperand(0) != Mul->getOperand(1))
    return false;
  auto *L = dyn_cast<LoadInst>(Mul->getOperand(0));
  if (!L || L->getParent() != &BB || !L->isSimple() || !L->hasNUses(2) ||
      L->getPointerAddressSpace() != 0)
    return false;
  auto *G = dyn_cast<GetElementPtrInst>(L->getPointerOperand());
  if (!G || G->getParent() != &BB || !G->hasOneUse() || !G->isInBounds() ||
      G->getNumIndices() != 1 || !G->getSourceElementType()->isSized() ||
      BB.getDataLayout().getTypeAllocSize(G->getSourceElementType()) != 4)
    return false;
  P.Base = G->getPointerOperand();
  auto *I = dyn_cast<PHINode>(G->getOperand(1));
  if (!I || I->getParent() != &BB || !I->getType()->isIntegerTy(64) ||
      !I->hasNUses(2) ||
      !match(I->getIncomingValueForBlock(P.Pre), m_ZeroInt()))
    return false;
  auto *Inc = dyn_cast<BinaryOperator>(I->getIncomingValueForBlock(&BB));
  if (!Inc || Inc->getParent() != &BB || !Inc->hasNUses(2) ||
      Inc->getOpcode() != Instruction::Add || Inc->getOperand(0) != I ||
      !match(Inc->getOperand(1), m_One()) || Cmp->getOperand(0) != Inc ||
      !Cmp->hasOneUse())
    return false;
  P.Count = Cmp->getOperand(1);
  return source(P.Count) && observation(P);
}

static Value *horizontal(IRBuilder<> &B, Value *X) {
  for (int W : {4, 2, 1}) {
    SmallVector<int, 4> L, H;
    for (int I = 0; I < W; I++) {
      L.push_back(I);
      H.push_back(I + W);
    }
    X = B.CreateFAdd(B.CreateShuffleVector(X, L), B.CreateShuffleVector(X, H));
  }
  return B.CreateExtractElement(X, B.getInt32(0));
}

// For nonnegative terms the sum words of any two binary trees
// consuming these same n terms differ by at most n-1. Both narrowed
// endpoints must be identical. Then so are the serial result and the
// speculative tree after the unique observer. See OrderDistance.distance,
// OrderedMean.agree and SquareMean.term_bound. The proof is about values.
// This pass separately checks the structure of the computation.
static void rewrite(BasicBlock &BB, Pattern P) {
  auto &C = BB.getContext();
  auto *F = BB.getParent();
  BB.getTerminator()->setMetadata("asif.ordered", MDNode::get(C, {}));
  auto *End = P.Exit->getParent();
  auto *Slow = P.Pre->splitBasicBlock(P.Pre->getTerminator(), "ordered.slow");
  auto *Vec = BasicBlock::Create(C, "ordered.stripes", F, Slow);
  auto *Check = BasicBlock::Create(C, "ordered.check", F, Slow);
  auto *Tail = BasicBlock::Create(C, "ordered.tail", F, Slow);
  auto *Guard = BasicBlock::Create(C, "ordered.guard", F, Slow);
  P.Pre->getTerminator()->eraseFromParent();
  IRBuilder<> B(P.Pre);
  auto *N = P.Count;
  auto *D = B.getDoubleTy();
  auto *T = B.getFloatTy();
  auto *V = FixedVectorType::get(D, 8);
  auto *W = FixedVectorType::get(T, 8);
  auto *J = B.getInt64Ty();
  // No load until the source loop would execute. A common choice for
  // an indeterminate base or lane suffices on the speculative path.
  // In particular no control flow may depend on a poison sum.
  Value *Base = B.CreateFreeze(P.Base);
  Value *Ok = B.CreateICmpULE(B.CreateSub(N, B.getInt64(32)),
                              B.getInt64(0xffffffff - 32));
  Value *Limit = B.CreateAnd(N, B.getInt64(~uint64_t(31)));
  B.CreateCondBr(Ok, Vec, Slow);

  B.SetInsertPoint(Vec);
  auto *I = B.CreatePHI(J, 2, "ordered.iv");
  I->addIncoming(B.getInt64(0), P.Pre);
  PHINode *A[4];
  Value *Sum[4];
  for (auto &K : A) {
    K = B.CreatePHI(V, 2, "ordered.acc");
    K->addIncoming(Constant::getNullValue(V), P.Pre);
  }
  for (int K = 0; K < 4; K++) {
    auto *Ptr = B.CreateGEP(T, Base, B.CreateAdd(I, B.getInt64(8 * K)));
    auto *L = B.CreateFreeze(B.CreateAlignedLoad(W, Ptr, Align(1)));
    auto *X = B.CreateFPExt(B.CreateFMul(L, L), V);
    Sum[K] = B.CreateFAdd(A[K], X);
    A[K]->addIncoming(Sum[K], Vec);
  }
  auto *Next = B.CreateAdd(I, B.getInt64(32));
  I->addIncoming(Next, Vec);
  B.CreateCondBr(B.CreateICmpEQ(Next, Limit), Check, Vec);

  B.SetInsertPoint(Check);
  auto *Main = horizontal(B, B.CreateFAdd(B.CreateFAdd(Sum[0], Sum[2]),
                                          B.CreateFAdd(Sum[1], Sum[3])));
  B.CreateCondBr(B.CreateICmpEQ(Limit, N), Guard, Tail);

  // One to 31 final elements. Never read a partial vector.
  B.SetInsertPoint(Tail);
  auto *Index = B.CreatePHI(J, 2);
  auto *Partial = B.CreatePHI(D, 2);
  Index->addIncoming(Limit, Check);
  Partial->addIncoming(Main, Check);
  auto *Addr = B.CreateGEP(T, Base, Index);
  auto *X = B.CreateFreeze(B.CreateAlignedLoad(T, Addr, Align(1)));
  auto *Acc = B.CreateFAdd(Partial, B.CreateFPExt(B.CreateFMul(X, X), D));
  auto *After = B.CreateAdd(Index, B.getInt64(1));
  Partial->addIncoming(Acc, Tail);
  Index->addIncoming(After, Tail);
  B.CreateCondBr(B.CreateICmpEQ(After, N), Guard, Tail);

  B.SetInsertPoint(Guard);
  auto *Tree = B.CreatePHI(D, 2);
  Tree->addIncoming(Main, Check);
  Tree->addIncoming(Acc, Tail);
  auto *U = B.CreateBitCast(Tree, J);
  auto *Radius = B.CreateSub(N, B.getInt64(1));
  auto *High = B.CreateAdd(U, Radius);
  auto *Low = B.CreateSelect(B.CreateICmpULT(U, Radius), B.getInt64(0),
                             B.CreateSub(U, Radius));
  // Reject nonfinite sums and a possible overflow of the upper
  // endpoint. All bit arithmetic is deliberately unsigned and wrapping.
  auto *Finite =
      B.CreateICmpULT(U, B.CreateSub(B.getInt64(0x7ff0000000000000), Radius));
  auto *Pair = B.CreateInsertElement(
      PoisonValue::get(FixedVectorType::get(J, 2)), Low, B.getInt32(0));
  Value *Bounds =
      B.CreateBitCast(B.CreateInsertElement(Pair, High, B.getInt32(1)),
                      FixedVectorType::get(D, 2));
  if (P.Divide)
    Bounds = B.CreateFDiv(Bounds, B.CreateVectorSplat(2, B.CreateUIToFP(N, D)));
  auto *Narrow = B.CreateFPTrunc(Bounds, FixedVectorType::get(T, 2));
  auto *Same = B.CreateFCmpOEQ(B.CreateExtractElement(Narrow, B.getInt32(0)),
                               B.CreateExtractElement(Narrow, B.getInt32(1)));
  B.CreateCondBr(B.CreateAnd(Finite, Same), End, Slow);
  P.Exit->addIncoming(Tree, Guard);
}

struct Ordered : OptionalPassInfoMixin<Ordered> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    auto &DL = F.getDataLayout();
    if (F.hasFnAttribute(Attribute::StrictFP) || F.hasOptSize() ||
        F.hasFnAttribute(Attribute::NoImplicitFloat) ||
        F.hasFnAttribute(Attribute::SanitizeAddress) ||
        F.hasFnAttribute(Attribute::SanitizeMemory) ||
        F.hasFnAttribute(Attribute::SanitizeThread) ||
        !F.getParent()->getTargetTriple().isX86_64() ||
        DL.getIndexSizeInBits(0) != 64 ||
        DL.getTypeAllocSize(Type::getFloatTy(F.getContext())) != 4 ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
        F.getDenormalMode(APFloat::IEEEdouble()) != DenormalMode::getIEEE())
      return PreservedAnalyses::all();
    for (StringRef Attr :
         {"no-nans-fp-math", "no-infs-fp-math", "unsafe-fp-math",
          "no-signed-zeros-fp-math", "use-soft-float"})
      if (F.hasFnAttribute(Attr) &&
          F.getFnAttribute(Attr).getValueAsString() == "true")
        return PreservedAnalyses::all();
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    SmallVector<BasicBlock *> Work;
    for (auto &B : F)
      if (DT.isReachableFromEntry(&B))
        Work.push_back(&B);
    bool Changed = false;
    for (auto *B : Work) {
      Pattern P{};
      if (!find(*B, P))
        continue;
      rewrite(*B, P);
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfOrdered", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &PM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name != "as-if-ordered")
                    return false;
                  PM.addPass(Ordered());
                  return true;
                });
            PB.registerVectorizerStartEPCallback(
                [](FunctionPassManager &PM, OptimizationLevel L) {
                  if (L == OptimizationLevel::O3) {
                    PM.addPass(LoopSimplifyPass());
                    PM.addPass(LCSSAPass());
                    PM.addPass(Ordered());
                  }
                });
          }};
}
