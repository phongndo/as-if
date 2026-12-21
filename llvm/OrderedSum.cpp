// Optional LLVM 23 plugin for ordered sums observed through a narrowing.
// It has no runtime dependency. Numerical contract in docs/ordered-sums.md.
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/LCSSA.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/LoopUtils.h"

using namespace llvm;
using namespace llvm::PatternMatch;
namespace {
constexpr StringLiteral Visited("asif.sum.versioned");

struct Reduction {
  BasicBlock *Pre;
  PHINode *Live;
  Value *N, *X, *Y;
  bool Wide;
};

static bool plain(Instruction *I) {
  return !I->getFastMathFlags().any() &&
         !I->getMetadata(LLVMContext::MD_fpmath);
}

// Match the whole loop, including control flow. Consume each instruction
// exactly once, then check all outgoing uses. In particular, a duplicate
// input cannot substitute for a second load and hide a side effect.
class Matcher {
  Loop &L;
  BasicBlock *Body;
  PHINode *Index;
  SmallPtrSet<Instruction *, 16> Seen;

  bool take(Instruction *I) {
    return I && I->getParent() == Body && Seen.insert(I).second &&
           (!isa<FPMathOperator>(I) || plain(I));
  }

  Value *input(Value *V, bool Widen) {
    if (Widen) {
      auto *Ext = dyn_cast<FPExtInst>(V);
      if (!take(Ext))
        return nullptr;
      V = Ext->getOperand(0);
    }
    auto *Read = dyn_cast<LoadInst>(V);
    if (!take(Read) || !Read->isSimple() || !Read->getType()->isFloatTy() ||
        Read->getPointerAddressSpace() != 0)
      return nullptr;
    auto *Addr = dyn_cast<GetElementPtrInst>(Read->getPointerOperand());
    if (!take(Addr) || !Addr->isInBounds() || Addr->getNumIndices() != 1 ||
        Addr->getOperand(1) != Index ||
        !L.isLoopInvariant(Addr->getPointerOperand()))
      return nullptr;
    auto *Ty = Addr->getSourceElementType();
    if (!Ty->isSized() ||
        Body->getDataLayout().getTypeAllocSize(Ty) != TypeSize::getFixed(4))
      return nullptr;
    return Addr->getPointerOperand();
  }

  bool recurrence(Reduction &R, PHINode *S, Instruction *Step) {
    Value *Term;
    if (match(Step, m_c_FAdd(m_Specific(S), m_Value(Term)))) {
      R.Wide = !isa<FPExtInst>(Term);
      if (!R.Wide) {
        auto *Ext = cast<FPExtInst>(Term);
        if (!take(Ext) || !Ext->getSrcTy()->isFloatTy())
          return false;
        Term = Ext->getOperand(0);
        if (isa<LoadInst>(Term)) {
          R.X = input(Term, false);
          return R.X;
        }
      }
      auto *Mul = dyn_cast<BinaryOperator>(Term);
      if (!take(Mul) || Mul->getOpcode() != Instruction::FMul)
        return false;
      R.X = input(Mul->getOperand(0), R.Wide);
      R.Y = input(Mul->getOperand(1), R.Wide);
    } else {
      // llvm.fmuladd permits a separate multiply and add. For two
      // finite widened floats the double product is exact anyway.
      auto *Call = dyn_cast<IntrinsicInst>(Step);
      if (!Call || Call->getIntrinsicID() != Intrinsic::fmuladd ||
          Call->hasOperandBundles() || Call->isConvergent() ||
          Call->getArgOperand(2) != S)
        return false;
      R.Wide = true;
      R.X = input(Call->getArgOperand(0), true);
      R.Y = input(Call->getArgOperand(1), true);
    }
    return R.X && R.Y;
  }

public:
  explicit Matcher(Loop &L) : L(L), Body(L.getHeader()) {}

  bool find(Reduction &R) {
    R.Pre = L.getLoopPreheader();
    auto *End = L.getUniqueExitBlock();
    if (Body->hasAddressTaken() || !R.Pre ||
        !isa<UncondBrInst>(R.Pre->getTerminator()) || !End ||
        End->getSinglePredecessor() != Body || End->phis().empty() ||
        std::next(End->phis().begin()) != End->phis().end() ||
        hasDisableAllTransformsHint(&L) ||
        getOptionalBoolLoopAttribute(&L, "llvm.loop.vectorize.enable") == false)
      return false;
    R.Live = &*End->phis().begin();
    if (!R.Live->getType()->isDoubleTy() || !plain(R.Live) ||
        !R.Live->hasOneUse())
      return false;
    auto *Cast = dyn_cast<FPTruncInst>(*R.Live->user_begin());
    if (!Cast || !Cast->getType()->isFloatTy() || !plain(Cast))
      return false;
    auto *Br = dyn_cast<CondBrInst>(Body->getTerminator());
    if (!take(Br) || Br->getMetadata(Visited))
      return false;
    auto *Cmp = dyn_cast<ICmpInst>(Br->getCondition());
    if (!take(Cmp) || !Cmp->isEquality() ||
        Br->getSuccessor(Cmp->getPredicate() == ICmpInst::ICMP_EQ) != Body)
      return false;
    Index = L.getCanonicalInductionVariable();
    if (!take(Index) || !Index->getType()->isIntegerTy(64))
      return false;
    auto *Inc = dyn_cast<BinaryOperator>(Index->getIncomingValueForBlock(Body));
    if (!take(Inc) || Cmp->getOperand(0) != Inc ||
        !match(Inc, m_Add(m_Specific(Index), m_One())) ||
        !match(Index->getIncomingValueForBlock(R.Pre), m_ZeroInt()))
      return false;
    R.N = Cmp->getOperand(1);
    Value *Source = R.N;
    if (auto *Z = dyn_cast<ZExtInst>(Source))
      Source = Z->getOperand(0);
    auto *Arg = dyn_cast<Argument>(Source);
    if (!L.isLoopInvariant(R.N))
      return false;
    if (!isa<ConstantInt>(Source) &&
        !(Arg && Arg->hasAttribute(Attribute::NoUndef)))
      return false;
    auto *Step = dyn_cast<Instruction>(R.Live->getIncomingValue(0));
    if (!take(Step))
      return false;
    auto *S = &*Body->phis().begin();
    if (S == Index) {
      auto Next = std::next(Body->phis().begin());
      if (Next == Body->phis().end())
        return false;
      S = &*Next;
    }
    if (!take(S) || !S->getType()->isDoubleTy() ||
        !match(S->getIncomingValueForBlock(R.Pre), m_PosZeroFP()) ||
        S->getIncomingValueForBlock(Body) != Step || !recurrence(R, S, Step) ||
        Seen.size() != Body->size())
      return false;
    for (Instruction *I : Seen)
      for (User *U : I->users())
        if (U != R.Live && !Seen.contains(dyn_cast<Instruction>(U)))
          return false;
    return true;
  }
};

constexpr int Width = 32;

struct Pair {
  Value *Sum;
  Value *Norm;
};

static Pair update(IRBuilder<> &B, const Reduction &R, Pair Prev, Value *I,
                   bool Vector) {
  auto *T = B.getFloatTy();
  Type *D = B.getDoubleTy(), *W = T;
  if (Vector) {
    W = FixedVectorType::get(T, Width);
    D = FixedVectorType::get(D, Width);
  }
  auto load = [&](Value *Ptr) -> Value * {
    auto *Addr = B.CreateGEP(T, Ptr, I);
    // One choice per input lane for both reductions. No branch on
    // a possibly poisonous load. No additional alignment assumption.
    auto *X = B.CreateFreeze(B.CreateAlignedLoad(W, Addr, Align(1)));
    return R.Wide ? B.CreateFPExt(X, D) : X;
  };
  auto *X = load(R.X);
  if (R.Y)
    X = B.CreateFMul(X, load(R.Y));
  auto *Absolute = B.CreateUnaryIntrinsic(Intrinsic::fabs, X);
  auto *Term = R.Wide ? X : B.CreateFPExt(X, D);
  return {B.CreateFAdd(Prev.Sum, Term), B.CreateFAdd(Prev.Norm, Absolute)};
}

static Value *fold(IRBuilder<> &B, Value *V) {
  for (int N = Width / 2; N; N /= 2) {
    SmallVector<int, Width / 2> Low, High;
    for (int I = 0; I < N; ++I) {
      Low.push_back(I);
      High.push_back(I + N);
    }
    auto *L = B.CreateShuffleVector(V, Low);
    auto *H = B.CreateShuffleVector(V, High);
    V = B.CreateFAdd(L, H);
  }
  return B.CreateExtractElement(V, B.getInt32(0));
}

// SignedFinite.mixed_correct / wide_correct with 32 stripes, both
// endpoints split, and the original narrowing retained after the join.
static Value *accept(IRBuilder<> &B, const Reduction &R, Value *A, Value *U) {
  auto *D = B.CreateSub(R.N, B.getInt64(1));
  auto *F64 = B.getDoubleTy();
  auto *F32 = B.getFloatTy();
  Value *Qualifies, *Scale;
  if (R.Wide) {
    auto *Bits = B.CreateBitCast(U, B.getInt64Ty());
    auto *Limit = B.CreateSub(B.getInt64(0x7ff0000000000000), D);
    Qualifies = B.CreateAnd(B.CreateICmpUGE(Bits, B.getInt64(1ull << 52)),
                            B.CreateICmpULT(Bits, Limit));
    Scale = B.CreateFMul(B.CreateSIToFP(D, F64), ConstantFP::get(F64, 0x1p-52));
  } else {
    auto *Bits = B.CreateBitCast(U, B.getInt32Ty());
    Qualifies = B.CreateAnd(B.CreateICmpUGE(Bits, B.getInt32(1u << 23)),
                            B.CreateICmpULT(Bits, B.getInt32(0x7f800000)));
    U = B.CreateFPExt(U, F64);
    auto *M = B.CreateMul(D, B.CreateAdd(B.getInt64(1 << 24), D));
    Scale = B.CreateFMul(B.CreateSIToFP(M, F64), ConstantFP::get(F64, 0x1p-76));
  }
  auto *Radius = B.CreateFMul(Scale, U);
  auto *L = B.CreateFPTrunc(B.CreateFSub(A, Radius), F32);
  auto *H = B.CreateFPTrunc(B.CreateFAdd(A, Radius), F32);
  auto *NonZero = B.CreateFCmpONE(L, Constant::getNullValue(F32));
  return B.CreateAnd(Qualifies, B.CreateAnd(NonZero, B.CreateFCmpOEQ(L, H)));
}

static void version(Reduction R) {
  auto *F = R.Pre->getParent();
  auto &C = F->getContext();
  auto *Body = R.Live->getIncomingBlock(0);
  Body->getTerminator()->setMetadata(Visited, MDNode::get(C, {}));
  auto *Slow = R.Pre->splitBasicBlock(R.Pre->getTerminator(), "signed.slow");
  auto block = [&](StringRef Name) {
    return BasicBlock::Create(C, Name, F, Slow);
  };
  auto *Vec = block("signed.stripes");
  auto *Merge = block("signed.merge");
  auto *Tail = block("signed.tail");
  auto *Guard = block("signed.guard");
  R.Pre->getTerminator()->eraseFromParent();
  IRBuilder<> B(R.Pre);
  R.X = B.CreateFreeze(R.X);
  if (R.Y)
    R.Y = B.CreateFreeze(R.Y);
  uint64_t Max = R.Wide ? 0xffffffff : 1ull << 26;
  auto *Limit = B.CreateAnd(R.N, B.getInt64(~uint64_t(Width - 1)));
  auto *Ok = B.CreateICmpULE(B.CreateSub(R.N, B.getInt64(Width)),
                             B.getInt64(Max - Width));
  B.CreateCondBr(Ok, Vec, Slow);

  auto start = [&](Value *V, BasicBlock *From) {
    auto *Phi = B.CreatePHI(V->getType(), 2);
    Phi->addIncoming(V, From);
    return Phi;
  };
  auto *D = B.getDoubleTy();
  auto *NormType = R.Wide ? D : B.getFloatTy();
  B.SetInsertPoint(Vec);
  auto *I = start(B.getInt64(0), R.Pre);
  auto *A =
      start(Constant::getNullValue(FixedVectorType::get(D, Width)), R.Pre);
  auto *U = start(Constant::getNullValue(FixedVectorType::get(NormType, Width)),
                  R.Pre);
  auto Packed = update(B, R, {A, U}, I, true);
  auto *Next = B.CreateAdd(I, B.getInt64(Width));
  I->addIncoming(Next, Vec);
  A->addIncoming(Packed.Sum, Vec);
  U->addIncoming(Packed.Norm, Vec);
  B.CreateCondBr(B.CreateICmpEQ(Next, Limit), Merge, Vec);

  B.SetInsertPoint(Merge);
  Pair Main{fold(B, Packed.Sum), fold(B, Packed.Norm)};
  B.CreateCondBr(B.CreateICmpEQ(Limit, R.N), Guard, Tail);

  B.SetInsertPoint(Tail);
  auto *J = start(Limit, Merge);
  auto *S = start(Main.Sum, Merge);
  auto *M = start(Main.Norm, Merge);
  auto Scalar = update(B, R, {S, M}, J, false);
  auto *Then = B.CreateAdd(J, B.getInt64(1));
  J->addIncoming(Then, Tail);
  S->addIncoming(Scalar.Sum, Tail);
  M->addIncoming(Scalar.Norm, Tail);
  B.CreateCondBr(B.CreateICmpEQ(Then, R.N), Guard, Tail);

  B.SetInsertPoint(Guard);
  auto *Sum = start(Main.Sum, Merge);
  auto *Norm = start(Main.Norm, Merge);
  Sum->addIncoming(Scalar.Sum, Tail);
  Norm->addIncoming(Scalar.Norm, Tail);
  B.CreateCondBr(accept(B, R, Sum, Norm), R.Live->getParent(), Slow);
  R.Live->addIncoming(Sum, Guard);
}

struct OrderedSum : OptionalPassInfoMixin<OrderedSum> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    auto &DL = F.getDataLayout();
    if (!F.getParent()->getTargetTriple().isX86_64() || F.hasOptSize() ||
        DL.getIndexSizeInBits(0) != 64 ||
        DL.getTypeAllocSize(Type::getFloatTy(F.getContext())) != 4 ||
        F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
        F.getDenormalMode(APFloat::IEEEdouble()) != DenormalMode::getIEEE())
      return PreservedAnalyses::all();
    for (auto Attr : {Attribute::StrictFP, Attribute::NoImplicitFloat,
                      Attribute::SanitizeAddress, Attribute::SanitizeMemory,
                      Attribute::SanitizeThread, Attribute::SanitizeHWAddress})
      if (F.hasFnAttribute(Attr))
        return PreservedAnalyses::all();
    for (StringRef Attr :
         {"no-nans-fp-math", "no-infs-fp-math", "unsafe-fp-math",
          "no-signed-zeros-fp-math", "use-soft-float"})
      if (F.hasFnAttribute(Attr) &&
          F.getFnAttribute(Attr).getValueAsString() == "true")
        return PreservedAnalyses::all();

    SmallVector<Reduction, 2> Work;
    for (Loop *L : AM.getResult<LoopAnalysis>(F).getLoopsInPreorder()) {
      Reduction R{};
      if (L->getNumBlocks() == 1 && Matcher(*L).find(R))
        Work.push_back(R);
    }
    for (auto R : Work)
      version(R);
    return Work.empty() ? PreservedAnalyses::all() : PreservedAnalyses::none();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfOrderedSum", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &PM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name != "as-if-ordered-sum")
                    return false;
                  PM.addPass(OrderedSum());
                  return true;
                });
            PB.registerVectorizerStartEPCallback(
                [](FunctionPassManager &PM, OptimizationLevel L) {
                  if (L == OptimizationLevel::O3) {
                    PM.addPass(LoopSimplifyPass());
                    PM.addPass(LCSSAPass());
                    PM.addPass(OrderedSum());
                  }
                });
          }};
}
