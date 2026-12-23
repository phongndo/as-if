// Optional LLVM 23 plugin that runs several rows of a loop nest side by side.
// It has no runtime dependency.
//
//   for (i = 0; i < m; i++) {
//     s = 0;
//     for (j = 0; j < n; j++) s += a[i * n + j] * x[j];
//     y[i] = s;
//   }
//
// Strict floating point forbids another order for the additions of one row, so
// the inner loop waits for each of them. The rows are independent. This pass
// gives each lane of a vector the state s of its own row:
//
//   - it runs the inner loop once for R rows, column by column, in source order;
//   - it then runs the rest of the outer body row by row, as written, with the
//     final states taken from their lanes.
//
// Contract. Every lane performs the operations of the scalar loop on the values
// of its row, in the same order (AsIf.Optimizations.RowTile.fold_eq, for any step
// function). Results are equal bit for bit in every rounding mode, except that
// IR leaves the sign and payload of a NaN open. The loads of R rows move above
// the outer bodies of those rows. That is allowed because
//   - both trip counts are known on entry and nothing in the nest can leave it,
//     so the source also reads every element, and
//   - no write of an outer body touches them. Alias analysis shows that, or a
//     test of the whole address ranges on entry.
// If a test fails, or there are fewer than R rows or too few columns, the
// original nest runs. The last tile ends at the last row. It sums some rows a
// second time and does not use those sums.
#include "HardwareFP.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/IVDescriptors.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/OptimizationRemarkEmitter.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/Analysis/VectorUtils.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
#include "llvm/Transforms/Utils/ScalarEvolutionExpander.h"
#include <numeric>
#include <optional>

using namespace llvm;
namespace {
cl::opt<unsigned> MinWork("row-nest-min-work", cl::init(64), cl::Hidden,
                          cl::desc("Smallest number of rows times columns"));
cl::opt<bool> Fetch("row-nest-fetch", cl::init(true), cl::Hidden, cl::desc("Fetch the next tile"));

// Set on the nest that remains behind a tile.
constexpr StringLiteral Done("asif.rownest.done");
constexpr unsigned MaxStates = 8, MaxTests = 16, MaxOuter = 200, MaxRows = 16;

bool target(const Function &F) {
  // Addresses are computed in 64 bits. Pointers of the x32 ABI have 32.
  const DataLayout &DL = F.getDataLayout();
  if (!F.getParent()->getTargetTriple().isX86_64() || DL.getPointerSizeInBits(0) != 64 ||
      DL.getIndexSizeInBits(0) != 64 || F.hasOptSize() ||
      F.hasFnAttribute(Attribute::StrictFP) ||
      F.hasFnAttribute(Attribute::OptimizeNone) || !asif::hardwareFP(F, {}))
    return false;
  for (auto Attr : {Attribute::SanitizeAddress, Attribute::SanitizeMemory,
                    Attribute::SanitizeThread, Attribute::SanitizeHWAddress,
                    Attribute::SanitizeMemTag})
    if (F.hasFnAttribute(Attr))
      return false;
  return true;
}

// Any request about vectors is one to LoopVectorize. With `vectorize(enable)`, a width or
// `omp simd` it may also reorder a strict sum, so other words would be right there.
bool taken(const Loop &L) {
  return hasVectorizeTransformation(&L) != TM_Unspecified ||
         getOptionalElementCountLoopAttribute(&L) || getBooleanLoopAttribute(&L, Done) ||
         getBooleanLoopAttribute(&L, "llvm.loop.isvectorized");
}

// Start + i * Outer + j * Inner in iteration (i, j). All three are invariant.
struct Affine {
  const SCEV *Start, *Outer, *Inner;
};
// An index that the source computes in a narrow type and then extends. The
// affine form in 64 bits is right only if no value leaves the narrow type.
struct Narrow {
  Affine At;
  unsigned Bits;
  bool Signed;
};

// Reads addresses as affine functions of both loop counters.
class Reader {
  ScalarEvolution &SE;
  const Loop &O, &I;

  Affine map(const Affine &X, function_ref<const SCEV *(const SCEV *)> F) {
    return {F(X.Start), F(X.Outer), F(X.Inner)};
  }

public:
  SmallVector<Narrow, 4> Tests;
  Reader(ScalarEvolution &SE, const Loop &O, const Loop &I) : SE(SE), O(O), I(I) {}

  std::optional<Affine> read(const SCEV *S) {
    Type *T = SE.getEffectiveSCEVType(S->getType());
    const SCEV *Zero = SE.getZero(T);
    if (SE.isLoopInvariant(S, &O))
      return Affine{S, Zero, Zero};
    if (auto *AR = dyn_cast<SCEVAddRecExpr>(S)) {
      const SCEV *Step = AR->isAffine() ? AR->getStepRecurrence(SE) : nullptr;
      if (!Step || !SE.isLoopInvariant(Step, &O))
        return std::nullopt;
      auto X = read(AR->getStart());
      if (!X || (AR->getLoop() != &O && AR->getLoop() != &I))
        return std::nullopt;
      const SCEV *&To = AR->getLoop() == &O ? X->Outer : X->Inner;
      To = SE.getAddExpr(To, Step);
      return X;
    }
    if (auto *Add = dyn_cast<SCEVAddExpr>(S)) {
      Affine Sum{Zero, Zero, Zero};
      for (const SCEV *Op : Add->operands()) {
        auto X = read(Op);
        if (!X)
          return std::nullopt;
        Sum = {SE.getAddExpr(Sum.Start, X->Start), SE.getAddExpr(Sum.Outer, X->Outer),
               SE.getAddExpr(Sum.Inner, X->Inner)};
      }
      return Sum;
    }
    if (auto *Mul = dyn_cast<SCEVMulExpr>(S)) {
      const SCEV *Factor = SE.getOne(T), *Rest = nullptr;
      for (const SCEV *Op : Mul->operands())
        if (SE.isLoopInvariant(Op, &O))
          Factor = SE.getMulExpr(Factor, Op);
        else if (std::exchange(Rest, Op))
          return std::nullopt;
      auto X = read(Rest);
      if (!X)
        return std::nullopt;
      return map(*X, [&](const SCEV *Y) { return SE.getMulExpr(Y, Factor); });
    }
    if (isa<SCEVTruncateExpr>(S)) {
      auto X = read(cast<SCEVCastExpr>(S)->getOperand());
      if (!X)
        return std::nullopt;
      return map(*X, [&](const SCEV *Y) { return SE.getTruncateExpr(Y, T); });
    }
    if (isa<SCEVSignExtendExpr, SCEVZeroExtendExpr>(S)) {
      auto X = read(cast<SCEVCastExpr>(S)->getOperand());
      unsigned Bits = SE.getTypeSizeInBits(cast<SCEVCastExpr>(S)->getOperand()->getType());
      if (!X || Bits > 40 || SE.getTypeSizeInBits(T) != 64)
        return std::nullopt;
      bool Signed = isa<SCEVSignExtendExpr>(S);
      // Steps are read as signed. The test makes any reading right.
      Affine Wide{Signed ? SE.getSignExtendExpr(X->Start, T) : SE.getZeroExtendExpr(X->Start, T),
                  SE.getSignExtendExpr(X->Outer, T), SE.getSignExtendExpr(X->Inner, T)};
      Tests.push_back({Wide, Bits, Signed});
      return Wide;
    }
    return std::nullopt;
  }
};

// How R rows load one element each
enum class Kind {
  Same,   // one element for all rows
  Side,   // neighbours in memory
  Row,    // each row reads consecutive elements, up or down: transpose
  Apart,  // no pattern: one by one
};
struct Access {
  LoadInst *Load;
  Affine At;
  Kind How;
  bool Down;
};
// Addresses that one instruction uses in the nest
struct Range {
  const Instruction *Of;
  Affine At;
  uint64_t Size;
};
struct State {
  PHINode *Phi;
  Value *Start, *Next;
};

struct Nest {
  Loop *O, *I;
  const SCEV *Rows, *Columns; // both minus one
  SmallVector<State, 4> States;
  MapVector<const Instruction *, Access> Loads;
  SmallVector<Instruction *, 16> Body; // what the states need, in order
  SmallVector<Narrow, 4> Tests;
  SmallVector<std::pair<Value *, bool>, 2> Guards; // the inner loop runs if they hold
  SmallVector<std::pair<Range, Range>, 8> Pairs;   // written, read: must not overlap
  unsigned Widest = 0; // bits
};

class Inspector {
  Loop &O, &I;
  ScalarEvolution &SE;
  DominatorTree &DT;
  BatchAAResults BAA;
  const DataLayout &DL;
  Reader R;
  Nest N;
  BasicBlock *Body;
  bool Scopes = false; // an inlined restrict that holds for one row only
  bool no(StringRef Reason, const SCEV *S = nullptr) {
    raw_string_ostream Out(Why);
    Out << Reason;
    if (S)
      Out << ' ' << *S;
    return false;
  }

public:
  std::string Why; // the nest was declined
  Inspector(Loop &O, Loop &I, ScalarEvolution &SE, DominatorTree &DT, AAResults &AA)
      : O(O), I(I), SE(SE), DT(DT), BAA(AA), DL(O.getHeader()->getModule()->getDataLayout()),
        R(SE, O, I), Body(I.getHeader()) {
    BAA.enableCrossIterationMode();
  }

  std::optional<Nest> run() {
    N.O = &O;
    N.I = &I;
    if (taken(O) || taken(I) || !shape() || !states() || !loads() || !outer())
      return std::nullopt;
    N.Tests = std::move(R.Tests);
    return std::move(N);
  }

private:
  bool shape() {
    BasicBlock *Latch = O.getLoopLatch();
    if (O.getSubLoops().size() != 1 || I.getNumBlocks() != 1 || !Latch ||
        O.getExitingBlock() != Latch || !O.getUniqueExitBlock() || !O.getLoopPredecessor() ||
        !I.getUniqueExitBlock() || !I.getLoopPreheader())
      return no("the shape of the nest");
    if (!DT.dominates(Body, Latch) && !guards())
      return no("rows without an inner loop");
    N.Rows = SE.getBackedgeTakenCount(&O);
    N.Columns = SE.getBackedgeTakenCount(&I);
    for (const SCEV *S : {N.Rows, N.Columns})
      if (isa<SCEVCouldNotCompute>(S) || !S->getType()->isIntegerTy() ||
          SE.getTypeSizeInBits(S->getType()) > 64 || !SE.isLoopInvariant(S, &O))
        return no("a trip count");
    return true;
  }

  // An inner loop behind conditions that are the same for all rows, such as n > 0
  bool guards() {
    for (BasicBlock *BB = O.getHeader(); BB != I.getLoopPreheader();) {
      if (BasicBlock *Only = BB->getSingleSuccessor()) {
        BB = Only;
        continue;
      }
      auto *Br = dyn_cast<CondBrInst>(BB->getTerminator());
      if (!Br || !O.isLoopInvariant(Br->getCondition()))
        return false;
      bool Side = DT.dominates(BasicBlockEdge(BB, Br->getSuccessor(0)), Body);
      if (!Side && !DT.dominates(BasicBlockEdge(BB, Br->getSuccessor(1)), Body))
        return false;
      N.Guards.push_back({Br->getCondition(), Side});
      BB = Br->getSuccessor(Side ? 0 : 1);
    }
    return true;
  }

  static bool simple(const LoadInst *L) { return L->isSimple() && !L->getPointerAddressSpace(); }

  bool element(Type *T) {
    if (!T->isFloatTy() && !T->isDoubleTy() && !T->isIntegerTy(32) && !T->isIntegerTy(64) &&
        !T->isIntegerTy(16) && !T->isIntegerTy(8))
      return false;
    N.Widest = std::max<unsigned>(N.Widest, T->getScalarSizeInBits());
    return true;
  }

  bool access(LoadInst *L) {
    if (N.Loads.count(L))
      return true;
    if (!simple(L) || !element(L->getType()))
      return no("the type of a load");
    const SCEV *Pointer = SE.getSCEV(L->getPointerOperand());
    auto At = R.read(Pointer);
    if (!At)
      return no("the address of a load:", Pointer);
    auto Is = [&](const SCEV *S, uint64_t V) {
      auto *C = dyn_cast<SCEVConstant>(S);
      return C && C->getAPInt() == V;
    };
    if (!I.contains(L) && !At->Inner->isZero())
      return no("the address of a load:", Pointer);
    uint64_t Size = DL.getTypeStoreSize(L->getType());
    bool Up = Is(At->Inner, Size), Down = Is(At->Inner, -Size);
    Kind How = Is(At->Outer, 0)                ? Kind::Same
               : Is(At->Outer, Size)           ? Kind::Side
               : I.contains(L) && (Up || Down) ? Kind::Row
                                               : Kind::Apart;
    N.Loads.insert({L, {L, *At, How, Down}});
    return true;
  }

  // A value from outside the inner loop. Each row needs its own.
  bool outside(Value *V) {
    if (O.isLoopInvariant(V))
      return VectorType::isValidElementType(V->getType()) || no("the type of an operand");
    auto *L = dyn_cast<LoadInst>(V);
    return L && O.contains(L) ? access(L) : no("a value of the outer body");
  }

  static bool widens(const Instruction *X) {
    if (isa<BinaryOperator, UnaryOperator, CmpInst, SelectInst>(X))
      return !X->isIntDivRem();
    if (isa<CastInst>(X))
      return !X->getType()->isPtrOrPtrVectorTy() &&
             !X->getOperand(0)->getType()->isPtrOrPtrVectorTy();
    auto *Call = dyn_cast<IntrinsicInst>(X);
    if (!Call || Call->isStrictFP() || Call->hasOperandBundles())
      return false;
    switch (Call->getIntrinsicID()) {
    case Intrinsic::fma:
    case Intrinsic::fmuladd:
    case Intrinsic::fabs:
    case Intrinsic::copysign:
    case Intrinsic::sqrt:
    case Intrinsic::minimum: // not minnum: it may return either zero
    case Intrinsic::maximum:
    case Intrinsic::smin:
    case Intrinsic::smax:
    case Intrinsic::umin:
    case Intrinsic::umax:
    case Intrinsic::fshl:
    case Intrinsic::fshr:
      return true;
    default:
      return false;
    }
  }

  // Everything that V needs inside the inner loop
  bool need(Value *V, SmallPtrSetImpl<Instruction *> &Seen) {
    auto *X = dyn_cast<Instruction>(V);
    if (!X || !I.contains(X))
      return outside(V);
    if (isa<PHINode>(X))
      return any_of(N.States, [&](State &S) { return S.Phi == X; }) || no("a counter as a value");
    if (!Seen.insert(X).second)
      return true;
    if (auto *L = dyn_cast<LoadInst>(X))
      return access(L);
    if (!widens(X) || (!X->getType()->isIntegerTy(1) && !element(X->getType())))
      return no("an operation of the inner loop");
    return all_of(X->operands(), [&](Use &U) {
      return (isa<CallInst>(X) && isa<Function>(U)) || need(U, Seen);
    });
  }

  bool states() {
    bool Strict = false;
    for (PHINode &Phi : Body->phis()) {
      if (SE.isSCEVable(Phi.getType()))
        if (auto *AR = dyn_cast<SCEVAddRecExpr>(SE.getSCEV(&Phi));
            AR && AR->getLoop() == &I && AR->isAffine())
          continue;
      if (!element(Phi.getType()))
        return no("the type of a state");
      // LoopVectorize takes a loop whose sums may be reordered.
      RecurrenceDescriptor D;
      Strict |= !RecurrenceDescriptor::isReductionPHI(&Phi, &I, D) || D.hasExactFPMath();
      N.States.push_back({&Phi, Phi.getIncomingValueForBlock(I.getLoopPreheader()),
                          Phi.getIncomingValueForBlock(Body)});
    }
    return (Strict && N.States.size() <= MaxStates) || no("no strict recurrence");
  }

  bool loads() {
    SmallPtrSet<Instruction *, 32> Seen;
    for (State &S : N.States)
      if (!outside(S.Start) || !need(S.Next, Seen))
        return false;
    for (Instruction &X : *Body) {
      if (Seen.count(&X) && !isa<LoadInst>(X))
        N.Body.push_back(&X);
      if (X.mayHaveSideEffects() || (isa<LoadInst>(X) && !simple(cast<LoadInst>(&X))))
        return no("an effect of the inner loop");
      // Only final states may leave the inner loop.
      for (User *U : X.users())
        if (!I.contains(cast<Instruction>(U)) &&
            none_of(N.States, [&](State &S) { return S.Next == &X; }))
          return no("a use of an inner value");
    }
    return any_of(N.Loads, [](auto &A) { return A.second.How != Kind::Same; }) ||
           no("no load that moves with the rows");
  }

  MemoryLocation anywhere(const Instruction *X, const Value *P) {
    AAMDNodes Tags = X->getAAMetadata();
    if (Scopes)
      Tags.Scope = Tags.NoAlias = nullptr;
    return MemoryLocation::getBeforeOrAfter(P, Tags);
  }

  bool writes(StoreInst *S) {
    if (!S->isSimple() || S->getPointerAddressSpace())
      return no("the kind of a store");
    uint64_t Size = DL.getTypeStoreSize(S->getValueOperand()->getType());
    std::optional<Affine> To;
    for (auto &[X, A] : N.Loads) {
      if (BAA.isNoAlias(anywhere(S, S->getPointerOperand()),
                        anywhere(A.Load, A.Load->getPointerOperand())))
        continue;
      if (!To)
        To = R.read(SE.getSCEV(S->getPointerOperand()));
      if (!To || !To->Inner->isZero() || N.Pairs.size() == MaxTests)
        return no("the address of a store");
      uint64_t Read = DL.getTypeStoreSize(A.Load->getType());
      // y[i] = y[i] + ... : each row has its own place, read before it is written. The upper
      // limit keeps the rows of one tile from meeting again modulo 2^64.
      auto *Step = dyn_cast<SCEVConstant>(To->Outer);
      if (!I.contains(A.Load) && To->Start == A.At.Start && To->Outer == A.At.Outer && Step &&
          Step->getAPInt().abs().uge(std::max(Size, Read)) &&
          Step->getAPInt().abs().ult(1ull << 48) && DT.dominates(A.Load, S))
        continue;
      N.Pairs.push_back({{S, *To, Size}, {A.Load, A.At, Read}});
    }
    return true;
  }

  // The rest of the outer body stays in order, behind the loads of its tile.
  bool outer() {
    unsigned Size = 0;
    for (BasicBlock *BB : O.blocks())
      for (Instruction &X : *BB)
        if (auto *Call = dyn_cast<IntrinsicInst>(&X);
            Call && Call->getIntrinsicID() == Intrinsic::experimental_noalias_scope_decl)
          Scopes = true;
    for (BasicBlock *BB : O.blocks()) {
      if (BB == Body)
        continue;
      if (!isa<UncondBrInst, CondBrInst, SwitchInst>(BB->getTerminator()))
        return no("a terminator");
      for (Instruction &X : *BB) {
        if (++Size > MaxOuter || isa<AllocaInst>(X) || X.getType()->isTokenTy() ||
            !isGuaranteedToTransferExecutionToSuccessor(&X))
          return no("the outer body");
        if (auto *L = dyn_cast<LoadInst>(&X); L && !L->isUnordered())
          return no("an ordered load");
        if (auto *S = dyn_cast<StoreInst>(&X)) {
          if (!writes(S))
            return false;
        } else if (auto *Call = dyn_cast<CallBase>(&X)) {
          if (Call->isConvergent() || Call->cannotDuplicate() || Call->isStrictFP() ||
              Call->hasFnAttr(Attribute::ReturnsTwice))
            return no("a call");
          if (Call->mayWriteToMemory() && !isa<AssumeInst, NoAliasScopeDeclInst>(Call))
            for (auto &[Y, A] : N.Loads)
              if (isModSet(BAA.getModRefInfo(Call, anywhere(A.Load, A.Load->getPointerOperand()))))
                return no("a call that may write an input");
        } else if (X.mayWriteToMemory()) {
          return no("a write of the outer body");
        }
      }
    }
    return true;
  }
};

InstructionCost cost(const BasicBlock &BB, const TargetTransformInfo &TTI) {
  InstructionCost C = 0;
  // Addresses are left out: they fold into the loads or move out of the loop.
  for (const Instruction &X : BB)
    if (!isa<GetElementPtrInst>(X) && !(X.getType()->isIntegerTy(64) && isa<BinaryOperator>(X)))
      C += TTI.getInstructionCost(&X, TargetTransformInfo::TCK_RecipThroughput);
  return C;
}

// The longest chain of latencies from a state to its next value: the least time
// of one scalar iteration, however wide the processor is.
InstructionCost chain(const Nest &N, const TargetTransformInfo &TTI) {
  InstructionCost Longest = 0;
  for (const State &From : N.States) {
    DenseMap<const Value *, InstructionCost> At{{From.Phi, 0}};
    for (Instruction *X : N.Body) {
      std::optional<InstructionCost> Ready;
      for (Value *V : X->operands())
        if (auto It = At.find(V); It != At.end())
          Ready = Ready ? std::max(*Ready, It->second) : It->second;
      if (Ready)
        At[X] = *Ready + TTI.getInstructionCost(X, TargetTransformInfo::TCK_Latency);
    }
    if (auto It = At.find(From.Next); It != At.end())
      Longest = std::max(Longest, It->second);
  }
  return Longest;
}

void markDone(Instruction *Branch) {
  LLVMContext &X = Branch->getContext();
  Metadata *One = ConstantAsMetadata::get(ConstantInt::get(Type::getInt32Ty(X), 1));
  auto *ID = MDNode::getDistinct(
      X, {nullptr, MDNode::get(X, {MDString::get(X, "llvm.loop.isvectorized"), One}),
          MDNode::get(X, MDString::get(X, "llvm.loop.unroll.disable"))});
  ID->replaceOperandWith(0, ID);
  Branch->setMetadata(LLVMContext::MD_loop, ID);
}

struct Address {
  Value *Start, *Outer, *Inner;
};
using Addresses = MapVector<const Instruction *, Address>;

// The inner loop for R = Q * VF rows. Blocks: Head computes the addresses, Main does
// C columns at a time, Tail one, and Close joins the states of all rows.
class Kernel {
  const Nest &N;
  const Addresses &At;
  const unsigned VF, Q;  // lanes, vectors
  unsigned C;            // columns of one step: a square of 128 bits if a load is transposed
  Value *J = nullptr;    // the first of them
  DenseMap<std::pair<const Value *, unsigned>, Value *> First;  // element 0 of a row
  DenseMap<std::pair<const Value *, unsigned>, Value *> PerRow; // values of the outer body

public:
  const unsigned R;
  BasicBlock *Head, *Main, *Left, *Tail, *Close;
  Value *Base; // number of the first row

  Kernel(const Nest &N, const Addresses &At, unsigned VF, unsigned Q, BasicBlock *Where)
      : N(N), At(At), VF(VF), Q(Q), C(0), R(Q * VF) {
    for (auto &[L, A] : N.Loads)
      if (A.How == Kind::Row)
        C = std::min(C ? C : VF, 128 / A.Load->getType()->getScalarSizeInBits());
    C = C ? C : 4;
    auto Block = [&](const Twine &Name) {
      return BasicBlock::Create(Where->getContext(), "rownest." + Name, Where->getParent(), Where);
    };
    Head = Block("head"), Main = Block("main"), Left = Block("left"), Tail = Block("tail");
    Close = Block("close");
  }
  unsigned columns() const { return C; }
  void erase() {
    for (BasicBlock *BB : {Head, Main, Left, Tail, Close})
      BB->dropAllReferences();
    for (BasicBlock *BB : {Head, Main, Left, Tail, Close})
      BB->eraseFromParent();
  }

private:
  using Lanes = SmallVector<SmallVector<Value *, 4>, 4>; // vector, state

  LoadInst *load(IRBuilder<> &B, const Access &A, unsigned Lanes, Value *P) {
    Type *T = A.Load->getType();
    if (Lanes > 1)
      T = FixedVectorType::get(T, Lanes);
    LoadInst *L = B.CreateAlignedLoad(T, P, A.Load->getAlign());
    L->setMetadata(LLVMContext::MD_tbaa, A.Load->getMetadata(LLVMContext::MD_tbaa));
    L->setDebugLoc(A.Load->getDebugLoc());
    return L;
  }

  // The address of an access in column J + K of a row
  Value *place(IRBuilder<> &B, const Access &A, unsigned Row, unsigned K, bool Outside = false) {
    const Address &To = At.find(A.Load)->second;
    Value *&P = First[{A.Load, Row}];
    if (!P) {
      IRBuilder<> H(Head->getTerminator());
      P = H.CreatePtrAdd(To.Start, H.CreateMul(H.CreateAdd(Base, H.getInt64(Row)), To.Outer));
    }
    if (Outside)
      return P;
    return B.CreatePtrAdd(B.CreatePtrAdd(P, B.CreateMul(J, To.Inner)),
                          B.CreateMul(To.Inner, B.getInt64(K)));
  }

  // Columns J, ..., J + Count - 1 for the rows of vector S: one vector per column
  SmallVector<Value *, 16> read(IRBuilder<> &B, const Access &A, unsigned S, unsigned Count,
                                bool Outside = false) {
    SmallVector<Value *, 16> V;
    auto Place = [&](unsigned Row, unsigned K) { return place(B, A, S * VF + Row, K, Outside); };
    if (A.How == Kind::Row && Count > 1) {
      // Vector k holds Count elements of row k and of every Count-th row behind it.
      for (unsigned K = 0; K < Count; ++K) {
        SmallVector<Value *, 16> Part;
        for (unsigned Row = K; Row < VF; Row += Count)
          Part.push_back(load(B, A, Count, Place(Row, A.Down ? Count - 1 : 0)));
        V.push_back(concatenateVectors(B, Part));
      }
      transpose(B, V);
      if (A.Down)
        std::reverse(V.begin(), V.end());
      return V;
    }
    for (unsigned K = 0; K < Count; ++K) {
      if (A.How == Kind::Same) {
        V.push_back(B.CreateVectorSplat(VF, load(B, A, 1, Place(0, K))));
      } else if (A.How == Kind::Side) {
        V.push_back(load(B, A, VF, Place(0, K)));
      } else {
        Value *W = PoisonValue::get(FixedVectorType::get(A.Load->getType(), VF));
        for (unsigned Row = 0; Row < VF; ++Row)
          W = B.CreateInsertElement(W, load(B, A, 1, Place(Row, K)), Row);
        V.push_back(W);
      }
    }
    return V;
  }

  // Transposes each square of V.size() rows by as many columns with log2 rounds of
  // perfect shuffles. The squares lie in different 128-bit parts.
  void transpose(IRBuilder<> &B, SmallVector<Value *, 16> &V) {
    unsigned Side = V.size();
    for (unsigned Round = 1; Round < Side; Round *= 2) {
      SmallVector<Value *, 16> W;
      for (unsigned K = 0; K < Side / 2; ++K)
        for (unsigned Half : {0u, Side / 2}) {
          SmallVector<int, 64> Mask;
          for (unsigned L = 0; L < VF; ++L)
            Mask.push_back(L / Side * Side + Half + L % Side / 2 + L % 2 * VF);
          W.push_back(B.CreateShuffleVector(V[K], V[K + Side / 2], Mask));
        }
      V = std::move(W);
    }
  }

  // A value from outside the inner loop, for the rows of vector S
  Value *outside(Value *V, unsigned S) {
    Value *&W = PerRow[{V, S}];
    if (!W) {
      IRBuilder<> B(Head->getTerminator());
      W = N.O->isLoopInvariant(V)
              ? B.CreateVectorSplat(VF, V)
              : read(B, N.Loads.find(cast<LoadInst>(V))->second, S, 1, true)[0];
    }
    return W;
  }

  Value *widen(IRBuilder<> &B, Instruction *Y, function_ref<Value *(Value *)> Of) {
    SmallVector<Value *, 4> Op;
    for (Value *V : isa<CallInst>(Y) ? cast<CallInst>(Y)->args() : Y->operands())
      Op.push_back(Of(V));
    Type *T = FixedVectorType::get(Y->getType(), VF);
    Value *V;
    if (auto *Call = dyn_cast<IntrinsicInst>(Y))
      V = B.CreateIntrinsic(Call->getIntrinsicID(), {T}, Op);
    else if (auto *Cast = dyn_cast<CastInst>(Y))
      V = B.CreateCast(Cast->getOpcode(), Op[0], T);
    else if (auto *Cmp = dyn_cast<CmpInst>(Y))
      V = B.CreateCmp(Cmp->getPredicate(), Op[0], Op[1]);
    else if (isa<SelectInst>(Y))
      V = B.CreateSelect(Op[0], Op[1], Op[2]);
    else
      V = B.CreateNAryOp(Y->getOpcode(), Op);
    if (auto *W = dyn_cast<Instruction>(V)) {
      W->copyIRFlags(Y);
      W->setDebugLoc(Y->getDebugLoc());
    }
    return V;
  }

  // Count iterations of the inner loop for every row, in source order
  Lanes steps(IRBuilder<> &B, Lanes Now, unsigned Count) {
    DenseMap<const Value *, SmallVector<Value *, 16>> Shared;
    for (auto &[L, A] : N.Loads)
      if (A.How == Kind::Same && N.I->contains(L))
        Shared[L] = read(B, A, 0, Count);
    for (unsigned S = 0; S < Q; ++S) {
      auto Columns = Shared;
      for (auto &[L, A] : N.Loads)
        if (A.How != Kind::Same && N.I->contains(L))
          Columns[L] = read(B, A, S, Count);
      for (unsigned K = 0; K < Count; ++K) {
        DenseMap<const Value *, Value *> Known;
        for (auto [State, V] : zip(N.States, Now[S]))
          Known[State.Phi] = V;
        for (auto &[L, V] : Columns)
          Known[L] = V[K];
        auto Of = [&](Value *V) {
          auto It = Known.find(V);
          return It == Known.end() ? outside(V, S) : It->second;
        };
        for (Instruction *Y : N.Body)
          Known[Y] = widen(B, Y, Of);
        for (auto [State, V] : zip(N.States, Now[S]))
          V = Of(State.Next);
      }
    }
    return Now;
  }

  // Fetches the next tile while this one runs, in the order of its addresses: memory
  // delivers one long run faster than R short ones. The addresses are right for rows
  // without gaps, and only hints in any case.
  void fetch(IRBuilder<> &B) {
    for (auto &[L, A] : N.Loads) {
      if (A.How != Kind::Row || !N.I->contains(L))
        continue;
      unsigned Bytes = R * C * A.Load->getType()->getScalarSizeInBits() / 8;
      Value *Done = B.CreateMul(B.CreateMul(J, At.find(L)->second.Inner), B.getInt64(R));
      Value *Next = B.CreatePtrAdd(place(B, A, R, 0, true), Done);
      for (unsigned Line = 0; Line < Bytes; Line += 64)
        B.CreateIntrinsic(Intrinsic::prefetch, {B.getPtrTy()},
                          {B.CreateConstGEP1_64(B.getInt8Ty(), Next, Line), B.getInt32(0),
                           B.getInt32(3), B.getInt32(1)});
    }
  }

  // One loop over columns: phis, body, latch. Returns the states behind it.
  Lanes loop(BasicBlock *Self, BasicBlock *From, BasicBlock *To, Value *Begin, Value *End,
             const Lanes &Init, unsigned Count) {
    IRBuilder<> B(Self);
    PHINode *Counter = B.CreatePHI(B.getInt64Ty(), 2, "rownest.j");
    Counter->addIncoming(Begin, From);
    Lanes Old = merge(B, Init, From);
    J = Counter;
    if (Count > 1 && Fetch)
      fetch(B);
    Lanes New = steps(B, Old, Count);
    Value *Next = B.CreateAdd(Counter, B.getInt64(Count));
    Counter->addIncoming(Next, Self);
    join(Old, New, Self);
    markDone(B.CreateCondBr(B.CreateICmpEQ(Next, End), To, Self));
    return New;
  }
  Lanes merge(IRBuilder<> &B, const Lanes &From, BasicBlock *Pred) {
    Lanes P(Q);
    for (unsigned S = 0; S < Q; ++S)
      for (Value *V : From[S]) {
        PHINode *Phi = B.CreatePHI(V->getType(), 2, "rownest.s");
        Phi->addIncoming(V, Pred);
        P[S].push_back(Phi);
      }
    return P;
  }
  void join(const Lanes &Phis, const Lanes &From, BasicBlock *Pred) {
    for (unsigned S = 0; S < Q; ++S)
      for (auto [Phi, V] : zip(Phis[S], From[S]))
        cast<PHINode>(Phi)->addIncoming(V, Pred);
  }

public:
  // Close and the edges into Head are left open. Done[p] gets the final values of
  // state p, one lane per row, and more lanes up to Width.
  SmallVector<Value *, 4> Done;
  void emit(Value *Row, Value *Rows, Value *Columns, unsigned Width) {
    // The last tile ends at the last row.
    IRBuilder<> H(Head);
    Base = H.CreateBinaryIntrinsic(Intrinsic::umin, Row, H.CreateSub(Rows, H.getInt64(R)));
    Value *Whole = H.CreateAnd(Columns, H.getInt64(-uint64_t(C)));
    H.CreateBr(Main);
    Lanes Init(Q);
    for (unsigned S = 0; S < Q; ++S)
      for (const State &State : N.States)
        Init[S].push_back(outside(State.Start, S));

    Lanes Most = loop(Main, Head, Left, H.getInt64(0), Whole, Init, C);
    IRBuilder<> L(Left);
    L.CreateCondBr(L.CreateICmpEQ(Whole, Columns), Close, Tail);
    Lanes All = loop(Tail, Left, Close, Whole, Columns, Most, 1);

    IRBuilder<> Z(Close);
    Lanes Final = merge(Z, Most, Left);
    join(Final, All, Tail);
    SmallVector<int, 16> Pad(Width, -1);
    std::iota(Pad.begin(), Pad.begin() + R, 0);
    for (unsigned P = 0; P < N.States.size(); ++P) {
      SmallVector<Value *, 2> Part;
      for (unsigned S = 0; S < Q; ++S)
        Part.push_back(Final[S][P]);
      Done.push_back(Z.CreateShuffleVector(concatenateVectors(Z, Part), Pad));
    }
  }
};

// Puts tiles in front of the nest: Front (is it worth it?) -> Pre (is it allowed?) ->
// Pick -> a kernel -> the outer body of its rows -> Next -> Pick, or -> Rest, the nest
// as it was.
class Tiling {
  const Nest &N;
  ScalarEvolution &SE;
  const TargetTransformInfo &TTI;
  Function &F;
  LLVMContext &X;
  IntegerType *I64;
  BasicBlock *Front, *Pre, *Header, *Before, *Inner, *After, *Latch, *Exit;
  SCEVExpander Exp;
  Value *RowsM1, *ColumnsM1; // trip counts minus one
  Addresses At;

  DenseMap<const SCEV *, Value *> Known;
  SmallVector<Instruction *, 8> Freezes;

  // The value of S in front of the nest. The address of a store behind a condition may be
  // poison, and an undef may differ at each use. So tests and kernels share one frozen value.
  // To freeze only the answer of all tests would not do: false and poison is poison.
  Value *expand(const SCEV *S) {
    Value *&V = Known[S];
    if (!V) {
      V = Exp.expandCodeFor(S, S->getType(), Pre->getTerminator());
      if (!isGuaranteedNotToBeUndefOrPoison(V)) {
        V = IRBuilder<>(Pre->getTerminator()).CreateFreeze(V);
        Freezes.push_back(cast<Instruction>(V));
      }
    }
    return V;
  }
  Value *count(const SCEV *S) {
    return Exp.expandCodeFor(SE.getNoopOrZeroExtend(S, I64), I64, Front->getTerminator());
  }

  // --- Tests on entry -------------------------------------------------------

  // Does an index stay in its narrow type? It is affine, so its extremes are at the
  // corners. With counters below 2^(62 - Bits) no sum here reaches 2^63.
  Value *stays(IRBuilder<> &B, const Narrow &T) {
    Value *Low = expand(T.At.Start), *High = Low, *Zero = B.getInt64(0);
    for (auto [Count, Step] : {std::pair{RowsM1, T.At.Outer}, {ColumnsM1, T.At.Inner}}) {
      Value *Way = B.CreateMul(Count, expand(Step));
      Low = B.CreateAdd(Low, B.CreateBinaryIntrinsic(Intrinsic::smin, Way, Zero));
      High = B.CreateAdd(High, B.CreateBinaryIntrinsic(Intrinsic::smax, Way, Zero));
    }
    APInt Least = T.Signed ? APInt::getSignedMinValue(T.Bits).sext(64) : APInt(64, 0);
    APInt Most = T.Signed ? APInt::getSignedMaxValue(T.Bits).sext(64)
                          : APInt::getMaxValue(T.Bits).zext(64);
    Value *Few = B.CreateICmpULT(B.CreateOr(RowsM1, ColumnsM1), B.getInt64(1ull << (62 - T.Bits)));
    return B.CreateAnd(Few, B.CreateAnd(B.CreateICmpSGE(Low, B.getInt(Least)),
                                        B.CreateICmpSLE(High, B.getInt(Most))));
  }

  // The bytes [Low, High) that an access touches in the whole nest. Good becomes
  // false if they wrap around the address space.
  std::pair<Value *, Value *> bytes(IRBuilder<> &B, const Range &A, Value *&Good) {
    Value *Start = B.CreatePtrToInt(expand(A.At.Start), I64), *Zero = B.getInt64(0);
    Value *Down = Zero, *Up = B.getInt64(A.Size);
    // Do not compare the counts: in a square nest both are the same value.
    for (auto [Count, Step] : {std::pair{RowsM1, A.At.Outer}, {ColumnsM1, A.At.Inner}}) {
      if (Step->isZero())
        continue;
      Value *Product = B.CreateBinaryIntrinsic(Intrinsic::smul_with_overflow, Count, expand(Step));
      Value *Way = B.CreateExtractValue(Product, 0), *Wraps = B.CreateExtractValue(Product, 1);
      Value *Small = B.CreateICmpULT(B.CreateAdd(Way, B.getInt64(1ull << 61)), B.getInt64(1ull << 62));
      Good = B.CreateAnd(Good, B.CreateAnd(Small, B.CreateNot(Wraps)));
      Down = B.CreateAdd(Down, B.CreateBinaryIntrinsic(Intrinsic::smin, Way, Zero));
      Up = B.CreateAdd(Up, B.CreateBinaryIntrinsic(Intrinsic::smax, Way, Zero));
    }
    Value *Low = B.CreateAdd(Start, Down), *High = B.CreateAdd(Start, Up);
    Good = B.CreateAnd(Good, B.CreateAnd(B.CreateICmpULE(Low, Start), B.CreateICmpULT(Start, High)));
    return {Low, High};
  }

  // Is the nest large enough? A condition is tested only if those before it hold:
  // otherwise it may be poison where the source never looks at it.
  Value *pays(IRBuilder<> &B, Value *Rows, Value *Columns, unsigned LeastRows,
              unsigned LeastColumns, unsigned Work) {
    Value *Go = B.getTrue();
    for (auto [Condition, Side] : N.Guards)
      Go = B.CreateLogicalAnd(Go, Side ? Condition : B.CreateNot(Condition));
    // The upper limit keeps the counters of the tiles from wrapping.
    for (auto [Count, Few] : {std::pair{RowsM1, LeastRows}, {ColumnsM1, LeastColumns}})
      Go = B.CreateLogicalAnd(
          Go, B.CreateICmpULT(B.CreateSub(Count, B.getInt64(Few - 1)), B.getInt64(1ull << 62)));
    return B.CreateLogicalAnd(Go, B.CreateICmpUGE(B.CreateMul(Rows, Columns), B.getInt64(Work)));
  }

  // Do the addresses mean what Reader thinks, and is no input written?
  Value *allowed(IRBuilder<> &B) {
    Value *Go = B.getTrue();
    for (const Narrow &T : N.Tests)
      Go = B.CreateAnd(Go, stays(B, T));
    MapVector<const Instruction *, std::pair<Value *, Value *>> Ends;
    auto Bytes = [&](const Range &A) {
      auto [It, New] = Ends.insert({A.Of, {}});
      if (New)
        It->second = bytes(B, A, Go);
      return It->second;
    };
    for (auto &[Write, Read] : N.Pairs) {
      auto W = Bytes(Write), D = Bytes(Read);
      Go = B.CreateAnd(Go, B.CreateOr(B.CreateICmpULE(W.second, D.first),
                                      B.CreateICmpULE(D.second, W.first)));
    }
    return Go;
  }

  // --- The outer body ---------------------------------------------------------

  // Copies the outer loop without its inner loop. It takes the final states of row r
  // from lane r - Base.
  void rows(PHINode *Each, PHINode *Base, ArrayRef<PHINode *> Done, ValueToValueMapTy &Map,
            SmallVectorImpl<BasicBlock *> &Copies);

public:
  Tiling(const Nest &N, ScalarEvolution &SE, const TargetTransformInfo &TTI)
      : N(N), SE(SE), TTI(TTI), F(*N.O->getHeader()->getParent()), X(F.getContext()),
        I64(Type::getInt64Ty(X)), Front(N.O->getLoopPreheader()), Header(N.O->getHeader()),
        Before(N.I->getLoopPreheader()), Inner(N.I->getHeader()), After(N.I->getUniqueExitBlock()),
        Latch(N.O->getLoopLatch()), Exit(N.O->getUniqueExitBlock()), Exp(SE, "rownest") {}
  bool emit(bool Small, DominatorTree &DT, LoopInfo &LI, OptimizationRemarkEmitter &ORE);
};

void Tiling::rows(PHINode *Each, PHINode *Base, ArrayRef<PHINode *> Done,
                  ValueToValueMapTy &Map, SmallVectorImpl<BasicBlock *> &Copies) {
  for (BasicBlock *BB : N.O->blocks())
    if (BB != Inner) {
      auto *Copy = CloneBasicBlock(BB, Map, ".row", &F);
      Copy->moveBefore(Header);
      Map[BB] = Copy;
      Copies.push_back(Copy);
    }
  auto *Skip = cast<BasicBlock>(Map[Before]), *Behind = cast<BasicBlock>(Map[After]);
  IRBuilder<> B(&*Behind->getFirstInsertionPt());
  Value *Lane = B.CreateSub(Each, Base);
  for (PHINode &Phi : After->phis()) {
    auto *Copy = cast<PHINode>(Map[&Phi]);
    Value *V = Phi.getIncomingValueForBlock(Inner);
    if (auto It = Map.find(V); It != Map.end())
      V = It->second;
    for (auto [S, Lanes] : zip(N.States, Done))
      if (S.Next == V)
        V = B.CreateExtractElement(Lanes, Lane);
    Copy->eraseFromParent();
    Map[&Phi] = V;
  }
  remapInstructionsInBlocks(Copies, Map);
  Skip->getTerminator()->eraseFromParent();
  IRBuilder<>(Skip).CreateBr(Behind);
}

bool Tiling::emit(bool Small, DominatorTree &DT, LoopInfo &LI, OptimizationRemarkEmitter &ORE) {
  SCEVExpanderCleaner Cleaner(Exp);
  SmallVector<const SCEV *, 32> Need{N.Rows, N.Columns};
  auto Want = [&](const Affine &A) { Need.append({A.Start, A.Outer, A.Inner}); };
  for (auto &[L, A] : N.Loads)
    Want(A.At);
  for (const Narrow &A : N.Tests)
    Want(A.At);
  for (auto &[Write, Read] : N.Pairs)
    Want(Write.At);
  if (!all_of(Need, [&](const SCEV *S) { return Exp.isSafeToExpandAt(S, Front->getTerminator()); }))
    return false;
  Pre = SplitBlock(Front, Front->getTerminator(), &DT, &LI, nullptr, "rownest.tests");
  RowsM1 = count(N.Rows), ColumnsM1 = count(N.Columns);
  for (auto &[L, A] : N.Loads)
    At[L] = {expand(A.At.Start), expand(A.At.Outer), expand(A.At.Inner)};

  // Nothing reaches the new blocks until the cost is known.
  auto Block = [&](const Twine &Name) {
    return BasicBlock::Create(X, "rownest." + Name, &F, Header);
  };
  BasicBlock *Pick = Block("pick");
  IRBuilder<> B(Front->getTerminator()), P(Pick);
  Value *Rows = B.CreateAdd(RowsM1, B.getInt64(1)), *Columns = B.CreateAdd(ColumnsM1, B.getInt64(1));
  PHINode *Row = P.CreatePHI(I64, 2, "rownest.row");

  // The wide kernel takes up to 16 rows: two vectors hide the latency of an addition,
  // but more rows would be too many streams, and too many lines in one set of the
  // cache if the stride is a power of two. The narrow kernel takes four.
  unsigned Bits =
      TTI.getRegisterBitWidth(TargetTransformInfo::RGK_FixedWidthVector).getFixedValue();
  SmallVector<std::unique_ptr<Kernel>, 2> Kernels;
  // The model rates the latency of a short chain of integers too high: with 2/3 for them
  // too, a clamped sum of 16-bit words lost a fifth of its speed on SSE2.
  bool Whole = any_of(N.States, [](const State &S) { return S.Phi->getType()->isIntegerTy(); });
  auto Try = [&](unsigned VF, unsigned Q) {
    auto K = std::make_unique<Kernel>(N, At, VF, Q, Header);
    K->emit(Row, Rows, Columns, Kernels.empty() ? K->R : Kernels[0]->R);
    InstructionCost Vector = cost(*K->Main, TTI);
    InstructionCost Scalar = std::max(cost(*Inner, TTI), chain(N, TTI)) * (K->R * K->columns());
    bool Pays = Vector.isValid() && Scalar.isValid() && Vector * (Whole ? 4 : 3) <= Scalar * 2;
    ORE.emit([&] {
      return OptimizationRemarkAnalysis("row-nest", "Cost", N.O->getStartLoc(), Header)
             << ore::NV("Rows", K->R) << " rows side by side" << (Pays ? "" : " do not pay")
             << ", cost of " << ore::NV("Columns", K->columns()) << " columns "
             << ore::NV("Vector", Vector) << " against " << ore::NV("Scalar", Scalar);
    });
    if (Pays || Small)
      Kernels.push_back(std::move(K));
    else
      K->erase();
  };
  unsigned Wide = Small ? 2 : std::min(Bits / N.Widest, MaxRows);
  if (Wide >= 2)
    Try(Wide, Small ? 1 : std::clamp(MaxRows / Wide, 1u, 2u));
  if (!Kernels.empty() && Kernels[0]->R > 4)
    Try(std::min(Wide, 4u), 4 / std::min(Wide, 4u));
  if (Kernels.empty()) {
    Pick->eraseFromParent();
    for (Instruction *X : Freezes)
      X->eraseFromParent();
    for (Value *V : {Rows, Columns})
      if (auto *Sum = dyn_cast<Instruction>(V))
        Sum->eraseFromParent();
    return false;
  }
  Cleaner.markResultUsed();

  // The rows of a tile. Behind the last whole tile a kernel sums rows again that are
  // done already. Nobody looks at the lanes of those.
  BasicBlock *Begin = Block("rows");
  IRBuilder<> G(Begin);
  PHINode *Base = G.CreatePHI(I64, 2, "rownest.base"), *End = G.CreatePHI(I64, 2, "rownest.end");
  for (auto &K : Kernels) {
    IRBuilder<> Z(K->Close);
    Base->addIncoming(K->Base, K->Close);
    End->addIncoming(Z.CreateAdd(K->Base, Z.getInt64(K->R)), K->Close);
    Z.CreateBr(Begin);
  }
  SmallVector<PHINode *, 4> Done;
  for (unsigned P = 0; P < N.States.size(); ++P) {
    Done.push_back(G.CreatePHI(Kernels[0]->Done[P]->getType(), 2, "rownest.done"));
    for (auto &K : Kernels)
      Done.back()->addIncoming(K->Done[P], K->Close);
  }
  ValueToValueMapTy Map;
  SmallVector<BasicBlock *, 8> Copies;
  PHINode *Each = PHINode::Create(I64, 2, "rownest.each");
  rows(Each, Base, Done, Map, Copies);
  auto *RowHead = cast<BasicBlock>(Map[Header]), *RowLatch = cast<BasicBlock>(Map[Latch]);
  Each->insertInto(RowHead, RowHead->begin());
  G.CreateBr(RowHead);

  // Values that the outer loop carries pass from row to row and from tile to tile.
  BasicBlock *Next = Block("next"), *Rest = Block("scalar");
  IRBuilder<> Carries(Row);
  for (PHINode &Phi : Header->phis()) {
    auto *Copy = cast<PHINode>(Map[&Phi]);
    PHINode *Carry = Carries.CreatePHI(Phi.getType(), 2, "rownest.carry");
    Carry->addIncoming(Phi.getIncomingValueForBlock(Pre), Pre);
    Carry->addIncoming(Copy->getIncomingValueForBlock(RowLatch), Next);
    int K = Copy->getBasicBlockIndex(Pre);
    Copy->setIncomingValue(K, Carry);
    Copy->setIncomingBlock(K, Begin);
  }
  RowLatch->getTerminator()->eraseFromParent();
  IRBuilder<> W(RowLatch), U(Next);
  Value *EachNext = W.CreateAdd(Each, W.getInt64(1));
  markDone(W.CreateCondBr(W.CreateICmpEQ(EachNext, End), Next, RowHead));
  Each->addIncoming(Row, Begin);
  Each->addIncoming(EachNext, RowLatch);
  markDone(U.CreateCondBr(U.CreateICmpEQ(End, Rows), Exit, Pick));
  Row->addIncoming(U.getInt64(0), Pre);
  Row->addIncoming(End, Next);
  for (PHINode &Phi : Exit->phis()) {
    Value *V = Phi.getIncomingValueForBlock(Latch);
    if (auto It = Map.find(V); It != Map.end())
      V = It->second;
    Phi.addIncoming(V, Next);
  }

  // The narrow kernel does the last few rows, or all if the wide one does not fit.
  if (Kernels.size() == 1) {
    P.CreateBr(Kernels[0]->Head);
  } else {
    Value *Fits = B.CreateICmpUGE(Rows, B.getInt64(Kernels[0]->R));
    unsigned Few = std::max(Kernels[0]->R / 2, Kernels[1]->R);
    Value *More = P.CreateICmpUGT(P.CreateSub(Rows, Row), P.getInt64(Few));
    P.CreateCondBr(P.CreateAnd(Fits, More), Kernels[0]->Head, Kernels[1]->Head);
  }
  // The main loop of a kernel runs at least once.
  unsigned Least = std::max(Kernels[0]->columns(), Kernels.back()->columns());
  Value *Pays = pays(B, Rows, Columns, Kernels.back()->R, std::max(Least, 2u), Small ? 0 : MinWork);
  B.CreateCondBr(Pays, Pre, Rest);
  Front->getTerminator()->eraseFromParent();
  Header->replacePhiUsesWith(Pre, Rest);
  IRBuilder<>(Rest).CreateBr(Header);
  IRBuilder<> A(Pre->getTerminator());
  A.CreateCondBr(allowed(A), Pick, Rest);
  Pre->getTerminator()->eraseFromParent();
  return true;
}

struct RowNest : OptionalPassInfoMixin<RowNest> {
  bool Small; // for proofs: tiles of two rows, whatever they cost
  explicit RowNest(bool Small = false) : Small(Small) {}

  bool one(Function &F, FunctionAnalysisManager &AM, SmallPtrSetImpl<BasicBlock *> &Declined) {
    auto &LI = AM.getResult<LoopAnalysis>(F);
    auto &SE = AM.getResult<ScalarEvolutionAnalysis>(F);
    auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
    auto &AC = AM.getResult<AssumptionAnalysis>(F);
    auto &AA = AM.getResult<AAManager>(F);
    auto &TTI = AM.getResult<TargetIRAnalysis>(F);
    auto &ORE = AM.getResult<OptimizationRemarkEmitterAnalysis>(F);
    for (Loop *I : LI.getLoopsInPreorder()) {
      Loop *O = I->getParentLoop();
      if (!I->isInnermost() || !O || Declined.contains(I->getHeader()))
        continue;
      Declined.insert(I->getHeader());
      Inspector First(*O, *I, SE, DT, AA);
      if (!First.run()) {
        if (First.Why.empty()) // switched off, or done
          continue;
        ORE.emit([&] {
          return OptimizationRemarkMissed("row-nest", "Declined", I->getStartLoc(), I->getHeader())
                 << "rows not side by side: " << First.Why;
        });
        continue;
      }
      // Only a nest that fits is made canonical. The others stay the same.
      simplifyLoop(O, &DT, &LI, &SE, &AC, nullptr, false);
      formLCSSARecursively(*O, DT, &LI, &SE);
      auto N = Inspector(*O, *I, SE, DT, AA).run();
      if (N && O->isLoopSimplifyForm() && Tiling(*N, SE, TTI).emit(Small, DT, LI, ORE))
        addStringMetadataToLoop(O, Done.data(), 1);
      return true;
    }
    return false;
  }

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    if (!target(F))
      return PreservedAnalyses::all();
    SmallPtrSet<BasicBlock *, 16> Declined;
    bool Changed = false;
    while (one(F, AM, Declined)) {
      Changed = true;
      AM.invalidate(F, PreservedAnalyses::none());
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfRowNest", LLVM_VERSION_STRING, [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback([](StringRef Name, FunctionPassManager &PM,
                                                  ArrayRef<PassBuilder::PipelineElement>) {
              bool Test = Name == "as-if-row-nest-small";
              if (!Test && Name != "as-if-row-nest")
                return false;
              PM.addPass(RowNest(Test));
              return true;
            });
            PB.registerVectorizerStartEPCallback([](FunctionPassManager &PM, OptimizationLevel L) {
              if (L == OptimizationLevel::O3 || L == OptimizationLevel::O2)
                PM.addPass(RowNest());
            });
          }};
}
