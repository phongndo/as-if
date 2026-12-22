// Optional LLVM 23 plugin for linear recurrences over the integers mod 2^w.
// It has no runtime dependency.
//
// A single-block loop keeps K states of one integer type. One iteration does
//
//   S' = A S + (B x + c)
//
// with constant matrices A and B, the elements x that it loads, and an
// invariant c. A checksum such as Adler-32, a polynomial hash and a running sum
// all have this form. No loop vectorizer takes them, because S' needs S. But
//
//   n iterations:  A^n S + sum_t A^(n-1-t) (B x_t + c),
//
// so a block of n iterations is one wide load and one dot product with constant
// weights for each state. If the loop stores its one state each time, log2(n)
// shift-and-add steps give every partial state (Kogge and Stone, 1973). Words
// form a commutative ring, so no value needs a test. The only run-time test is
// that no store of the block overlaps a load that moves above it.
// AsIf.Optimizations.LinRec has the arithmetic and the overlap test.
#include "HardwareFP.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
#include "llvm/Transforms/Utils/ScalarEvolutionExpander.h"
#include <optional>

using namespace llvm;
namespace {
// How many blocks a loop already has in front of it. A second, narrower one
// serves short loops and remainders.
constexpr StringLiteral Level("asif.linrec.level");
constexpr unsigned MaxStates = 8;

static bool target(const Function &F) {
  if (F.hasOptSize() || !asif::hardwareFP(F, {}))
    return false;
  for (auto Attr : {Attribute::SanitizeAddress, Attribute::SanitizeMemory,
                    Attribute::SanitizeThread, Attribute::SanitizeHWAddress,
                    Attribute::SanitizeMemTag})
    if (F.hasFnAttribute(Attr))
      return false;
  return true;
}

using Row = SmallVector<APInt, 4>;
using Matrix = SmallVector<Row, 4>;

Matrix multiply(const Matrix &X, const Matrix &Y, unsigned W) {
  Matrix R(X.size(), Row(Y[0].size(), APInt(W, 0)));
  for (unsigned I = 0; I < X.size(); ++I)
    for (unsigned K = 0; K < Y.size(); ++K)
      for (unsigned J = 0; J < Y[0].size(); ++J)
        R[I][J] += X[I][K] * Y[K][J];
  return R;
}

Matrix identity(unsigned K, unsigned W) {
  Matrix R(K, Row(K, APInt(W, 0)));
  for (unsigned I = 0; I < K; ++I)
    R[I][I] = 1;
  return R;
}

// A linear form in the states, other values of the loop, and one.
struct Form {
  Row S;
  MapVector<Value *, APInt> Term;
  APInt C;
};

class Reader {
  const Loop &L;
  ArrayRef<PHINode *> States;
  unsigned W;
  DenseMap<Value *, bool> Dep;
  DenseMap<Value *, std::optional<Form>> Seen;

  static void add(Form &X, const Form &Y, const APInt &F) {
    for (unsigned I = 0; I < X.S.size(); ++I)
      X.S[I] += Y.S[I] * F;
    for (auto &[V, C] : Y.Term) {
      auto [It, New] = X.Term.insert({V, C * F});
      if (!New)
        It->second += C * F;
    }
    X.C += Y.C * F;
  }

  bool depends(Value *V) {
    auto *I = dyn_cast<Instruction>(V);
    if (!I || !L.contains(I))
      return false;
    if (isa<PHINode>(I))
      return is_contained(States, I);
    auto [It, New] = Dep.try_emplace(V, false);
    if (!New)
      return It->second;
    bool D = any_of(I->operands(), [&](Value *O) { return depends(O); });
    return Dep[V] = D;
  }

  std::optional<Form> compute(Value *V) {
    Form R{Row(States.size(), APInt(W, 0)), {}, APInt(W, 0)};
    const APInt One(W, 1);
    if (auto *C = dyn_cast<ConstantInt>(V)) {
      R.C = C->getValue();
      return R;
    }
    for (unsigned I = 0; I < States.size(); ++I)
      if (V == States[I]) {
        R.S[I] = 1;
        return R;
      }
    if (auto *I = dyn_cast<BinaryOperator>(V); I && L.contains(I)) {
      Value *X = I->getOperand(0), *Y = I->getOperand(1);
      switch (I->getOpcode()) {
      case Instruction::Or:
        if (!cast<PossiblyDisjointInst>(I)->isDisjoint())
          break;
        [[fallthrough]];
      case Instruction::Add:
      case Instruction::Sub: {
        auto P = read(X), Q = read(Y);
        if (!P || !Q)
          return std::nullopt;
        add(R, *P, One);
        add(R, *Q, I->getOpcode() == Instruction::Sub ? -One : One);
        return R;
      }
      case Instruction::Mul:
      case Instruction::Shl: {
        bool Shift = I->getOpcode() == Instruction::Shl;
        auto *C = dyn_cast<ConstantInt>(Y);
        if (!C || (Shift && C->getValue().uge(W)))
          break;
        auto P = read(X);
        if (!P)
          return std::nullopt;
        add(R, *P, Shift ? One.shl(C->getValue()) : C->getValue());
        return R;
      }
      default:
        break;
      }
    }
    if (depends(V))
      return std::nullopt;
    R.Term.insert({V, One});
    return R;
  }

public:
  Reader(const Loop &L, ArrayRef<PHINode *> States, unsigned W)
      : L(L), States(States), W(W) {}
  std::optional<Form> read(Value *V) {
    if (auto It = Seen.find(V); It != Seen.end())
      return It->second;
    auto R = compute(V);
    Seen[V] = R;
    return R;
  }
};

struct Plan {
  SmallVector<PHINode *, 4> States, IVs;
  unsigned W = 0;
  SmallVector<Form, 4> Next;
  Matrix A, B;
  // The elements of one iteration in address order, and the value that the
  // loop uses for each: the load or its extension.
  SmallVector<LoadInst *, 16> Loads;
  SmallVector<Value *, 16> Leaves;
  std::optional<Instruction::CastOps> Ext;
  StoreInst *Store = nullptr;
  const SCEVAddRecExpr *From = nullptr, *To = nullptr;
  const SCEV *BTC = nullptr;
  bool Exclusive = false; // The store holds the state before its update
};

// The address of an access that moves by a constant each iteration.
const SCEVAddRecExpr *address(Value *P, const Loop &L, ScalarEvolution &SE,
                              std::optional<int64_t> Step = std::nullopt) {
  auto *AR = dyn_cast<SCEVAddRecExpr>(SE.getSCEV(P));
  if (!AR || AR->getLoop() != &L || !AR->isAffine())
    return nullptr;
  if (!Step)
    return AR;
  auto *C = dyn_cast<SCEVConstant>(AR->getStepRecurrence(SE));
  return C && C->getAPInt().getSExtValue() == *Step ? AR : nullptr;
}

// The terms that change in the loop must be consecutive loads that all have the
// same type and extension.
bool elements(ArrayRef<Value *> Leaves, const Loop &L, ScalarEvolution &SE,
              const DataLayout &DL, Plan &P) {
  struct Element {
    int64_t Offset;
    LoadInst *Load;
    Value *Leaf;
  };
  SmallVector<Element, 16> Order;
  for (Value *V : Leaves) {
    auto *D = dyn_cast<LoadInst>(V);
    std::optional<Instruction::CastOps> Ext;
    if (isa<ZExtInst, SExtInst>(V)) {
      Ext = cast<CastInst>(V)->getOpcode();
      D = dyn_cast<LoadInst>(cast<CastInst>(V)->getOperand(0));
    }
    if (!D || !D->getType()->isIntegerTy() ||
        !DL.typeSizeEqualsStoreSize(D->getType()))
      return false;
    auto *AR = address(D->getPointerOperand(), L, SE);
    if (!AR)
      return false;
    if (Order.empty())
      P.From = AR, P.Ext = Ext;
    auto Offset = SE.computeConstantDifference(AR, P.From);
    if (!Offset || Ext != P.Ext ||
        (!Order.empty() && D->getType() != Order[0].Load->getType()))
      return false;
    Order.push_back({Offset->getSExtValue(), D, V});
  }
  if (Order.empty())
    return true;
  llvm::sort(Order, [](auto &X, auto &Y) { return X.Offset < Y.Offset; });
  int64_t Size = DL.getTypeStoreSize(Order[0].Load->getType());
  for (auto [I, E] : enumerate(Order)) {
    if (E.Offset != Order[0].Offset + int64_t(I) * Size)
      return false;
    P.Loads.push_back(E.Load);
    P.Leaves.push_back(E.Leaf);
  }
  P.From = address(P.Loads[0]->getPointerOperand(), L, SE,
                   Size * int64_t(Order.size()));
  return P.From;
}

std::optional<Plan> inspect(Loop &L, ScalarEvolution &SE) {
  BasicBlock *Body = L.getHeader();
  const DataLayout &DL = Body->getModule()->getDataLayout();
  // Clang writes vectorize(disable) as a width of one.
  auto Width = getOptionalElementCountLoopAttribute(&L);
  if ((hasVectorizeTransformation(&L) & TM_Disable) ||
      (Width && Width->isScalar()))
    return std::nullopt;
  if (!L.isInnermost() || L.getNumBlocks() != 1 || !L.getUniqueExitBlock())
    return std::nullopt;
  Plan P;
  P.BTC = SE.getBackedgeTakenCount(&L);
  if (isa<SCEVCouldNotCompute>(P.BTC) || !P.BTC->getType()->isIntegerTy() ||
      SE.getTypeSizeInBits(P.BTC->getType()) > 64)
    return std::nullopt;

  for (PHINode &Phi : Body->phis()) {
    if (SE.isSCEVable(Phi.getType()))
      if (auto *AR = dyn_cast<SCEVAddRecExpr>(SE.getSCEV(&Phi));
          AR && AR->getLoop() == &L && AR->isAffine()) {
        P.IVs.push_back(&Phi);
        continue;
      }
    auto *T = dyn_cast<IntegerType>(Phi.getType());
    if (!T || (P.W && P.W != T->getBitWidth()) ||
        !isPowerOf2_32(T->getBitWidth()) || T->getBitWidth() < 8 ||
        T->getBitWidth() > 64)
      return std::nullopt;
    P.W = T->getBitWidth();
    P.States.push_back(&Phi);
  }
  if (P.States.empty() || P.States.size() > MaxStates)
    return std::nullopt;

  for (Instruction &I : *Body) {
    if (auto *S = dyn_cast<StoreInst>(&I)) {
      if (P.Store || !S->isSimple() || S->getPointerAddressSpace())
        return std::nullopt;
      P.Store = S;
    } else if (auto *D = dyn_cast<LoadInst>(&I)) {
      if (!D->isSimple() || D->getPointerAddressSpace())
        return std::nullopt;
    } else if (I.mayHaveSideEffects() || I.mayReadFromMemory()) {
      return std::nullopt;
    }
  }

  Reader R(L, P.States, P.W);
  SmallSetVector<Value *, 16> Leaves;
  for (PHINode *Phi : P.States) {
    auto F = R.read(Phi->getIncomingValueForBlock(Body));
    if (!F)
      return std::nullopt;
    P.A.push_back(F->S);
    for (auto &[V, C] : F->Term)
      if (!L.isLoopInvariant(V))
        Leaves.insert(V);
    P.Next.push_back(std::move(*F));
  }
  if (!elements(Leaves.getArrayRef(), L, SE, DL, P))
    return std::nullopt;
  for (Form &F : P.Next) {
    Row B;
    for (Value *V : P.Leaves) {
      auto It = F.Term.find(V);
      B.push_back(It == F.Term.end() ? APInt(P.W, 0) : It->second);
    }
    P.B.push_back(B);
  }

  if (P.Store) {
    // Other loads may see what the store wrote, but nothing uses them.
    Value *V = P.Store->getValueOperand();
    P.Exclusive = V == P.States[0];
    // A state that forgets the last one is clean even if that was poison. The
    // scan would multiply it by zero, and poison * 0 is poison.
    if (P.States.size() != 1 || P.A[0][0].isZero() || P.Loads.size() > 1 ||
        (!P.Exclusive && V != P.States[0]->getIncomingValueForBlock(Body)) ||
        (!P.Loads.empty() &&
         DL.getTypeStoreSize(P.Loads[0]->getType()) != P.W / 8))
      return std::nullopt;
    P.To = address(P.Store->getPointerOperand(), L, SE, P.W / 8);
    if (!P.To)
      return std::nullopt;
  } else if (P.Loads.empty() || P.A == identity(P.States.size(), P.W)) {
    // A closed form, or plain sums, which LoopVectorize handles.
    return std::nullopt;
  }
  return P;
}

// Emits the body of one block. V writes inside the loop, B before it.
struct Block {
  const Plan &P;
  IRBuilder<> &B, &V;
  unsigned Lanes, VF;
  LLVMContext &X = B.getContext();
  IntegerType *IW = IntegerType::get(X, P.W);

  Constant *word(const APInt &C) { return ConstantInt::get(X, C); }
  Constant *splat(const APInt &C) {
    return ConstantVector::getSplat(ElementCount::getFixed(Lanes), word(C));
  }

  // The part of one iteration that no element changes.
  Value *invariant(const Form &F) {
    Value *R = word(F.C);
    for (auto &[Y, C] : F.Term)
      if (!is_contained(P.Leaves, Y))
        R = B.CreateAdd(R, B.CreateMul(Y, word(C)));
    return R;
  }

  // Returns the next state in every lane, and the words to store.
  std::pair<Value *, Value *> scan(Value *Old, Value *Wide) {
    const APInt &C = P.A[0][0];
    Value *In = B.CreateVectorSplat(Lanes, invariant(P.Next[0]));
    if (Wide) {
      if (!P.B[0][0].isOne())
        Wide = V.CreateMul(Wide, splat(P.B[0][0]));
      In = V.CreateAdd(Wide, In);
    }
    APInt Q = C; // C^D
    for (unsigned D = 1; D < Lanes; D *= 2, Q *= Q) {
      SmallVector<int, 64> Mask;
      for (unsigned I = 0; I < Lanes; ++I)
        Mask.push_back(I < D ? Lanes + I : I - D);
      Value *Up = V.CreateShuffleVector(
          In, Constant::getNullValue(In->getType()), Mask);
      In = V.CreateAdd(In, Q.isOne() ? Up : V.CreateMul(Up, splat(Q)));
    }
    SmallVector<Constant *, 64> Powers;
    APInt R = C;
    for (unsigned I = 0; I < Lanes; ++I, R *= C)
      Powers.push_back(word(R));
    Value *Out = V.CreateAdd(
        In, C.isOne() ? Old : V.CreateMul(Old, ConstantVector::get(Powers)));
    // The last lane of In, not of Out, so that the carried chain is one
    // addition, or one multiplication and one addition.
    Value *Tail =
        V.CreateShuffleVector(In, SmallVector<int, 64>(Lanes, Lanes - 1));
    Value *New =
        V.CreateAdd(Q.isOne() ? Old : V.CreateMul(Old, splat(Q)), Tail);
    if (P.Exclusive) {
      SmallVector<int, 64> Mask{0};
      for (unsigned I = 0; I + 1 < Lanes; ++I)
        Mask.push_back(Lanes + I);
      Out = V.CreateShuffleVector(Old, Out, Mask);
    }
    return {New, Out};
  }

  // The dot product of the elements and the weights of one state.
  Value *dot(Value *Wide, ArrayRef<APInt> Weights) {
    // If the exact sum fits 32 bits, it is taken there and extended.
    unsigned Bits = Wide->getType()->getScalarSizeInBits(), W = P.W;
    APInt Bound(128, 0);
    for (const APInt &Y : Weights)
      Bound += Y.zext(128);
    Bound *= APInt::getLowBitsSet(128, Bits);
    if (W == 64 && Bits < 32 && P.Ext == Instruction::ZExt &&
        Bound.getActiveBits() <= 32)
      W = 32;
    Value *E = Wide;
    // An element without weight may be poison, and the state must stay clean.
    if (any_of(Weights, [](const APInt &Y) { return Y.isZero(); }))
      E = V.CreateFreeze(E);
    if (W != Bits)
      E = V.CreateCast(*P.Ext, E,
                       FixedVectorType::get(IntegerType::get(X, W), Lanes));
    if (!all_of(Weights, [](const APInt &Y) { return Y.isOne(); })) {
      SmallVector<Constant *, 64> Cs;
      for (const APInt &Y : Weights)
        Cs.push_back(word(Y.trunc(W)));
      E = V.CreateMul(E, ConstantVector::get(Cs));
    }
    return V.CreateZExt(V.CreateAddReduce(E), IW);
  }

  // Returns the next value of each state.
  SmallVector<Value *, 4> sums(ArrayRef<PHINode *> Old, Value *Wide) {
    unsigned K = P.States.size(), U = P.Loads.size();
    // Column t * U + j of Weights is column j of A^(VF-1-t) B. Sum is
    // 1 + A + ... + A^(VF-1), the weights of the invariant part.
    Matrix Power = identity(K, P.W), Weights(K, Row(Lanes, APInt(P.W, 0))),
           Sum(K, Row(K, APInt(P.W, 0)));
    for (unsigned T = VF; T-- > 0; Power = multiply(P.A, Power, P.W)) {
      Matrix G = multiply(Power, P.B, P.W);
      for (unsigned R = 0; R < K; ++R) {
        for (unsigned J = 0; J < U; ++J)
          Weights[R][T * U + J] = G[R][J];
        for (unsigned Q = 0; Q < K; ++Q)
          Sum[R][Q] += Power[R][Q];
      }
    }
    SmallVector<Value *, 4> Inv, New;
    for (const Form &F : P.Next)
      Inv.push_back(invariant(F));
    for (unsigned R = 0; R < K; ++R) {
      Value *Total = dot(Wide, Weights[R]);
      for (unsigned Q = 0; Q < K; ++Q) {
        const APInt &C = Power[R][Q];
        if (!C.isZero())
          Total = V.CreateAdd(Total, C.isOne() ? Old[Q]
                                               : V.CreateMul(Old[Q], word(C)));
        if (!Sum[R][Q].isZero())
          Total = V.CreateAdd(Total, B.CreateMul(Inv[Q], word(Sum[R][Q])));
      }
      New.push_back(Total);
    }
    return New;
  }
};

// True if no store of the block overlaps a load that moves above it. The store
// may trail the load, or lie behind all loads. If it comes first in the
// iteration it must also miss the element loaded after it. The difference
// wraps, so a store just below the load is not behind it.
Value *apart(IRBuilder<> &B, Value *From, Value *To, bool StoreFirst,
             unsigned Size, Value *Iters) {
  Value *S = B.CreatePtrToInt(From, B.getInt64Ty());
  Value *D = B.CreatePtrToInt(To, B.getInt64Ty());
  Value *End = StoreFirst ? B.CreateAdd(D, B.getInt64(Size)) : D;
  Value *Before = B.CreateICmpULE(End, S);
  Value *Behind =
      B.CreateICmpUGE(B.CreateSub(D, S), B.CreateMul(Iters, B.getInt64(Size)));
  if (StoreFirst)
    Behind = B.CreateAnd(Behind, B.CreateICmpUGE(D, S));
  return B.CreateOr(Before, Behind);
}

InstructionCost cost(const BasicBlock &BB, const TargetTransformInfo &TTI) {
  InstructionCost C = 0;
  for (const Instruction &I : BB)
    C += TTI.getInstructionCost(&I, TargetTransformInfo::TCK_RecipThroughput);
  return C;
}

// Is one block cheap enough to replace its iterations? It must save an eighth,
// which covers the tests around it. The last block is the shortest and runs at
// most three times, so it must save half.
bool pays(InstructionCost Block, InstructionCost Iterations, unsigned Rank) {
  return Rank == 2 ? Block * 2 <= Iterations : Block * 8 < Iterations * 7;
}

// The trip count and the start of each induction variable before the first
// block.
struct Origin {
  Value *Trip = nullptr;
  bool KeepLast = false;
  SmallDenseMap<PHINode *, Value *, 4> Start;
};

// Puts a loop over blocks in front of L, which does the rest. If a block does
// not pay, leaves the function as it was.
bool version(Loop &L, const Plan &P, ScalarEvolution &SE,
             const TargetTransformInfo &TTI, unsigned Depth, bool Small,
             Origin &O) {
  BasicBlock *Body = L.getHeader(), *Pre = L.getLoopPreheader(),
             *Exit = L.getUniqueExitBlock();
  Function &F = *Body->getParent();
  LLVMContext &X = F.getContext();
  unsigned K = P.States.size(), U = std::max<unsigned>(P.Loads.size(), 1);
  Type *Elt = P.Loads.empty() ? P.States[0]->getType() : P.Loads[0]->getType();
  unsigned Size = F.getParent()->getDataLayout().getTypeStoreSize(Elt);
  // One register of elements. Sums of wide elements take four. A sum adds
  // across its lanes once a block, so it starts with twice that. A scan gains
  // nothing from a longer block. The last block, a quarter, serves short rows.
  unsigned Lanes =
      TTI.getRegisterBitWidth(TargetTransformInfo::RGK_FixedWidthVector)
          .getFixedValue() /
      8 / Size;
  if (!P.Store && Size >= 4)
    Lanes *= 4;
  unsigned Rank = P.Store ? Depth + 1 : Depth;
  if (Rank > 2 || (Small && Depth))
    return false;
  Lanes = Small ? 4 : Rank == 0 ? Lanes * 2 : Rank == 1 ? Lanes : Lanes / 4;
  unsigned VF = Lanes / U;
  if (Lanes < 4 || Lanes % U || !isPowerOf2_32(VF) || (Rank == 2 && VF < 8))
    return false;
  // A running sum already ends one element a cycle. Four at a time save so
  // little that a row of 32 elements lost more in the tests on entry.
  if (P.Store && P.A[0][0].isOne() && VF == 4 && !Small)
    return false;

  // A block leaves only the states. If anything else of the last iteration is
  // used outside, L must run once more.
  bool KeepLast = any_of(Exit->phis(), [&](PHINode &Phi) {
    Value *V = Phi.getIncomingValueForBlock(Body);
    return !L.isLoopInvariant(V) && none_of(P.States, [&](PHINode *S) {
      return S->getIncomingValueForBlock(Body) == V;
    });
  });

  // A loop that an earlier run of the pass has split has no record here.
  if (Depth && (!O.Trip || O.KeepLast != KeepLast))
    return false;
  O.KeepLast = KeepLast;

  Instruction *T = Pre->getTerminator();
  SCEVExpander Exp(SE, "linrec");
  SCEVExpanderCleaner Cleaner(Exp);
  SmallVector<const SCEV *, 8> Need{P.BTC};
  for (PHINode *Phi : P.IVs) {
    auto *AR = cast<SCEVAddRecExpr>(SE.getSCEV(Phi));
    Need.append({AR->getStart(), AR->getStepRecurrence(SE)});
  }
  for (auto *AR : {P.From, P.To})
    if (AR)
      Need.push_back(AR->getStart());
  if (!all_of(Need, [&](auto *S) { return Exp.isSafeToExpandAt(S, T); }))
    return false;

  // Nothing reaches the new blocks until the cost is known.
  auto *Setup = BasicBlock::Create(X, "", &F, Body);
  auto *Main = BasicBlock::Create(X, "linrec.body", &F, Body);
  auto *Done = BasicBlock::Create(X, "linrec.done", &F, Body);
  auto *Rest = BasicBlock::Create(X, "linrec.rest", &F, Body);
  Value *BTC = Exp.expandCodeFor(P.BTC, P.BTC->getType(), T);
  IRBuilder<> B(Setup), V(Main);
  auto *I64 = B.getInt64Ty();
  // 2^64 iterations wrap to none, and L does them all.
  BTC = B.CreateZExt(BTC, I64);
  Value *Trip = KeepLast ? BTC : B.CreateAdd(BTC, B.getInt64(1), "linrec.trip");
  Value *Iters = B.CreateAnd(Trip, B.getInt64(-uint64_t(VF)), "linrec.iters");
  Value *Go = B.CreateICmpNE(Iters, B.getInt64(0));
  auto Start = [&](const SCEVAddRecExpr *AR) -> Value * {
    return AR ? Exp.expandCodeFor(AR->getStart(), AR->getType(), T) : nullptr;
  };
  Value *From = Start(P.From), *To = Start(P.To);
  if (From && To)
    Go = B.CreateAnd(
        Go, apart(B, From, To, P.Store->comesBefore(P.Loads[0]), Size, Iters));
  // Where the blocks end. Each block length divides the one before, so a later
  // loop ends at a multiple of its own length too. Without this LLVM sees a sum
  // of remainders, finds it too expensive, and does not unroll the rest.
  if (!Depth)
    O.Trip = Trip;
  Value *End = Depth ? B.CreateAnd(O.Trip, B.getInt64(-uint64_t(VF))) : Iters;
  SmallVector<std::pair<PHINode *, Value *>, 8> Resume;
  for (PHINode *Phi : P.IVs) {
    if (!Depth)
      O.Start[Phi] = Phi->getIncomingValueForBlock(Pre);
    const SCEV *Step =
        cast<SCEVAddRecExpr>(SE.getSCEV(Phi))->getStepRecurrence(SE);
    Value *By = Exp.expandCodeFor(Step, Step->getType(), T);
    By = B.CreateMul(B.CreateZExtOrTrunc(End, By->getType()), By);
    Value *First = O.Start.lookup(Phi);
    Resume.push_back({Phi, Phi->getType()->isPointerTy()
                               ? B.CreatePtrAdd(First, By)
                               : B.CreateAdd(First, By)});
  }

  auto *Index = V.CreatePHI(I64, 2, "linrec.i");
  Index->addIncoming(B.getInt64(0), Pre);
  SmallVector<PHINode *, 4> Old;
  for (PHINode *Phi : P.States) {
    Value *Init = Phi->getIncomingValueForBlock(Pre);
    if (P.Store)
      Init = B.CreateVectorSplat(Lanes, Init);
    Old.push_back(V.CreatePHI(Init->getType(), 2, "linrec.s"));
    Old.back()->addIncoming(Init, Pre);
  }
  auto At = [&](Value *Base, unsigned Stride) {
    return V.CreatePtrAdd(Base, V.CreateMul(Index, B.getInt64(Stride)));
  };
  Value *Wide = nullptr;
  if (From)
    Wide = V.CreateAlignedLoad(FixedVectorType::get(Elt, Lanes),
                               At(From, Size * U), P.Loads[0]->getAlign());
  Block Emit{P, B, V, Lanes, VF};
  SmallVector<Value *, 4> New;
  if (P.Store) {
    auto [Next, Out] = Emit.scan(Old[0], Wide);
    V.CreateAlignedStore(Out, At(To, Size), P.Store->getAlign());
    New.push_back(Next);
  } else {
    New = Emit.sums(Old, Wide);
  }
  Value *Next = V.CreateAdd(Index, B.getInt64(VF), "linrec.next");
  Index->addIncoming(Next, Main);
  for (unsigned R = 0; R < K; ++R)
    Old[R]->addIncoming(New[R], Main);
  auto *Latch = V.CreateCondBr(V.CreateICmpEQ(Next, Iters), Done, Main);
  auto Hint = [&](StringRef Name, ArrayRef<Metadata *> Value) {
    SmallVector<Metadata *, 2> M{MDString::get(X, Name)};
    M.append(Value.begin(), Value.end());
    return MDNode::get(X, M);
  };
  auto *ID = MDNode::getDistinct(
      X,
      {nullptr,
       Hint("llvm.loop.isvectorized", ConstantAsMetadata::get(B.getInt32(1))),
       Hint("llvm.loop.unroll.runtime.disable", {})});
  ID->replaceOperandWith(0, ID);
  Latch->setMetadata(LLVMContext::MD_loop, ID);

  if (!Small && !pays(cost(*Main, TTI), cost(*Body, TTI) * VF, Rank)) {
    for (BasicBlock *BB : {Setup, Main, Done, Rest})
      BB->dropAllReferences();
    for (BasicBlock *BB : {Setup, Main, Done, Rest})
      BB->eraseFromParent();
    return false;
  }
  Cleaner.markResultUsed();

  IRBuilder<> D(Done);
  for (unsigned R = 0; R < K; ++R)
    Resume.push_back(
        {P.States[R],
         P.Store ? D.CreateExtractElement(New[R], uint64_t(0)) : New[R]});
  if (KeepLast) {
    D.CreateBr(Rest);
  } else {
    D.CreateCondBr(D.CreateICmpEQ(Iters, Trip), Exit, Rest);
    for (PHINode &Phi : Exit->phis()) {
      Value *Y = Phi.getIncomingValueForBlock(Body);
      for (auto &[S, Final] : Resume)
        if (is_contained(P.States, S) &&
            S->getIncomingValueForBlock(Body) == Y) {
          Y = Final;
          break;
        }
      Phi.addIncoming(Y, Done);
    }
  }
  IRBuilder<> Q(Rest);
  for (auto &[Phi, Final] : Resume) {
    auto *M = Q.CreatePHI(Phi->getType(), 2);
    M->addIncoming(Phi->getIncomingValueForBlock(Pre), Pre);
    M->addIncoming(Final, Done);
    int I = Phi->getBasicBlockIndex(Pre);
    Phi->setIncomingValue(I, M);
    Phi->setIncomingBlock(I, Rest);
  }
  Q.CreateBr(Body);
  B.CreateCondBr(Go, Main, Rest);
  T->eraseFromParent();
  Pre->splice(Pre->end(), Setup);
  Setup->eraseFromParent();
  return true;
}

struct LinRec : OptionalPassInfoMixin<LinRec> {
  bool Small;
  explicit LinRec(bool Small = false) : Small(Small) {}

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    if (!target(F))
      return PreservedAnalyses::all();
    SmallPtrSet<BasicBlock *, 16> Declined;
    DenseMap<BasicBlock *, Origin> Origins;
    bool Changed = false, Again = true;
    while (Again) {
      Again = false;
      auto &LI = AM.getResult<LoopAnalysis>(F);
      auto &SE = AM.getResult<ScalarEvolutionAnalysis>(F);
      auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
      auto &AC = AM.getResult<AssumptionAnalysis>(F);
      auto &TTI = AM.getResult<TargetIRAnalysis>(F);
      for (Loop *L : LI.getLoopsInPreorder()) {
        unsigned Depth = getOptionalIntLoopAttribute(L, Level).value_or(0);
        if (Declined.contains(L->getHeader()) ||
            getBooleanLoopAttribute(L, "llvm.loop.isvectorized"))
          continue;
        auto P = inspect(*L, SE);
        if (P) {
          // Only a loop that fits is made canonical. The others stay the same.
          Changed |= simplifyLoop(L, &DT, &LI, &SE, &AC, nullptr, false);
          Changed |= formLCSSA(*L, DT, &LI, &SE);
          P = inspect(*L, SE);
        }
        if (!P || !L->isLoopSimplifyForm() ||
            !version(*L, *P, SE, TTI, Depth, Small, Origins[L->getHeader()])) {
          Declined.insert(L->getHeader());
          continue;
        }
        addStringMetadataToLoop(L, Level.data(), Depth + 1);
        AM.invalidate(F, PreservedAnalyses::none());
        Again = Changed = true;
        break;
      }
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfLinRec", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &PM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  bool Test = Name == "as-if-lin-rec-small";
                  if (!Test && Name != "as-if-lin-rec")
                    return false;
                  PM.addPass(LinRec(Test));
                  return true;
                });
            PB.registerVectorizerStartEPCallback([](FunctionPassManager &PM,
                                                    OptimizationLevel L) {
              if (L == OptimizationLevel::O3 || L == OptimizationLevel::O2) {
                PM.addPass(LinRec());
              }
            });
          }};
}
