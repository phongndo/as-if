// Optional LLVM 23 plugin for floating-point reductions of integer values.
// It has no runtime dependency. Numerical contract in docs/exact-reduce.md.
//
// If every term is an integer and no partial sum exceeds 2^p in magnitude,
// where p is the precision, then no addition rounds and the order of the
// terms cannot matter. The loop then runs in chunks on integer accumulators,
// which LoopVectorize handles without fast-math flags. A chunk is admitted by
//
//   before it:  |S| + K * M <= 2^p,  M a bound on one iteration, or
//   after it:   S + chunk <= 2^p,    when no term is negative, since the
//               partial sums then lie between S >= -2^p and the total.
//
// The first refused chunk resumes the original loop from its own start.
// AsIf.Optimizations.ExactReduce has the arithmetic.
#include "HardwareFP.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/LCSSA.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
#include "llvm/Transforms/Utils/ScalarEvolutionExpander.h"
#include <functional>
#include <optional>

using namespace llvm;
using namespace llvm::PatternMatch;
namespace {
using Wide = __int128;
constexpr StringLiteral Visited("asif.exact.versioned");
// Shorter loops go straight to the original, and 64-bit lanes need more
// iterations to pay. Longer chunks would only add work to a refused one. The small set lets Alive2 unroll every path.
struct Sizes {
  uint64_t MinTrip, LongTrip, MaxChunk, PostChunk, MinChunk, Early;
  bool Half;
};
constexpr Sizes Usual{24, 64, 1 << 16, 4096, 64, 1024, false},
    Small{2, 2, 2, 2, 1, 2, true};

static bool target(const Function &F) {
  // Every admitted operation is exact, so denormal modes do not matter and
  // excess precision could only delay a rounding that never happens. The
  // refused path is the original code. Rounding down is excluded because an
  // exact zero sum would then be negative.
  if (F.hasOptSize())
    return false;
  for (auto Attr : {Attribute::StrictFP, Attribute::SanitizeAddress,
                    Attribute::SanitizeMemory, Attribute::SanitizeThread,
                    Attribute::SanitizeHWAddress})
    if (F.hasFnAttribute(Attr))
      return false;
  return true;
}

// A value of the loop body that is an integer on every defined execution.
// Magnitude covers every intermediate result, so each fits the format.
struct Expr {
  Wide Lo, Hi, Magnitude;
  std::function<Value *(IRBuilder<> &, ValueToValueMapTy &, Type *)> Emit;
};

static Wide power(unsigned N) { return Wide(1) << N; }
static Wide mag(Wide Lo, Wide Hi) { return std::max(-Lo, Hi); }
static unsigned digits(Type *T) {
  return APFloat::semanticsPrecision(T->getFltSemantics());
}

static Value *mapped(ValueToValueMapTy &Map, Value *V) {
  auto It = Map.find(V);
  return It == Map.end() ? V : static_cast<Value *>(It->second);
}

class Matcher {
  const Sizes &Z;
  ScalarEvolution &SE;
  AssumptionCache &AC;
  DominatorTree &DT;
  BasicBlock *Body;

  static std::optional<Expr> fits(Expr E, Type *T) {
    E.Magnitude = std::max(E.Magnitude, mag(E.Lo, E.Hi));
    if (mag(E.Lo, E.Hi) > power(digits(T)))
      return std::nullopt;
    return E;
  }

  static Expr sum(const Expr &A, const Expr &B, bool Minus) {
    Expr R{A.Lo + (Minus ? -B.Hi : B.Lo), A.Hi + (Minus ? -B.Lo : B.Hi),
           std::max(A.Magnitude, B.Magnitude), nullptr};
    R.Emit = [=](IRBuilder<> &Bld, ValueToValueMapTy &M, Type *T) {
      Value *X = A.Emit(Bld, M, T), *Y = B.Emit(Bld, M, T);
      return Minus ? Bld.CreateSub(X, Y) : Bld.CreateAdd(X, Y);
    };
    return R;
  }

  static Expr product(const Expr &A, const Expr &B, bool Square) {
    Wide P[] = {A.Lo * B.Lo, A.Lo * B.Hi, A.Hi * B.Lo, A.Hi * B.Hi};
    Expr R{*std::min_element(P, P + 4), *std::max_element(P, P + 4),
           std::max(A.Magnitude, B.Magnitude), nullptr};
    if (Square)
      R.Lo = 0;
    R.Emit = [=](IRBuilder<> &Bld, ValueToValueMapTy &M, Type *T) {
      Value *X = A.Emit(Bld, M, T);
      return Bld.CreateMul(X, Square ? X : B.Emit(Bld, M, T));
    };
    return R;
  }

  std::optional<Expr> convert(Value *X, bool Signed, Type *T) {
    auto *Int = dyn_cast<IntegerType>(X->getType());
    if (!Int || Int->getBitWidth() > 64)
      return std::nullopt;
    SimplifyQuery Query(Body->getDataLayout(), &DT, &AC,
                        dyn_cast<Instruction>(X));
    Query.CanUseUndef = false;
    auto CR = computeConstantRangeIncludingKnownBits(X, Signed, Query);
    if (SE.isSCEVable(X->getType())) {
      auto *S = SE.getSCEV(X);
      CR = CR.intersectWith(Signed ? SE.getSignedRange(S)
                                   : SE.getUnsignedRange(S),
                            Signed ? ConstantRange::Signed
                                   : ConstantRange::Unsigned);
    }
    if (CR.isEmptySet())
      return std::nullopt;
    Expr E{Signed ? Wide(CR.getSignedMin().getSExtValue())
                  : Wide(CR.getUnsignedMin().getZExtValue()),
           Signed ? Wide(CR.getSignedMax().getSExtValue())
                  : Wide(CR.getUnsignedMax().getZExtValue()),
           0, nullptr};
    // One choice for every use in the clone. Otherwise the two factors of a
    // square could differ and its lower bound of zero would be wrong.
    bool Freeze = !isGuaranteedNotToBeUndefOrPoison(X, &AC, nullptr, &DT);
    E.Emit = [=](IRBuilder<> &B, ValueToValueMapTy &M, Type *To) -> Value * {
      Value *V = mapped(M, X);
      auto *Ext = dyn_cast<CastInst>(V);
      Value *Core = V;
      if (Ext && (isa<ZExtInst>(Ext) || isa<SExtInst>(Ext)))
        Core = Ext->getOperand(0);
      if (Freeze) {
        // Keep an extension next to its load for the target's dot products.
        Core = B.CreateFreeze(Core);
        V = Ext && Core != V && (isa<ZExtInst>(Ext) || isa<SExtInst>(Ext))
                ? B.CreateCast(Ext->getOpcode(), Core, Ext->getType())
                : Core;
      }
      return Signed ? B.CreateSExtOrTrunc(V, To) : B.CreateZExtOrTrunc(V, To);
    };
    return fits(E, T);
  }

  std::optional<Expr> merge(Value *C, const std::optional<Expr> &A,
                            const std::optional<Expr> &B) {
    if (!A || !B || C->getType()->isVectorTy())
      return std::nullopt;
    Expr X = *A, Y = *B;
    Expr R{std::min(X.Lo, Y.Lo), std::max(X.Hi, Y.Hi),
           std::max(X.Magnitude, Y.Magnitude), nullptr};
    R.Emit = [=](IRBuilder<> &Bld, ValueToValueMapTy &M, Type *T) {
      auto *P = X.Emit(Bld, M, T), *Q = Y.Emit(Bld, M, T);
      return Bld.CreateSelect(mapped(M, C), P, Q);
    };
    return R;
  }

public:
  Matcher(Loop &L, const Sizes &Z, ScalarEvolution &SE, AssumptionCache &AC,
          DominatorTree &DT)
      : Z(Z), SE(SE), AC(AC), DT(DT), Body(L.getHeader()) {}

  bool plain(Type *T) const {
    return T->isFloatTy() || T->isDoubleTy() || (Z.Half && T->isHalfTy());
  }

  std::optional<Expr> integer(Value *V, unsigned Depth = 0) {
    Type *T = V->getType();
    Value *X, *Y, *Z;
    if (!plain(T) || Depth > 8)
      return std::nullopt;
    if (auto *C = dyn_cast<ConstantFP>(V)) {
      const APFloat &F = C->getValueAPF();
      if (!F.isFinite() || !F.isInteger() || F.isNegZero())
        return std::nullopt;
      APSInt I(64, /*isUnsigned=*/false);
      bool Exact;
      if (F.convertToInteger(I, APFloat::rmTowardZero, &Exact) !=
          APFloat::opOK)
        return std::nullopt;
      int64_t N = I.getSExtValue();
      return fits({N, N, 0,
                   [N](IRBuilder<> &, ValueToValueMapTy &, Type *To) {
                     return ConstantInt::getSigned(To, N);
                   }},
                  T);
    }
    if (match(V, m_SIToFP(m_Value(X))))
      return convert(X, true, T);
    if (match(V, m_UIToFP(m_Value(X))))
      return convert(X, false, T);
    if (match(V, m_FPExt(m_Value(X))) || match(V, m_FPTrunc(m_Value(X)))) {
      auto E = integer(X, Depth + 1);
      return E ? fits(*E, T) : E;
    }
    auto both = [&](Value *A, Value *B, auto Combine) -> std::optional<Expr> {
      auto P = integer(A, Depth + 1), Q = integer(B, Depth + 1);
      if (!P || !Q)
        return std::nullopt;
      return fits(Combine(*P, *Q), T);
    };
    if (match(V, m_FAdd(m_Value(X), m_Value(Y))))
      return both(X, Y, [](auto &A, auto &B) { return sum(A, B, false); });
    if (match(V, m_FSub(m_Value(X), m_Value(Y))))
      return both(X, Y, [](auto &A, auto &B) { return sum(A, B, true); });
    if (match(V, m_FMul(m_Value(X), m_Value(Y))))
      return both(X, Y,
                  [&](auto &A, auto &B) { return product(A, B, X == Y); });
    // A negated zero is still the integer zero. The sum starts at positive
    // zero or a nonzero integer, so the sign of a zero term never shows.
    if (match(V, m_FNeg(m_Value(X))) || match(V, m_FAbs(m_Value(X)))) {
      bool Abs = isa<IntrinsicInst>(V);
      auto E = integer(X, Depth + 1);
      if (!E)
        return std::nullopt;
      Expr R{Abs ? Wide(0) : -E->Hi, Abs ? mag(E->Lo, E->Hi) : -E->Lo,
             E->Magnitude, nullptr};
      R.Emit = [Abs, Inner = *E](IRBuilder<> &B, ValueToValueMapTy &M,
                                 Type *To) -> Value * {
        Value *N = Inner.Emit(B, M, To);
        return Abs ? B.CreateBinaryIntrinsic(Intrinsic::abs, N, B.getFalse())
                   : B.CreateNeg(N);
      };
      return fits(R, T);
    }
    if (match(V, m_Select(m_Value(Z), m_Value(X), m_Value(Y))))
      return merge(Z, integer(X, Depth + 1), integer(Y, Depth + 1));
    return std::nullopt;
  }

  // The increment that takes P to V, if V only adds integers to P. Terms
  // are kept apart: Low is negative as soon as one of them can be, and
  // Magnitude bounds every partial sum inside the iteration.
  struct Step {
    Expr E;
    Wide Reach;
    bool Falls;
  };

  std::optional<Step> chain(Value *V, PHINode *P,
                            SmallPtrSetImpl<Instruction *> &Seen,
                            unsigned Depth = 0) {
    if (V == P)
      return Step{{0, 0, 0,
                   [](IRBuilder<> &, ValueToValueMapTy &, Type *T) -> Value * {
                     return ConstantInt::get(T, 0);
                   }},
                  0,
                  false};
    auto *I = dyn_cast<Instruction>(V);
    if (!I || I->getParent() != Body || Depth > 32 ||
        (isa<FPMathOperator>(I) && I->hasAllowReassoc()))
      return std::nullopt;
    auto extend = [&](Value *Prev, const std::optional<Expr> &Term,
                      bool Minus) -> std::optional<Step> {
      if (!Term)
        return std::nullopt;
      auto S = chain(Prev, P, Seen, Depth + 1);
      if (!S)
        return std::nullopt;
      Seen.insert(I);
      Expr E = sum(S->E, *Term, Minus);
      Wide R = S->Reach + mag(Term->Lo, Term->Hi);
      return Step{E, R, S->Falls || (Minus ? Term->Hi > 0 : Term->Lo < 0)};
    };
    Value *X, *Y, *Z;
    if (match(I, m_FAdd(m_Value(X), m_Value(Y)))) {
      if (auto S = extend(X, integer(Y), false))
        return S;
      return extend(Y, integer(X), false);
    }
    if (I->getOpcode() == Instruction::FSub)
      return extend(I->getOperand(0), integer(I->getOperand(1)), true);
    if (auto *II = dyn_cast<IntrinsicInst>(I)) {
      if ((II->getIntrinsicID() != Intrinsic::fmuladd &&
           II->getIntrinsicID() != Intrinsic::fma) ||
          II->hasOperandBundles() || II->isConvergent())
        return std::nullopt;
      X = II->getArgOperand(0), Y = II->getArgOperand(1);
      auto A = integer(X), B = integer(Y);
      if (!A || !B)
        return std::nullopt;
      // Both contractions are exact, because the product fits by itself.
      return extend(II->getArgOperand(2),
                    fits(product(*A, *B, X == Y), I->getType()), false);
    }
    if (match(I, m_Select(m_Value(Z), m_Value(X), m_Value(Y)))) {
      auto A = chain(X, P, Seen, Depth + 1), B = chain(Y, P, Seen, Depth + 1);
      if (!A || !B)
        return std::nullopt;
      auto E = merge(Z, A->E, B->E);
      if (!E)
        return std::nullopt;
      Seen.insert(I);
      return Step{*E, std::max(A->Reach, B->Reach), A->Falls || B->Falls};
    }
    return std::nullopt;
  }

  bool contained(PHINode *P, Value *Last,
                 const SmallPtrSetImpl<Instruction *> &Seen) {
    auto inside = [&](User *U) {
      return Seen.contains(dyn_cast<Instruction>(U));
    };
    if (!all_of(P->users(), inside))
      return false;
    for (Instruction *I : Seen)
      for (User *U : I->users())
        if (!inside(U) &&
            !(I == Last &&
              (U == P || cast<Instruction>(U)->getParent() != Body)))
          return false;
    return true;
  }
};

struct Reduction {
  PHINode *Phi;
  Instruction *Last;
  Expr Term;
  Wide Reach;
  bool Post;     // test the total after the chunk instead of before
  Value *Start;  // i64
};

struct Plan {
  SmallVector<Reduction, 4> Sums;
  uint64_t Chunk;
};

static uint64_t floorPower(Wide N, uint64_t Max) {
  uint64_t R = 1;
  while (Wide(R) * 2 <= N && R < Max)
    R *= 2;
  return R;
}

static std::optional<Plan> inspect(Loop &L, const Sizes &Z,
                                   ScalarEvolution &SE, AssumptionCache &AC,
                                   DominatorTree &DT) {
  BasicBlock *Body = L.getHeader(), *Pre = L.getLoopPreheader(),
             *End = L.getUniqueExitBlock();
  if (L.getNumBlocks() != 1 || !Pre || !End || Body->hasAddressTaken() ||
      !isa<UncondBrInst>(Pre->getTerminator()) ||
      hasDisableAllTransformsHint(&L) ||
      getOptionalBoolLoopAttribute(&L, "llvm.loop.vectorize.enable") == false)
    return std::nullopt;
  auto *Br = dyn_cast<CondBrInst>(Body->getTerminator());
  if (!Br || Br->getMetadata(Visited))
    return std::nullopt;
  for (Instruction &I : *Body) {
    if (&I == Br)
      continue;
    // A refused chunk reads its inputs again and must leave no trace.
    if (I.mayHaveSideEffects() || I.getType()->isTokenTy())
      return std::nullopt;
    if (auto *Load = dyn_cast<LoadInst>(&I); Load && !Load->isSimple())
      return std::nullopt;
    if (auto *Call = dyn_cast<CallBase>(&I);
        Call && (!isa<IntrinsicInst>(Call) || Call->isConvergent()))
      return std::nullopt;
  }
  auto *Count = SE.getBackedgeTakenCount(&L);
  if (isa<SCEVCouldNotCompute>(Count) || !Count->getType()->isIntegerTy() ||
      SE.getTypeSizeInBits(Count->getType()) > 64)
    return std::nullopt;

  Matcher M(L, Z, SE, AC, DT);
  Plan Out{{}, Z.MaxChunk};
  for (PHINode &P : Body->phis()) {
    if (!P.getType()->isFloatingPointTy())
      continue;
    // One reduction that needs its order would still serialize the loop.
    if (!M.plain(P.getType()))
      return std::nullopt;
    auto *Last = dyn_cast<Instruction>(P.getIncomingValueForBlock(Body));
    SmallPtrSet<Instruction *, 8> Seen;
    auto Found = Last ? M.chain(Last, &P, Seen) : std::nullopt;
    if (!Found || Seen.empty() || !M.contained(&P, Last, Seen))
      return std::nullopt;
    Reduction R{&P, Last, Found->E, Found->Reach, false, nullptr};
    if (R.Reach == 0)
      return std::nullopt;
    unsigned Digits = digits(P.getType());
    Wide Before = power(Digits - 1) / R.Reach;
    uint64_t Chunk;
    if (Before >= Z.Early)
      Chunk = floorPower(Before, Z.MaxChunk);
    else if (!Found->Falls)
      R.Post = true, Chunk = Z.PostChunk;
    else if (Before >= Z.MinChunk)
      Chunk = floorPower(Before, Z.MaxChunk);
    else
      return std::nullopt;
    // Prefer 32-bit lanes when they still allow a useful chunk.
    if (Wide Lanes = (power(31) - 1) / R.Reach; Lanes >= 1024)
      Chunk = std::min(Chunk, floorPower(Lanes, Z.MaxChunk));
    Out.Chunk = std::min(Out.Chunk, Chunk);
    Out.Sums.push_back(R);
  }
  if (Out.Sums.empty())
    return std::nullopt;
  return Out;
}

static bool version(Loop &L, Plan P, const Sizes &Z, ScalarEvolution &SE) {
  BasicBlock *Body = L.getHeader(), *Pre = L.getLoopPreheader(),
             *End = L.getUniqueExitBlock();
  Function *F = Body->getParent();
  LLVMContext &C = F->getContext();
  auto *I64 = Type::getInt64Ty(C);
  SCEVExpander Expand(SE, "exact");
  auto *Count = SE.getBackedgeTakenCount(&L);
  if (!Expand.isSafeToExpandAt(Count, Pre->getTerminator()))
    return false;
  auto *Last = Expand.expandCodeFor(Count, Count->getType(),
                                    Pre->getTerminator());
  Body->getTerminator()->setMetadata(Visited, MDNode::get(C, {}));

  auto block = [&](StringRef Name) {
    return BasicBlock::Create(C, Name, F, Body);
  };
  auto *Outer = block("exact.chunk"), *Ready = block("exact.ready");
  ValueToValueMapTy Map;
  auto *Inner = CloneBasicBlock(Body, Map, ".exact", F);
  Inner->moveBefore(Body);
  for (Instruction &I : *Inner)
    RemapInstruction(&I, Map, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
  auto *After = block("exact.after"), *Latch = block("exact.latch"),
       *Done = block("exact.done"), *Slow = block("exact.slow");

  // Entry: one frozen trip count, and exact integer starting values.
  Pre->getTerminator()->eraseFromParent();
  IRBuilder<> B(Pre);
  Last = B.CreateZExt(B.CreateFreeze(Last), I64);
  auto *N = B.CreateAdd(Last, B.getInt64(1));
  bool Long = any_of(P.Sums, [&](const Reduction &R) {
    return Wide(P.Chunk) * R.Reach >= power(31);
  });
  uint64_t Trip = Long ? Z.LongTrip : Z.MinTrip;
  Value *Enter = B.CreateICmpULT(B.CreateSub(Last, B.getInt64(Trip - 1)),
                                 B.getInt64(uint64_t(1) << 62));
  for (auto &R : P.Sums) {
    auto *T = R.Phi->getType();
    Value *V = R.Phi->getIncomingValueForBlock(Pre);
    if (auto *K = dyn_cast<ConstantFP>(V); K && K->isExactlyValue(0.0)) {
      R.Start = B.getInt64(0);
      continue;
    }
    // Saturation gives a defined word for NaN. Comparing encodings refuses
    // fractions, infinities, NaN and negative zero.
    V = B.CreateFreeze(V);
    R.Start = B.CreateIntrinsic(Intrinsic::fptosi_sat, {I64, T}, {V});
    auto *Bits = B.getIntNTy(T->getPrimitiveSizeInBits());
    auto *Same = B.CreateICmpEQ(
        B.CreateBitCast(B.CreateSIToFP(R.Start, T), Bits),
        B.CreateBitCast(V, Bits));
    auto *Bound = B.getInt64(uint64_t(1) << digits(T));
    auto *Small = B.CreateICmpULE(B.CreateAdd(R.Start, Bound),
                                  B.CreateShl(Bound, 1));
    Enter = B.CreateAnd(Enter, B.CreateAnd(Same, Small));
  }
  B.CreateCondBr(Enter, Outer, Slow);

  // Chunk header. Every header phi carries its state between chunks.
  B.SetInsertPoint(Outer);
  auto *Base = B.CreatePHI(I64, 2, "exact.base");
  Base->addIncoming(B.getInt64(0), Pre);
  SmallVector<PHINode *, 4> Totals;
  DenseMap<PHINode *, PHINode *> State;
  DenseMap<PHINode *, unsigned> Which;
  for (auto [I, R] : enumerate(P.Sums)) {
    auto *S = B.CreatePHI(I64, 2, "exact.sum");
    S->addIncoming(R.Start, Pre);
    Totals.push_back(S);
    Which[R.Phi] = I;
  }
  for (PHINode &Phi : Body->phis())
    if (!Which.count(&Phi)) {
      auto *S = B.CreatePHI(Phi.getType(), 2, Phi.getName() + ".chunk");
      S->addIncoming(Phi.getIncomingValueForBlock(Pre), Pre);
      State[&Phi] = S;
    }
  auto *Size = B.CreateBinaryIntrinsic(Intrinsic::umin, B.CreateSub(N, Base),
                                       B.getInt64(P.Chunk));
  Value *Admit = B.getTrue();
  for (auto [S, R] : zip(Totals, P.Sums))
    if (!R.Post) {
      uint64_t Limit = uint64_t(power(digits(R.Phi->getType())) -
                                Wide(P.Chunk) * R.Reach);
      Admit = B.CreateAnd(Admit,
                          B.CreateICmpULE(B.CreateAdd(S, B.getInt64(Limit)),
                                          B.getInt64(2 * Limit)));
    }
  SmallVector<Value *, 4> Resume;
  for (auto [S, R] : zip(Totals, P.Sums))
    Resume.push_back(B.CreateSIToFP(S, R.Phi->getType()));
  B.CreateCondBr(Admit, Ready, Slow);
  B.SetInsertPoint(Ready);
  B.CreateBr(Inner);

  // The clone. Integer accumulators replace the floating-point chain.
  B.SetInsertPoint(Inner, Inner->begin());
  auto *J = B.CreatePHI(I64, 2, "exact.index");
  J->addIncoming(B.getInt64(0), Ready);
  SmallVector<Value *, 4> Parts;
  SmallVector<PHINode *, 4> Accs;
  for (auto &R : P.Sums) {
    bool Narrow = Wide(P.Chunk) * R.Reach < power(31);
    auto *A = B.CreatePHI(Narrow ? B.getInt32Ty() : I64, 2, "exact.acc");
    A->addIncoming(Constant::getNullValue(A->getType()), Ready);
    Accs.push_back(A);
  }
  auto *End2 = Inner->getTerminator();
  B.SetInsertPoint(End2);
  for (auto [A, R] : zip(Accs, P.Sums)) {
    bool Narrow = R.Term.Magnitude < power(31) && R.Reach < power(31);
    auto *T = Narrow ? B.getInt32Ty() : I64;
    auto *V = R.Term.Emit(B, Map, T);
    auto *Next = B.CreateAdd(A, B.CreateSExtOrTrunc(V, A->getType()));
    A->addIncoming(Next, Inner);
    Parts.push_back(Next);
  }
  auto *Then = B.CreateAdd(J, B.getInt64(1), "", true, true);
  J->addIncoming(Then, Inner);
  B.CreateCondBr(B.CreateICmpEQ(Then, Size), After, Inner);
  End2->eraseFromParent();
  for (PHINode &Phi : Body->phis()) {
    auto *Copy = cast<PHINode>(Map[&Phi]);
    if (Which.count(&Phi)) {
      Copy->replaceAllUsesWith(PoisonValue::get(Copy->getType()));
      Copy->eraseFromParent();
      Map.erase(&Phi);
      continue;
    }
    Copy->setIncomingBlock(Copy->getBasicBlockIndex(Pre), Ready);
    Copy->setIncomingValueForBlock(Ready, State[&Phi]);
    Copy->setIncomingBlock(Copy->getBasicBlockIndex(Body), Inner);
  }

  // Add the chunk. Freeze first, since the test must not branch on poison.
  B.SetInsertPoint(After);
  Admit = B.getTrue();
  SmallVector<Value *, 4> Sums;
  for (auto [S, V, R] : zip(Totals, Parts, P.Sums)) {
    auto *Sum = B.CreateAdd(S, B.CreateSExt(B.CreateFreeze(V), I64));
    if (R.Post)
      Admit = B.CreateAnd(
          Admit, B.CreateICmpSLE(
                     Sum, B.getInt64(uint64_t(1) << digits(R.Phi->getType()))));
    Sums.push_back(Sum);
  }
  B.CreateCondBr(Admit, Latch, Slow);
  B.SetInsertPoint(Latch);
  auto *Reached = B.CreateAdd(Base, Size);
  B.CreateCondBr(B.CreateICmpEQ(Reached, N), Done, Outer);
  Base->addIncoming(Reached, Latch);
  for (auto [S, V] : zip(Totals, Sums))
    S->addIncoming(V, Latch);
  for (auto [Phi, S] : State)
    S->addIncoming(mapped(Map, Phi->getIncomingValueForBlock(Body)), Latch);

  B.SetInsertPoint(Done);
  DenseMap<Value *, Value *> Results;
  for (auto [V, R] : zip(Sums, P.Sums))
    Results[R.Last] = B.CreateSIToFP(V, R.Phi->getType());
  B.CreateBr(End);
  for (PHINode &Phi : End->phis()) {
    Value *V = Phi.getIncomingValueForBlock(Body);
    auto It = Results.find(V);
    Phi.addIncoming(It == Results.end() ? mapped(Map, V) : It->second, Done);
  }

  // The original loop, entered at its start or at a refused chunk.
  B.SetInsertPoint(Slow);
  for (PHINode &Phi : Body->phis()) {
    auto *S = B.CreatePHI(Phi.getType(), 3);
    S->addIncoming(Phi.getIncomingValueForBlock(Pre), Pre);
    auto It = Which.find(&Phi);
    Value *V = It == Which.end() ? State[&Phi] : Resume[It->second];
    S->addIncoming(V, Outer);
    S->addIncoming(V, After);
    int I = Phi.getBasicBlockIndex(Pre);
    Phi.setIncomingBlock(I, Slow);
    Phi.setIncomingValue(I, S);
  }
  B.CreateBr(Body);

  // The cloned floating-point chain has no users left.
  bool Again = true;
  while (Again) {
    Again = false;
    for (Instruction &I : make_early_inc_range(reverse(*Inner)))
      if (isInstructionTriviallyDead(&I))
        I.eraseFromParent(), Again = true;
  }
  return true;
}

struct ExactReduce : OptionalPassInfoMixin<ExactReduce> {
  const Sizes &Z;
  explicit ExactReduce(const Sizes &Z = Usual) : Z(Z) {}

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &AM) {
    if (!target(F))
      return PreservedAnalyses::all();
    bool Changed = false, Again = true;
    while (Again) {
      Again = false;
      auto &LI = AM.getResult<LoopAnalysis>(F);
      auto &SE = AM.getResult<ScalarEvolutionAnalysis>(F);
      auto &AC = AM.getResult<AssumptionAnalysis>(F);
      auto &DT = AM.getResult<DominatorTreeAnalysis>(F);
      for (Loop *L : LI.getLoopsInPreorder())
        if (auto P = inspect(*L, Z, SE, AC, DT); P && version(*L, *P, Z, SE)) {
          Again = Changed = true;
          break;
        }
      if (Again)
        AM.invalidate(F, PreservedAnalyses::none());
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfExactReduce", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &PM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  bool Test = Name == "as-if-exact-reduce-small";
                  if (!Test && Name != "as-if-exact-reduce")
                    return false;
                  PM.addPass(ExactReduce(Test ? Small : Usual));
                  return true;
                });
            PB.registerVectorizerStartEPCallback(
                [](FunctionPassManager &PM, OptimizationLevel L) {
                  if (L == OptimizationLevel::O3 ||
                      L == OptimizationLevel::O2) {
                    PM.addPass(LoopSimplifyPass());
                    PM.addPass(LCSSAPass());
                    PM.addPass(ExactReduce());
                  }
                });
          }};
}
