// Exact preimages of comparisons in ordinary (unconstrained) LLVM IR.
// See docs/root.md and docs/chains.md for the numerical rules and scope.
#include "Acosh.h"
#include "ActGate.h"
#include "AsinAcos.h"
#include "AsinhAtanh.h"
#include "Atan.h"
#include "BFOne.h"
#include "Cbrt.h"
#include "Chain.h"
#include "Divide.h"
#include "Erfc.h"
#include "ErfInv.h"
#include "ExpLog.h"
#include "Exp10Log10.h"
#include "Exp10m1Log10p1.h"
#include "Exp2m1Log2p1.h"
#include "Expm1Log1p.h"
#include "Hypot.h"
#include "InvTrigPi.h"
#include "NormCdf.h"
#include "Odd.h"
#include "Rcbrt.h"
#include "ReciprocalCycle.h"
#include "Lgamma.h"
#include "BesselI.h"
#include "BesselK.h"
#include "Logit.h"
#include "Trigamma.h"
#include "UpInverse.h"
#include "LambertW.h"
#include "ExpInt.h"
#include "Gaussian.h"
#include "Charbonnier.h"
#include "Cardinal.h"
#include "Prob.h"
#include "Dist.h"
#include "Century.h"
#include "Rsqrt.h"
#include "Sigmoid.h"
#include "SinhCosh.h"
#include "Softplus.h"
#include "TanhErf.h"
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

static Cuts rootCuts(APFloat Y) {
  assert(!Y.isNaN());
  if (Y.isZero())
    return {std::nullopt, APFloat::getZero(Y.getSemantics())};
  if (Y.isNegative())
    return {};
  APFloat Prev = Y;
  Prev.next(/*nextDown=*/true);
  return {asif::rootCut(Prev), asif::rootCut(Y)};
}

static Constant *truth(Type *Ty, bool V) {
  return V ? Constant::getAllOnesValue(Ty) : Constant::getNullValue(Ty);
}

// Emit ordinary IR comparisons. In particular, `!(X <= bound)` and
// `X > bound` behave differently for unordered X.
static Value *emit(IRBuilder<> &B, Value *X, Pred P, const Cuts &C,
                   bool NonnegativeDomain, const Edge &Invalid = {},
                   bool Antitone = false) {
  Type *T = X->getType();
  Type *R = T->getWithNewType(B.getInt1Ty());
  // The original had one use of X. Multiple independent choices of an
  // undef operand could violate the interval test. Share one choice.
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  Value *Valid = nullptr;
  auto valid = [&]() -> Value * {
    if (!Valid) {
      if (Invalid)
        Valid = B.CreateFCmpOGT(X, ConstantFP::get(T, *Invalid), "asif.valid");
      else
        Valid = B.CreateFCmp(NonnegativeDomain ? FCmpInst::FCMP_OGE
                                               : FCmpInst::FCMP_ORD,
                             X, ConstantFP::getZero(T), "asif.valid");
    }
    return Valid;
  };
  auto le = [&](const Edge &K) -> Value * {
    if (!K || (Invalid && *Invalid == *K))
      return truth(R, false);
    if (K->isInfinity() && !K->isNegative())
      return valid();
    if (Antitone) {
      APFloat NegK = *K;
      NegK.changeSign();
      return B.CreateFCmpOGE(X, ConstantFP::get(T, NegK), "asif.ge");
    }
    Value *Below = B.CreateFCmpOLE(X, ConstantFP::get(T, *K), "asif.le");
    return NonnegativeDomain || Invalid ? B.CreateAnd(valid(), Below) : Below;
  };
  auto gt = [&](const Edge &K) -> Value * {
    if (!K)
      return valid();
    if (K->isInfinity() && !K->isNegative())
      return truth(R, false);
    if (Antitone) {
      APFloat NegK = *K;
      NegK.changeSign();
      return B.CreateFCmpOLT(X, ConstantFP::get(T, NegK), "asif.lt");
    }
    // A nonempty cut includes the entire invalid prefix. The strict
    // comparison by itself also excludes unordered inputs.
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

// An explicit opt-in. This can be a throughput win on a target with
// fast FMA, and a regression on a serial dependency chain or without FMA.
// RootFMA.filter_correct models a defined lane of these operations.
static Value *dynamicRoot(IRBuilder<> &B, Value *X, Value *Y, Pred P) {
  Type *T = X->getType();
  Type *Element = T->getScalarType();
  if (!(Element->isFloatTy() || Element->isDoubleTy()))
    return nullptr;
  bool Invert = FCmpInst::isUnordered(P);
  if (Invert)
    P = FCmpInst::getInversePredicate(P);
  if (P != FCmpInst::FCMP_OLT && P != FCmpInst::FCMP_OGT &&
      P != FCmpInst::FCMP_OLE && P != FCmpInst::FCMP_OGE)
    return nullptr;
  bool GT = P == FCmpInst::FCMP_OGT || P == FCmpInst::FCMP_OLE;
  bool Inclusive = P == FCmpInst::FCMP_OLE || P == FCmpInst::FCMP_OGE;
  if (!isGuaranteedNotToBeUndefOrPoison(X))
    X = B.CreateFreeze(X, "asif.x");
  if (!isGuaranteedNotToBeUndefOrPoison(Y))
    Y = B.CreateFreeze(Y, "asif.y");
  unsigned W = Element->getScalarSizeInBits();
  Type *I = T->getWithNewType(B.getIntNTy(W));
  auto word = [&](const APInt &V) { return ConstantInt::get(I, V); };
  APInt Inf = APFloat::getInf(Element->getFltSemantics()).bitcastToAPInt();
  Constant *Zero = ConstantFP::getZero(T);
  Value *Bits = B.CreateBitCast(Y, I);
  Value *Adjacent;
  if (GT) {
    Value *Next = B.CreateAdd(Bits, ConstantInt::get(I, 1));
    Adjacent = B.CreateBinaryIntrinsic(Intrinsic::umin, Next, word(Inf - 1));
  } else {
    Value *Clamp = B.CreateBinaryIntrinsic(Intrinsic::smax, Bits,
                                           ConstantInt::get(I, 0));
    Adjacent = B.CreateSub(Clamp, ConstantInt::get(I, 1));
  }
  // At x=+0,y=-0 the upper product is -0. Subtraction from +0
  // guarantees that exact cancellation will give a positive zero.
  Value *C = GT ? B.CreateFSub(Zero, X) : B.CreateFNeg(X);
  Value *D = B.CreateFMA(B.CreateBitCast(Adjacent, T), Y, C, {}, "asif.d");
  Value *R = B.CreateBitCast(D, I);
  if (GT)
    R = B.CreateAdd(R, word(APInt::getSignMask(W)));
  Value *Test = B.CreateICmpULE(R, word(Inf), "asif.sign");
  Value *Valid = B.CreateFCmpOGE(X, Zero, "asif.valid");
  Value *Result = B.CreateAnd(Valid, Test);
  if (Inclusive) {
    Value *Ordered = B.CreateAnd(Valid, B.CreateFCmpORD(Y, Zero));
    Result = B.CreateAnd(Ordered, B.CreateNot(Result));
  }
  return Invert ? B.CreateNot(Result) : Result;
}

static IntrinsicInst *singleRoot(Value *V) {
  auto *S = dyn_cast<IntrinsicInst>(V);
  if (!S || S->getIntrinsicID() != Intrinsic::sqrt || !S->hasOneUse() ||
      S->hasOperandBundles() || S->isMustTailCall() ||
      S->hasFnAttr(Attribute::StrictFP) || S->getFastMathFlags().any() ||
      S->getMetadata(LLVMContext::MD_fpmath))
    return nullptr;
  return S;
}

static bool foldChain(FCmpInst &Cmp) {
  Pred P = Cmp.getPredicate();
  Value *Head = Cmp.getOperand(0);
  auto *Y = dyn_cast<ConstantFP>(Cmp.getOperand(1));
  if (!Y) {
    Y = dyn_cast<ConstantFP>(Head);
    if (!Y)
      return false;
    Head = Cmp.getOperand(1);
    P = FCmpInst::getSwappedPredicate(P);
  }
  const APFloat &Threshold = Y->getValueAPF();
  asif::Domain D(Threshold);
  uint64_t Invalid = 0, Inclusive = D.key(Threshold);
  uint64_t Strict = Inclusive ? Inclusive - 1 : 0;
  Value *X = Head;
  // Only consume a bounded suffix of single-use instructions. The
  // remaining X can still be an arbitrary shared expression.
  for (unsigned Depth = 0; Depth < 32; ++Depth) {
    auto S = asif::Step::match(X);
    if (!S)
      break;
    Invalid = D.pull(*S, Invalid);
    Strict = D.pull(*S, Strict);
    Inclusive = D.pull(*S, Inclusive);
    X = S->Input;
  }
  if (X == Head || asif::bf16Freeze(X))
    return false;
  IRBuilder<> B(&Cmp);
  Value *Result = Y->isNaN()
                      ? truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0)
                      : emit(B, X, P, {D.edge(Strict), D.edge(Inclusive)},
                             /*NonnegativeDomain=*/false, D.edge(Invalid));
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(Head);
  return true;
}

enum class Strategy {
  Root,
  FMA,
  Chain,
  Divide,
  DivideFMA,
  DivideBits,
  Difference,
  Hypot,
  Cbrt,
  ExpLog,
  ActGate,
  Rsqrt,
  Sigmoid,
  Atan,
  AsinAcos,
  SinhCosh,
  TanhErf
};

static bool foldActGate(FCmpInst &Cmp) {
  Pred P = Cmp.getPredicate();
  auto M = asif::matchActGate(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!M) {
    M = asif::matchActGate(Other);
    if (!M)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto MaybeY = asif::actgate_detail::getConstantFP(Other);
  if (!MaybeY)
    return false;
  if (M->Kind == asif::ActGateKind::SiLU) {
    // SiLU(x) = x / (1 + exp(-x)) is strictly monotone on [0, +Inf], <= 0 on (-Inf, 0],
    // and NaN at x = -Inf (AsIf.ActivationGate.silu_neg_inf_is_nan).
    // Thus for strictly positive finite c > 0, ONLY upper-tail predicates OGT/OGE/ULE/ULT
    // preserve exact IEEE-754 semantics across ALL inputs (including x = -Inf & NaN)!
    if (MaybeY->isNaN() || MaybeY->isInfinity() || MaybeY->isZero() ||
        MaybeY->isNegative())
      return false;
    if (P != FCmpInst::FCMP_OGT && P != FCmpInst::FCMP_OGE &&
        P != FCmpInst::FCMP_ULE && P != FCmpInst::FCMP_ULT)
      return false;
    auto MaybeCuts = asif::actGateCuts(M->Kind, *MaybeY);
    if (!MaybeCuts)
      return false;
    std::optional<APFloat> Cut =
        (P == FCmpInst::FCMP_OGT || P == FCmpInst::FCMP_ULE) ? MaybeCuts->second
                                                             : MaybeCuts->first;
    if (!Cut || Cut->isInfinity())
      return false;
    Pred OutP = (P == FCmpInst::FCMP_OGT || P == FCmpInst::FCMP_OGE)
                    ? FCmpInst::FCMP_OGT
                    : FCmpInst::FCMP_ULE;
    IRBuilder<> B(&Cmp);
    Constant *CutC = ConstantFP::get(M->Input->getType(), *Cut);
    Value *Result = B.CreateFCmp(OutP, M->Input, CutC);
    Cmp.replaceAllUsesWith(Result);
    Cmp.eraseFromParent();
    RecursivelyDeleteTriviallyDeadInstructions(M->Root);
    return true;
  }
  IRBuilder<> B(&Cmp);
  Value *Result;
  if (MaybeY->isNaN()) {
    Result = truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0);
  } else {
    auto MaybeCuts = asif::actGateCuts(M->Kind, *MaybeY);
    if (!MaybeCuts)
      return false;
    Result = emit(B, M->Input, P, {MaybeCuts->first, MaybeCuts->second},
                  /*NonnegativeDomain=*/false, /*Invalid=*/{}, M->Antitone);
  }
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(M->Root);
  return true;
}

static bool foldExpLog(FCmpInst &Cmp) {
  Pred P = Cmp.getPredicate();
  auto [CI, Kind] = asif::matchExpLogCall(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!CI) {
    std::tie(CI, Kind) = asif::matchExpLogCall(Other);
    if (!CI)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *Y = dyn_cast<ConstantFP>(Other);
  if (!Y)
    return false;
  IRBuilder<> B(&Cmp);
  Value *X = CI->getArgOperand(0);
  bool NonnegDom = (Kind == asif::ExpLogKind::Log || Kind == asif::ExpLogKind::Log2);
  Value *Result;
  if (Y->isNaN()) {
    Result = truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0);
  } else {
    auto MaybeCuts = asif::expLogCuts(Kind, Y->getValueAPF());
    if (!MaybeCuts)
      return false;
    Result = emit(B, X, P, {MaybeCuts->first, MaybeCuts->second}, NonnegDom);
  }
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(CI);
  return true;
}

static bool foldCbrt(FCmpInst &Cmp) {
  Pred P = Cmp.getPredicate();
  CallInst *CI = asif::matchCbrtCall(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!CI) {
    CI = asif::matchCbrtCall(Other);
    if (!CI)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  auto *Y = dyn_cast<ConstantFP>(Other);
  if (!Y)
    return false;
  IRBuilder<> B(&Cmp);
  Value *X = CI->getArgOperand(0);
  Value *Result;
  if (Y->isNaN()) {
    Result = truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0);
  } else {
    auto [Strict, Inclusive] = asif::cbrtCuts(Y->getValueAPF());
    Result = emit(B, X, P, {Strict, Inclusive}, /*NonnegativeDomain=*/false);
  }
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(CI);
  return true;
}

static bool fold(FCmpInst &Cmp, Strategy Kind) {
  Type *Shape = Cmp.getOperand(0)->getType();
  if (Cmp.getFunction()->hasFnAttribute(Attribute::StrictFP) ||
      isa<ScalableVectorType>(Shape))
    return false;
  Type *T = Shape->getScalarType();
  if (!(T->isFloatTy() || T->isDoubleTy() || T->isHalfTy() || T->isBFloatTy()) ||
      Cmp.getFunction()->getDenormalMode(T->getFltSemantics()) !=
          DenormalMode::getIEEE() ||
      // A backend can legalize narrow values through binary32 even if
      // no float instruction appears in the pass's output.
      ((T->isHalfTy() || T->isBFloatTy()) &&
       Cmp.getFunction()->getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE()) ||
      Cmp.getFastMathFlags().any())
    return false;
  if (Kind == Strategy::Chain)
    return foldChain(Cmp);
  if (Kind == Strategy::Divide)
    return asif::foldDivide(Cmp, asif::DivisionMethod::Widen);
  if (Kind == Strategy::DivideFMA)
    return asif::foldDivide(Cmp, asif::DivisionMethod::Residual);
  if (Kind == Strategy::DivideBits)
    return asif::foldDivide(Cmp, asif::DivisionMethod::Bits);
  if (Kind == Strategy::Difference)
    return asif::foldDivide(Cmp, asif::DivisionMethod::Difference);
  if (Kind == Strategy::Hypot)
    return asif::foldHypot(Cmp);
  if (Kind == Strategy::Cbrt)
    return foldCbrt(Cmp);
  if (Kind == Strategy::ExpLog)
    return foldExpLog(Cmp);
  if (Kind == Strategy::ActGate)
    return foldActGate(Cmp);
  if (Kind == Strategy::Rsqrt)
    return asif::foldRsqrt(Cmp);
  if (Kind == Strategy::Sigmoid)
    return asif::foldSigmoid(Cmp);
  if (Kind == Strategy::Atan)
    return asif::foldAtan(Cmp);
  if (Kind == Strategy::AsinAcos)
    return asif::foldAsinAcos(Cmp);
  if (Kind == Strategy::SinhCosh)
    return asif::foldSinhCosh(Cmp);
  if (Kind == Strategy::TanhErf)
    return asif::foldTanhErf(Cmp);
  Pred P = Cmp.getPredicate();
  auto *S = singleRoot(Cmp.getOperand(0));
  Value *Other = Cmp.getOperand(1);
  if (!S) {
    S = singleRoot(Other);
    if (!S)
      return false;
    Other = Cmp.getOperand(0);
    P = FCmpInst::getSwappedPredicate(P);
  }
  IRBuilder<> B(&Cmp);
  Value *X = S->getArgOperand(0);
  if (asif::bf16Freeze(X))
    return false;
  Value *Result = nullptr;
  if (auto *Y = dyn_cast<ConstantFP>(Other))
    Result = Y->isNaN() ? truth(Cmp.getType(), (P & FCmpInst::FCMP_UNO) != 0)
                        : emit(B, X, P, rootCuts(Y->getValueAPF()),
                               /*NonnegativeDomain=*/true);
  else if (Kind == Strategy::FMA)
    Result = dynamicRoot(B, X, Other, P);
  if (!Result)
    return false;
  Cmp.replaceAllUsesWith(Result);
  Cmp.eraseFromParent();
  RecursivelyDeleteTriviallyDeadInstructions(S);
  return true;
}

struct AsIfPass : OptionalPassInfoMixin<AsIfPass> {
  explicit AsIfPass(Strategy Kind) : Kind(Kind) {}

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
        Changed |= fold(*Cmp, Kind);
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }

private:
  Strategy Kind;
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "as-if", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &FPM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name == "as-if")
                    FPM.addPass(AsIfPass(Strategy::Root));
                  else if (Name == "as-if-fma")
                    FPM.addPass(AsIfPass(Strategy::FMA));
                  else if (Name == "as-if-cuts")
                    FPM.addPass(AsIfPass(Strategy::Chain));
                  else if (Name == "as-if-up-inverse")
                    FPM.addPass(asif::UpInversePass());
                  else if (Name == "as-if-odd")
                    FPM.addPass(asif::OddPass());
                  else if (Name == "as-if-bfone")
                    FPM.addPass(asif::BFOnePass());
                  else if (Name == "as-if-bfpack")
                    FPM.addPass(asif::BFOnePass(true));
                  else if (Name == "as-if-divide")
                    FPM.addPass(AsIfPass(Strategy::Divide));
                  else if (Name == "as-if-reciprocal-cycle")
                    FPM.addPass(asif::ReciprocalCyclePass());
                  else if (Name == "as-if-divide-fma")
                    FPM.addPass(AsIfPass(Strategy::DivideFMA));
                  else if (Name == "as-if-divide-bits")
                    FPM.addPass(AsIfPass(Strategy::DivideBits));
                  else if (Name == "as-if-divide-difference")
                    FPM.addPass(AsIfPass(Strategy::Difference));
                  else if (Name == "as-if-hypot")
                    FPM.addPass(AsIfPass(Strategy::Hypot));
                  else if (Name == "as-if-cbrt")
                    FPM.addPass(AsIfPass(Strategy::Cbrt));
                  else if (Name == "as-if-explog")
                    FPM.addPass(AsIfPass(Strategy::ExpLog));
                  else if (Name == "as-if-actgate")
                    FPM.addPass(AsIfPass(Strategy::ActGate));
                  else if (Name == "as-if-rsqrt")
                    FPM.addPass(AsIfPass(Strategy::Rsqrt));
                  else if (Name == "as-if-sigmoid")
                    FPM.addPass(AsIfPass(Strategy::Sigmoid));
                  else if (Name == "as-if-atan")
                    FPM.addPass(AsIfPass(Strategy::Atan));
                  else if (Name == "as-if-asin-acos")
                    FPM.addPass(AsIfPass(Strategy::AsinAcos));
                  else if (Name == "as-if-sinh-cosh")
                    FPM.addPass(AsIfPass(Strategy::SinhCosh));
                  else if (Name == "as-if-asinh-atanh")
                    FPM.addPass(asif::AsinhAtanhPass());
                  else if (Name == "as-if-expm1-log1p")
                    FPM.addPass(asif::Expm1Log1pPass());
                  else if (Name == "as-if-exp2m1-log2p1")
                    FPM.addPass(asif::Exp2m1Log2p1Pass());
                  else if (Name == "as-if-exp10m1-log10p1")
                    FPM.addPass(asif::Exp10m1Log10p1Pass());
                  else if (Name == "as-if-inv-trigpi")
                    FPM.addPass(asif::InvTrigPiPass());
                  else if (Name == "as-if-softplus")
                    FPM.addPass(asif::SoftplusPass());
                  else if (Name == "as-if-normcdf")
                    FPM.addPass(asif::NormCdfPass());
                  else if (Name == "as-if-erfinv")
                    FPM.addPass(asif::ErfInvPass());
                  else if (Name == "as-if-rcbrt")
                    FPM.addPass(asif::RcbrtPass());
                  else if (Name == "as-if-lgamma")
                    FPM.addPass(asif::LgammaPass());
                  else if (Name == "as-if-bessel-i")
                    FPM.addPass(asif::BesselIPass());
                  else if (Name == "as-if-bessel-k")
                    FPM.addPass(asif::BesselKPass());
                  else if (Name == "as-if-logit")
                    FPM.addPass(asif::LogitPass());
                  else if (Name == "as-if-trigamma")
                    FPM.addPass(asif::TrigammaPass());
                  else if (Name == "as-if-lambertw")
                    FPM.addPass(asif::LambertWPass());
                  else if (Name == "as-if-expint")
                    FPM.addPass(asif::ExpIntPass());
                  else if (Name == "as-if-gaussian")
                    FPM.addPass(asif::GaussianPass());
                  else if (Name == "as-if-charbonnier")
                    FPM.addPass(asif::CharbonnierPass());
                  else if (Name == "as-if-cardinal")
                    FPM.addPass(asif::CardinalPass());
                  else if (Name == "as-if-prob")
                    FPM.addPass(asif::ProbPass());
                  else if (Name == "as-if-dist")
                    FPM.addPass(asif::DistPass());
                  else if (Name == "as-if-century")
                    FPM.addPass(asif::CenturyPass());
                  else if (Name == "as-if-exp10-log10")
                    FPM.addPass(asif::Exp10Log10Pass());
                  else if (Name == "as-if-acosh")
                    FPM.addPass(asif::AcoshPass());
                  else if (Name == "as-if-erfc")
                    FPM.addPass(asif::ErfcPass());
                  else if (Name == "as-if-tanh-erf")
                    FPM.addPass(AsIfPass(Strategy::TanhErf));
                  else
                    return false;
                  return true;
                });
          }};
}
