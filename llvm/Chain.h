// Invert one interchange-format operation at a time. The analysis uses
// APFloat; no host floating-point computation or change to the FP environment.
// See AsIf/Optimizations/ChainCheck.lean for the independent checker.
#ifndef AS_IF_CHAIN_H
#define AS_IF_CHAIN_H

#include "llvm/ADT/APFloat.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Operator.h"
#include <optional>

namespace asif {
using namespace llvm;

// Endpoints have to be handled before applying the product rule:
// infinity times the largest finite number is infinity in IEEE arithmetic.
inline APFloat rootCut(APFloat A) {
  if (A.isInfinity() || A.isLargest())
    return A;
  APFloat B = A;
  B.next(/*nextDown=*/false);
  A.multiply(B, APFloat::rmTowardNegative);
  return A;
}

enum class Op { Root, Add, Sub, Mul, Div, FMA };

struct Step {
  Op Kind;
  Value *Input;
  const APFloat *A = nullptr;
  const APFloat *B = nullptr;

  static std::optional<Step> match(Value *V) {
    auto *I = dyn_cast<Instruction>(V);
    if (!I || !I->hasOneUse() || !isa<FPMathOperator>(I) ||
        I->getFastMathFlags().any() || I->getMetadata(LLVMContext::MD_fpmath))
      return std::nullopt;
    Op K;
    const APFloat *Bias = nullptr;
    switch (I->getOpcode()) {
    case Instruction::FAdd: K = Op::Add; break;
    case Instruction::FSub: K = Op::Sub; break;
    case Instruction::FMul: K = Op::Mul; break;
    case Instruction::FDiv: K = Op::Div; break;
    case Instruction::Call: {
      auto *F = dyn_cast<IntrinsicInst>(I);
      if (!F || F->hasOperandBundles() || F->isMustTailCall() ||
          F->hasFnAttr(Attribute::StrictFP))
        return std::nullopt;
      if (F->getIntrinsicID() == Intrinsic::sqrt)
        return Step{Op::Root, F->getArgOperand(0)};
      if (F->getIntrinsicID() != Intrinsic::fma)
        return std::nullopt;
      auto *C = dyn_cast<ConstantFP>(F->getArgOperand(2));
      if (!C || !C->getValueAPF().isFinite())
        return std::nullopt;
      K = Op::FMA;
      Bias = &C->getValueAPF();
      break;
    }
    default: return std::nullopt;
    }
    Value *X = I->getOperand(0);
    auto *C = dyn_cast<ConstantFP>(I->getOperand(1));
    if (!C && K != Op::Sub && K != Op::Div) {
      C = dyn_cast<ConstantFP>(X);
      X = I->getOperand(1);
    }
    if (!C || !C->getValueAPF().isFinite())
      return std::nullopt;
    const APFloat &A = C->getValueAPF();
    if (K != Op::Add && K != Op::Sub && (A.isNegative() || A.isZero()))
      return std::nullopt;
    return Step{K, X, &A, Bias};
  }

  APFloat apply(APFloat X) const {
    constexpr auto RN = APFloat::rmNearestTiesToEven;
    switch (Kind) {
    case Op::Add: X.add(*A, RN); break;
    case Op::Sub: X.subtract(*A, RN); break;
    case Op::Mul: X.multiply(*A, RN); break;
    case Op::Div: X.divide(*A, RN); break;
    case Op::FMA: X.fusedMultiplyAdd(*A, *B, RN); break;
    case Op::Root: llvm_unreachable("root has a direct bound");
    }
    return X;
  }
};

// 0 is the unordered class. Keys 1..Top run from -inf to +inf, with
// both zero signs at Zero. Even for binary64, Top+1 fits in uint64_t.
class Domain {
  const fltSemantics &Sem;
  const unsigned Width;
  const uint64_t Sign, Zero, Top;
  static constexpr auto RD = APFloat::rmTowardNegative;

  APFloat decode(uint64_t K) const {
    assert(K && K <= Top);
    uint64_t Bits = K < Zero ? Sign + (Zero - K) : K - Zero;
    return APFloat(Sem, APInt(Width, Bits));
  }

  static APFloat wide(APFloat X) {
    bool Loses;
    X.convert(APFloat::IEEEquad(), RD, &Loses);
    assert(!Loses);
    return X;
  }

  // At an overflow boundary use the virtual successor of the largest
  // finite magnitude. Quad has room for these points and their midpoints.
  APFloat neighbor(uint64_t K) const {
    if (K != 1 && K != Top)
      return wide(decode(K));
    int E = APFloat::semanticsMaxExponent(Sem) + 1;
    return scalbn(APFloat::getOne(APFloat::IEEEquad(), K == 1), E, RD);
  }

  // Only a proposal. Ties can be excluded, and even a wider calculation
  // can lose information. Test the bracket in the original format.
  uint64_t propose(const Step &S, uint64_t K) const {
    APFloat M = neighbor(K);
    M.add(neighbor(K + 1), RD);
    M = scalbn(M, -1, RD);
    APFloat A = wide(*S.A);
    switch (S.Kind) {
    case Op::Add: M.subtract(A, RD); break;
    case Op::Sub: M.add(A, RD); break;
    case Op::Div: M.multiply(A, RD); break;
    case Op::FMA:
      M.subtract(wide(*S.B), RD);
      [[fallthrough]];
    case Op::Mul: M.divide(A, RD); break;
    case Op::Root: llvm_unreachable("root has a direct bound");
    }
    bool Loses;
    M.convert(Sem, RD, &Loses);
    return key(M);
  }

public:
  explicit Domain(const APFloat &Y)
      : Sem(Y.getSemantics()), Width(Y.bitcastToAPInt().getBitWidth()),
        Sign(uint64_t{1} << (Width - 1)),
        Zero(APFloat::getInf(Sem).bitcastToAPInt().getZExtValue() + 1),
        Top(2 * Zero - 1) {}

  uint64_t key(const APFloat &X) const {
    if (X.isNaN())
      return 0;
    uint64_t M = X.bitcastToAPInt().getZExtValue() & (Sign - 1);
    return X.isNegative() ? Zero - M : Zero + M;
  }

  std::optional<APFloat> edge(uint64_t K) const {
    if (!K)
      return std::nullopt;
    return decode(K);
  }

  uint64_t pull(const Step &S, uint64_t K) const {
    if (S.Kind == Op::Root)
      return K < Zero ? Zero - 1 : key(rootCut(decode(K)));
    if (!K || K == Top)
      return K;
    auto accepts = [&](uint64_t I) { return key(S.apply(decode(I))) <= K; };
    // All these affine steps preserve both infinities. Maintain
    // accepts(Lo) and !accepts(Hi) even if the proposal is far off.
    uint64_t Lo = 1, Hi = Top;
    uint64_t Guess = propose(S, K);
    if (Guess > Lo && Guess < Hi) {
      if (accepts(Guess)) {
        if (!accepts(Guess + 1))
          return Guess;
        Lo = Guess + 1;
      } else {
        if (accepts(Guess - 1))
          return Guess - 1;
        Hi = Guess - 1;
      }
    }
    while (Hi - Lo > 1) {
      uint64_t Mid = Lo + (Hi - Lo) / 2;
      if (accepts(Mid))
        Lo = Mid;
      else
        Hi = Mid;
    }
    return Lo;
  }
};
} // namespace asif
#endif
