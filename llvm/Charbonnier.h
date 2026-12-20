#pragma once
// 28th LLVM 23 Optimization Pass: `as-if-charbonnier`
//
// Eliminates IEEE-754 ordered/unordered comparisons against constant thresholds for:
//   - `as_if_rsqrt1pf_cr(x)`  = 1/sqrt(1+x)  (non-increasing on [-1, +Inf], NaN on x < -1)
//   - `as_if_sqrt1pm1f_cr(x)` = sqrt(1+x)-1  (non-decreasing on [-1, +Inf], NaN on x < -1)
//   - `as_if_hypot1f_cr(x)`   = sqrt(1+x^2)  (even, non-decreasing on [0, +Inf], range [1, +Inf])
//
// Grounded in `AsIf/Optimizations/CharbonnierCompare.lean` (`shifted_domain_antitone_gt_iff`,
// `shifted_domain_mono_lt_iff`, `shifted_below_neg_one_nan_refutation`,
// `even_monotone_{lt,gt}_iff`, `range_floor_lt_false`).
// Strictly refuses fast-math flags and errno-observable calls.

#include "MathContract.h"
#include "../kernels/x86_64/math_core_cr.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/PassManager.h"
#include <cmath>
#include <cstdint>
#include <cstring>

namespace asif {

struct CharbonnierPass : llvm::PassInfoMixin<CharbonnierPass> {
  enum class Kind { None, Rsqrt1p, Sqrt1pm1, Hypot1 };

  static Kind classify(const llvm::CallInst *CI) {
    if (!CI || CI->arg_size() != 1)
      return Kind::None;
    if (!CI->getType()->isFloatTy() || !CI->getArgOperand(0)->getType()->isFloatTy())
      return Kind::None;
    if (CI->isNoBuiltin())
      return Kind::None;
    if (!CI->doesNotAccessMemory())
      return Kind::None;
    auto *F = asif::mathFunction(CI);
    if (!F)
      return Kind::None;
    llvm::StringRef N = F->getName();
    if (N == "as_if_rsqrt1pf_cr" || N == "rsqrt1pf")
      return Kind::Rsqrt1p;
    if (N == "as_if_sqrt1pm1f_cr" || N == "sqrt1pm1f")
      return Kind::Sqrt1pm1;
    if (N == "as_if_hypot1f_cr" || N == "hypot1f")
      return Kind::Hypot1;
    return Kind::None;
  }

  static float u2f(uint32_t u) {
    float f;
    std::memcpy(&f, &u, 4);
    return f;
  }

  // Ordered rank bijection for [-1.0f, +Inf]:
  //   r in [0, 0x3f800000)         -> u = 0xbf800000u - r   (negative in [-1.0f, -min_sub])
  //   r == 0x3f800000              -> u = 0x00000000u       (+0.0f; -0.0f compares equal!)
  //   r in (0x3f800000, 0xbf000000]-> u = r - 0x3f800000u   (positive up to +Inf)
  static constexpr uint32_t SHIFT_RMAX = 0xbf000000u;
  static constexpr uint32_t POS_RMAX   = 0x7f800000u;

  static float rank2f(Kind K, uint32_t r) {
    if (K == Kind::Hypot1)
      return u2f(r);
    if (r < 0x3f800000u)
      return u2f(0xbf800000u - r);
    return u2f(r - 0x3f800000u);
  }

  static uint32_t rmaxOf(Kind K) {
    return (K == Kind::Hypot1) ? POS_RMAX : SHIFT_RMAX;
  }

  static float evalRank(Kind K, uint32_t r) {
    float x = rank2f(K, r);
    switch (K) {
    case Kind::Rsqrt1p:  return as_if_rsqrt1pf_cr(x);
    case Kind::Sqrt1pm1: return as_if_sqrt1pm1f_cr(x);
    case Kind::Hypot1:   return as_if_hypot1f_cr(x);
    default:             return 0.0f;
    }
  }

  // Non-decreasing (Sqrt1pm1, Hypot1)
  static uint32_t firstGE(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) >= c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstGT(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) > c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  // Non-increasing (Rsqrt1p)
  static uint32_t firstLE(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) <= c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstLT(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) < c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }

  static llvm::Value *emitInterval(llvm::IRBuilder<> &B, Kind K, llvm::Value *V,
                                   uint32_t lo, uint32_t hi) {
    auto *FTy = V->getType();
    uint32_t rmax = rmaxOf(K);
    bool isEven = (K == Kind::Hypot1);
    if (lo > hi)
      return B.getFalse();
    if (lo == 0u && hi == rmax)
      return isEven ? B.CreateFCmpORD(V, V)
                    : B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, -1.0));
    if (lo == 0u) {
      llvm::Value *cHi = B.CreateFCmpOLE(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, hi)));
      return isEven ? cHi : B.CreateAnd(B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, -1.0)), cHi);
    }
    if (hi == rmax)
      return B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, lo)));
    if (lo == hi)
      return B.CreateFCmpOEQ(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, lo)));
    return B.CreateAnd(B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, lo))),
                       B.CreateFCmpOLE(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, hi))));
  }

  llvm::PreservedAnalyses run(llvm::Function &F, llvm::FunctionAnalysisManager &) {
    bool Changed = false;
    llvm::SmallVector<llvm::FCmpInst *, 8> Work;
    for (auto &BB : F)
      for (auto &I : BB)
        if (auto *FC = llvm::dyn_cast<llvm::FCmpInst>(&I))
          Work.push_back(FC);

    for (auto *FC : Work) {
      if (FC->hasNoNaNs() || FC->hasNoInfs() || FC->hasNoSignedZeros() ||
          FC->hasAllowReassoc() || FC->hasAllowReciprocal() || FC->hasApproxFunc())
        continue;
      auto Pred = FC->getPredicate();
      llvm::Value *Op0 = FC->getOperand(0), *Op1 = FC->getOperand(1);
      auto *CI = llvm::dyn_cast<llvm::CallInst>(Op0);
      auto *CFP = llvm::dyn_cast<llvm::ConstantFP>(Op1);
      if (!CI || !CFP) {
        CI = llvm::dyn_cast<llvm::CallInst>(Op1);
        CFP = llvm::dyn_cast<llvm::ConstantFP>(Op0);
        if (!CI || !CFP)
          continue;
        Pred = llvm::FCmpInst::getSwappedPredicate(Pred);
      }
      Kind K = classify(CI);
      if (K == Kind::None)
        continue;
      if (CI->getFastMathFlags().any())
        continue;
      llvm::APFloat APV = CFP->getValueAPF();
      if (APV.isNaN())
        continue;
      float C = APV.convertToFloat();
      llvm::Value *X = CI->getArgOperand(0);
      llvm::IRBuilder<> B(FC);
      X = asif::stableInput(B, X);

      bool isUnord = llvm::FCmpInst::isUnordered(Pred);
      auto OrdPred = isUnord ? llvm::FCmpInst::getInversePredicate(Pred) : Pred;
      auto buildOrdered = [&](llvm::CmpInst::Predicate P) -> llvm::Value * {
        bool isEven = (K == Kind::Hypot1);
        uint32_t rmax = rmaxOf(K);
        llvm::Value *V = X;
        if (isEven) {
          auto *AbsFn = llvm::Intrinsic::getOrInsertDeclaration(
              F.getParent(), llvm::Intrinsic::fabs, {X->getType()});
          V = B.CreateCall(AbsFn, {X});
        }
        if (P == llvm::FCmpInst::FCMP_ORD)
          return isEven ? B.CreateFCmpORD(X, X)
                        : B.CreateFCmpOGE(X, llvm::ConstantFP::get(X->getType(), -1.0));
        if (P == llvm::FCmpInst::FCMP_FALSE)
          return B.getFalse();
        if (P == llvm::FCmpInst::FCMP_ONE) {
          uint32_t eqLo = 1u, eqHi = 0u;
          if (K == Kind::Rsqrt1p) {
            uint32_t a = firstLE(K, C), b = firstLT(K, C);
            if (a < b) { eqLo = a; eqHi = b - 1u; }
          } else {
            uint32_t a = firstGE(K, C), b = firstGT(K, C);
            if (a < b) { eqLo = a; eqHi = b - 1u; }
          }
          llvm::Value *inDom = isEven ? B.CreateFCmpORD(X, X)
                                      : B.CreateFCmpOGE(X, llvm::ConstantFP::get(X->getType(), -1.0));
          llvm::Value *isEq = emitInterval(B, K, V, eqLo, eqHi);
          return B.CreateAnd(inDom, B.CreateNot(isEq));
        }
        uint32_t lo = 1u, hi = 0u;
        if (K == Kind::Rsqrt1p) {
          uint32_t fLE = firstLE(K, C), fLT = firstLT(K, C);
          if (P == llvm::FCmpInst::FCMP_OGT)      { if (fLE > 0u) { lo = 0u; hi = fLE - 1u; } }
          else if (P == llvm::FCmpInst::FCMP_OGE) { if (fLT > 0u) { lo = 0u; hi = fLT - 1u; } }
          else if (P == llvm::FCmpInst::FCMP_OLE) { lo = fLE; hi = rmax; }
          else if (P == llvm::FCmpInst::FCMP_OLT) { lo = fLT; hi = rmax; }
          else if (P == llvm::FCmpInst::FCMP_OEQ) { if (fLE < fLT) { lo = fLE; hi = fLT - 1u; } }
          else return nullptr;
        } else {
          uint32_t fGE = firstGE(K, C), fGT = firstGT(K, C);
          if (P == llvm::FCmpInst::FCMP_OLT)      { if (fGE > 0u) { lo = 0u; hi = fGE - 1u; } }
          else if (P == llvm::FCmpInst::FCMP_OLE) { if (fGT > 0u) { lo = 0u; hi = fGT - 1u; } }
          else if (P == llvm::FCmpInst::FCMP_OGE) { lo = fGE; hi = rmax; }
          else if (P == llvm::FCmpInst::FCMP_OGT) { lo = fGT; hi = rmax; }
          else if (P == llvm::FCmpInst::FCMP_OEQ) { if (fGE < fGT) { lo = fGE; hi = fGT - 1u; } }
          else return nullptr;
        }
        return emitInterval(B, K, V, lo, hi);
      };

      llvm::Value *Res = buildOrdered(OrdPred);
      if (!Res)
        continue;
      if (isUnord)
        Res = B.CreateNot(Res);
      FC->replaceAllUsesWith(Res);
      FC->eraseFromParent();
      if (CI->use_empty())
        CI->eraseFromParent();
      Changed = true;
    }
    return Changed ? llvm::PreservedAnalyses::none() : llvm::PreservedAnalyses::all();
  }
};

} // namespace asif
