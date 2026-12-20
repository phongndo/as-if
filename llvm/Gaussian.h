#pragma once
// 27th LLVM 23 Optimization Pass: `as-if-gaussian`
//
// Eliminates IEEE-754 ordered/unordered comparisons against constant thresholds for:
//   - `as_if_invsoftplusf_cr(x)` = ln(e^x - 1)   (non-decreasing on [0, +Inf], NaN on x < 0)
//   - `as_if_exp_neg_sqf_cr(x)`  = exp(-x^2)     (even, non-increasing on [0, +Inf], range [0, 1])
//   - `as_if_logcoshf_cr(x)`     = ln(cosh(x))   (even, non-decreasing on [0, +Inf], range [0, +Inf])
//
// Grounded in `AsIf/Optimizations/GaussianCompare.lean` (`invsoftplus_pos_mono_lt_iff`,
// `invsoftplus_neg_nan_refutation`, `even_antitone_{gt,lt}_iff`, `even_monotone_{lt,gt}_iff`,
// `range_oob_false`).
// Strictly refuses fast-math flags and errno-observable calls.

#include "MathContract.h"
#include "../kernels/x86_64/math_core_cr.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Support/MathExtras.h"
#include <cmath>
#include <cstdint>
#include <cstring>

namespace asif {

struct GaussianPass : llvm::PassInfoMixin<GaussianPass> {
  enum class Kind { None, InvSoftplus, ExpNegSq, LogCosh };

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
    if (N == "as_if_invsoftplusf_cr" || N == "invsoftplusf")
      return Kind::InvSoftplus;
    if (N == "as_if_exp_neg_sqf_cr" || N == "exp_neg_sqf")
      return Kind::ExpNegSq;
    if (N == "as_if_logcoshf_cr" || N == "logcoshf")
      return Kind::LogCosh;
    return Kind::None;
  }

  static float evalF(Kind K, float x) {
    switch (K) {
    case Kind::InvSoftplus: return as_if_invsoftplusf_cr(x);
    case Kind::ExpNegSq:    return as_if_exp_neg_sqf_cr(x);
    case Kind::LogCosh:     return as_if_logcoshf_cr(x);
    default:                return 0.0f;
    }
  }

  static float u2f(uint32_t u) {
    float f;
    std::memcpy(&f, &u, 4);
    return f;
  }

  // Ordered rank on [0, +Inf] (0x00000000 .. 0x7f800000): u -> u.
  // For non-decreasing f on [0, +Inf]:
  //   firstGE: smallest u in [0, 0x7f800000] with f(u) >= c (or 0x7f800001)
  //   firstGT: smallest u in [0, 0x7f800000] with f(u) >  c (or 0x7f800001)
  static uint32_t firstPosGE(Kind K, float c) {
    uint32_t lo = 0u, hi = 0x7f800001u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalF(K, u2f(mid)) >= c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstPosGT(Kind K, float c) {
    uint32_t lo = 0u, hi = 0x7f800001u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalF(K, u2f(mid)) > c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  // For non-increasing f on [0, +Inf] (ExpNegSq):
  //   firstLE: smallest u in [0, 0x7f800000] with f(u) <= c (or 0x7f800001)
  //   firstLT: smallest u in [0, 0x7f800000] with f(u) <  c (or 0x7f800001)
  static uint32_t firstPosLE(Kind K, float c) {
    uint32_t lo = 0u, hi = 0x7f800001u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalF(K, u2f(mid)) <= c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstPosLT(Kind K, float c) {
    uint32_t lo = 0u, hi = 0x7f800001u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalF(K, u2f(mid)) < c) hi = mid;
      else lo = mid + 1u;
    }
    return lo;
  }

  static llvm::Value *emitPosInterval(llvm::IRBuilder<> &B, llvm::Value *V,
                                      uint32_t lo, uint32_t hi, bool isAbs) {
    // True iff V is non-NaN and V in [u2f(lo), u2f(hi)] on [0, +Inf].
    // For isAbs=true, V = fabs(x) >= 0 (unless NaN, where any ordered cmp is false).
    auto *FTy = V->getType();
    if (lo > hi)
      return B.getFalse();
    if (lo == 0u && hi == 0x7f800000u)
      return isAbs ? B.CreateFCmpORD(V, V)
                   : B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, 0.0));
    if (lo == 0u) {
      llvm::Value *cHi = B.CreateFCmpOLE(V, llvm::ConstantFP::get(FTy, (double)u2f(hi)));
      return isAbs ? cHi : B.CreateAnd(B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, 0.0)), cHi);
    }
    if (hi == 0x7f800000u)
      return B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, (double)u2f(lo)));
    if (lo == hi)
      return B.CreateFCmpOEQ(V, llvm::ConstantFP::get(FTy, (double)u2f(lo)));
    return B.CreateAnd(B.CreateFCmpOGE(V, llvm::ConstantFP::get(FTy, (double)u2f(lo))),
                       B.CreateFCmpOLE(V, llvm::ConstantFP::get(FTy, (double)u2f(hi))));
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
      // Handle ONE via !(OEQ) on ordered domain? Actually decompose cleanly:
      // Compute ordered predicate result on valid domain!
      auto buildOrdered = [&](llvm::CmpInst::Predicate P) -> llvm::Value * {
        bool isEven = (K == Kind::ExpNegSq || K == Kind::LogCosh);
        llvm::Value *V = X;
        if (isEven) {
          auto *AbsFn = llvm::Intrinsic::getOrInsertDeclaration(
              F.getParent(), llvm::Intrinsic::fabs, {X->getType()});
          V = B.CreateCall(AbsFn, {X});
        }
        if (P == llvm::FCmpInst::FCMP_ORD) {
          return isEven ? B.CreateFCmpORD(X, X)
                        : B.CreateFCmpOGE(X, llvm::ConstantFP::get(X->getType(), 0.0));
        }
        if (P == llvm::FCmpInst::FCMP_FALSE)
          return B.getFalse();
        if (P == llvm::FCmpInst::FCMP_ONE) {
          // f(x) != c (ordered) <=> (in valid domain) && !(f(x) == c)
          uint32_t eqLo, eqHi;
          if (K == Kind::ExpNegSq) {
            uint32_t a = firstPosLE(K, C), b = firstPosLT(K, C);
            eqLo = a; eqHi = (b == 0u) ? 0u : (b - 1u);
            if (a >= b) { eqLo = 1u; eqHi = 0u; }
          } else {
            uint32_t a = firstPosGE(K, C), b = firstPosGT(K, C);
            eqLo = a; eqHi = (b == 0u) ? 0u : (b - 1u);
            if (a >= b) { eqLo = 1u; eqHi = 0u; }
          }
          llvm::Value *inDom = isEven ? B.CreateFCmpORD(X, X)
                                      : B.CreateFCmpOGE(X, llvm::ConstantFP::get(X->getType(), 0.0));
          llvm::Value *isEq = emitPosInterval(B, V, eqLo, eqHi, isEven);
          return B.CreateAnd(inDom, B.CreateNot(isEq));
        }
        uint32_t lo = 1u, hi = 0u; // empty by default
        if (K == Kind::ExpNegSq) {
          // Non-increasing on [0, 0x7f800000]
          uint32_t fLE = firstPosLE(K, C); // f <= C for u >= fLE
          uint32_t fLT = firstPosLT(K, C); // f <  C for u >= fLT
          if (P == llvm::FCmpInst::FCMP_OGT)      { lo = 0u; hi = (fLE == 0u) ? 0u : fLE - 1u; if (fLE == 0u) lo = 1u; }
          else if (P == llvm::FCmpInst::FCMP_OGE) { lo = 0u; hi = (fLT == 0u) ? 0u : fLT - 1u; if (fLT == 0u) lo = 1u; }
          else if (P == llvm::FCmpInst::FCMP_OLE) { lo = fLE; hi = 0x7f800000u; }
          else if (P == llvm::FCmpInst::FCMP_OLT) { lo = fLT; hi = 0x7f800000u; }
          else if (P == llvm::FCmpInst::FCMP_OEQ) { if (fLE < fLT) { lo = fLE; hi = fLT - 1u; } }
          else return nullptr;
        } else {
          // Non-decreasing on [0, 0x7f800000]
          uint32_t fGE = firstPosGE(K, C); // f >= C for u >= fGE
          uint32_t fGT = firstPosGT(K, C); // f >  C for u >= fGT
          if (P == llvm::FCmpInst::FCMP_OLT)      { lo = 0u; hi = (fGE == 0u) ? 0u : fGE - 1u; if (fGE == 0u) lo = 1u; }
          else if (P == llvm::FCmpInst::FCMP_OLE) { lo = 0u; hi = (fGT == 0u) ? 0u : fGT - 1u; if (fGT == 0u) lo = 1u; }
          else if (P == llvm::FCmpInst::FCMP_OGE) { lo = fGE; hi = 0x7f800000u; }
          else if (P == llvm::FCmpInst::FCMP_OGT) { lo = fGT; hi = 0x7f800000u; }
          else if (P == llvm::FCmpInst::FCMP_OEQ) { if (fGE < fGT) { lo = fGE; hi = fGT - 1u; } }
          else return nullptr;
        }
        return emitPosInterval(B, V, lo, hi, isEven);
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
