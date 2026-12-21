#pragma once
// Pass `as-if-dist`. Applies only under the as-if-math contract. See MathContract.h.
//
// Rewrites ordered and unordered comparisons with a constant for all four
// statistical distribution kernels:
//   - `as_if_norm_pdf_f_cr(x)`     = exp(-x^2/2)/sqrt(2*pi) (even, antitone on [0, +Inf])
//   - `as_if_log_norm_pdf_f_cr(x)` = -0.5*(x^2 + ln(2*pi))  (even, antitone on [0, +Inf])
//   - `as_if_cauchy_cdff_cr(x)`    = 0.5 + atan(x)/pi       (monotone on [-Inf, +Inf])
//   - `as_if_cauchy_pdff_cr(x)`    = 1/(pi*(1 + x^2))       (even, antitone on [0, +Inf])
//
// AsIf/Optimizations/CompareTemplates.lean has abstract order lemmas. They don't
// establish these cuts, which are searched with the scalar kernels at compile time.
// Declines fast-math flags and errno-observable calls.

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

struct DistPass : llvm::PassInfoMixin<DistPass> {
  enum class Kind { None, NormPdf, LogNormPdf, CauchyCdf, CauchyPdf };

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
    if (N == "as_if_norm_pdf_f_cr" || N == "norm_pdf_f")
      return Kind::NormPdf;
    if (N == "as_if_log_norm_pdf_f_cr" || N == "log_norm_pdf_f")
      return Kind::LogNormPdf;
    if (N == "as_if_cauchy_cdff_cr" || N == "cauchy_cdff")
      return Kind::CauchyCdf;
    if (N == "as_if_cauchy_pdff_cr" || N == "cauchy_pdff")
      return Kind::CauchyPdf;
    return Kind::None;
  }

  static float u2f(uint32_t u) {
    float f;
    std::memcpy(&f, &u, 4);
    return f;
  }

  static constexpr uint32_t POS_RMAX  = 0x7f800000u;
  static constexpr uint32_t FULL_RMAX = 0xff000000u;

  static bool isEvenKind(Kind K) { return K != Kind::CauchyCdf; }
  static bool isAntiKind(Kind K) { return K != Kind::CauchyCdf; }
  static uint32_t rmaxOf(Kind K) { return isEvenKind(K) ? POS_RMAX : FULL_RMAX; }

  static float rank2f(Kind K, uint32_t r) {
    if (isEvenKind(K))
      return u2f(r);
    if (r < 0x7f800000u)
      return u2f(0xff800000u - r);
    return u2f(r - 0x7f800000u);
  }

  static float evalRank(Kind K, uint32_t r) {
    float x = rank2f(K, r);
    switch (K) {
    case Kind::NormPdf:    return as_if_norm_pdf_f_cr(x);
    case Kind::LogNormPdf: return as_if_log_norm_pdf_f_cr(x);
    case Kind::CauchyCdf:  return as_if_cauchy_cdff_cr(x);
    case Kind::CauchyPdf:  return as_if_cauchy_pdff_cr(x);
    default:               return 0.0f;
    }
  }

  static uint32_t firstGE(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) >= c) hi = mid; else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstGT(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) > c) hi = mid; else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstLE(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) <= c) hi = mid; else lo = mid + 1u;
    }
    return lo;
  }
  static uint32_t firstLT(Kind K, float c) {
    uint32_t lo = 0u, hi = rmaxOf(K) + 1u;
    while (lo < hi) {
      uint32_t mid = lo + ((hi - lo) >> 1);
      if (evalRank(K, mid) < c) hi = mid; else lo = mid + 1u;
    }
    return lo;
  }

  static llvm::Value *emitInterval(llvm::IRBuilder<> &B, Kind K, llvm::Value *V,
                                   uint32_t lo, uint32_t hi) {
    auto *FTy = V->getType();
    uint32_t rmax = rmaxOf(K);
    if (lo > hi)
      return B.getFalse();
    if (lo == 0u && hi == rmax)
      return B.CreateFCmpORD(V, V);
    if (lo == 0u)
      return B.CreateFCmpOLE(V, llvm::ConstantFP::get(FTy, (double)rank2f(K, hi)));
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
      if (asif::foldTrivialComparison(FC, CI, APV)) {
        Changed = true;
        continue;
      }
      float C = APV.convertToFloat();
      llvm::Value *X = CI->getArgOperand(0);
      llvm::IRBuilder<> B(FC);
      X = asif::stableInput(B, X);

      bool isUnord = llvm::FCmpInst::isUnordered(Pred);
      auto OrdPred = isUnord ? llvm::FCmpInst::getInversePredicate(Pred) : Pred;
      auto buildOrdered = [&](llvm::CmpInst::Predicate P) -> llvm::Value * {
        bool isEven = isEvenKind(K);
        uint32_t rmax = rmaxOf(K);
        llvm::Value *V = X;
        if (isEven) {
          auto *AbsFn = llvm::Intrinsic::getOrInsertDeclaration(
              F.getParent(), llvm::Intrinsic::fabs, {X->getType()});
          V = B.CreateCall(AbsFn, {X});
        }
        if (P == llvm::FCmpInst::FCMP_ORD)
          return B.CreateFCmpORD(X, X);
        if (P == llvm::FCmpInst::FCMP_ONE) {
          uint32_t eqLo = 1u, eqHi = 0u;
          if (isAntiKind(K)) {
            uint32_t a = firstLE(K, C), b = firstLT(K, C);
            if (a < b) { eqLo = a; eqHi = b - 1u; }
          } else {
            uint32_t a = firstGE(K, C), b = firstGT(K, C);
            if (a < b) { eqLo = a; eqHi = b - 1u; }
          }
          llvm::Value *inDom = B.CreateFCmpORD(X, X);
          llvm::Value *isEq = emitInterval(B, K, V, eqLo, eqHi);
          return B.CreateAnd(inDom, B.CreateNot(isEq));
        }
        uint32_t lo = 1u, hi = 0u;
        if (isAntiKind(K)) {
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
