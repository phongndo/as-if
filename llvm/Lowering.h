// Work around two x86 lowering limits in LLVM 23.1.5. See
// docs/compiler-audit.md and tests/llvm/lowering.py.
#ifndef AS_IF_LOWERING_H
#define AS_IF_LOWERING_H

#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"

namespace asif {

// A new freeze of a loaded bfloat, or the integer form of a one-lane
// bfloat vector, can lower through VCVTNEPS2BF16, which flushes subnormals.
inline bool bf16Freeze(const llvm::Value *X) {
  return X->getType()->getScalarType()->isBFloatTy() &&
         !llvm::isGuaranteedNotToBeUndefOrPoison(X);
}

inline bool oneLaneBF16(const llvm::Type *T) {
  auto *V = llvm::dyn_cast<llvm::FixedVectorType>(T);
  return V && V->getNumElements() == 1 && V->getElementType()->isBFloatTy();
}

// Tuning for 256-bit vectors makes 512-bit types illegal unless the
// function requires them. New ZMM intrinsics must record that need.
inline void requireZMM(llvm::Function &F) {
  llvm::AttributeFuncs::updateMinLegalVectorWidthAttr(F, 512);
}

} // namespace asif
#endif
