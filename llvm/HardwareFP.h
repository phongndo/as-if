#ifndef AS_IF_HARDWARE_FP_H
#define AS_IF_HARDWARE_FP_H

#include "llvm/ADT/STLExtras.h"
#include "llvm/IR/Function.h"

namespace asif {

// A target-feature list advertising AVX can still request software
// arithmetic. Do not introduce target instructions in such functions.
inline bool hardwareFP(const llvm::Function &F, llvm::ArrayRef<llvm::StringRef> Features) {
  return !F.hasFnAttribute(llvm::Attribute::NoImplicitFloat) &&
         !F.hasFnAttribute("use-soft-float") &&
         !llvm::is_contained(Features, "+soft-float");
}

} // namespace asif
#endif
