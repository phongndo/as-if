#ifndef AS_IF_ORDERED_TARGET_H
#define AS_IF_ORDERED_TARGET_H

#include "HardwareFP.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/FloatingPointMode.h"
#include "llvm/IR/Module.h"

namespace asif {

// Both certificates assume an actual binary64 rounding at each step.
// x86-64 alone is insufficient. Clang with -mno-sse2 can use x87 even
// with FLT_EVAL_METHOD == 0. Require the frontend's positive evidence
// for both scalar types and decline conflicting feature overrides.
inline bool orderedTarget(const llvm::Function &F) {
  using namespace llvm;
  const auto &DL = F.getDataLayout();
  if (!F.getParent()->getTargetTriple().isX86_64() || F.hasOptSize() ||
      !F.hasFnAttribute("target-features") || DL.getIndexSizeInBits(0) != 64 ||
      DL.getTypeAllocSize(Type::getFloatTy(F.getContext())) != 4 ||
      F.getDenormalMode(APFloat::IEEEsingle()) != DenormalMode::getIEEE() ||
      F.getDenormalMode(APFloat::IEEEdouble()) != DenormalMode::getIEEE())
    return false;
  for (auto Attr : {Attribute::StrictFP, Attribute::SanitizeAddress,
                    Attribute::SanitizeMemory, Attribute::SanitizeThread,
                    Attribute::SanitizeHWAddress})
    if (F.hasFnAttribute(Attr))
      return false;
  for (StringRef Attr : {"no-nans-fp-math", "no-infs-fp-math", "unsafe-fp-math",
                         "no-signed-zeros-fp-math"})
    if (F.hasFnAttribute(Attr) &&
        F.getFnAttribute(Attr).getValueAsString() == "true")
      return false;
  SmallVector<StringRef> Features;
  F.getFnAttribute("target-features").getValueAsString().split(Features, ',');
  return hardwareFP(F, Features) && is_contained(Features, "+sse") &&
         is_contained(Features, "+sse2") && !is_contained(Features, "-sse") &&
         !is_contained(Features, "-sse2");
}

} // namespace asif
#endif
