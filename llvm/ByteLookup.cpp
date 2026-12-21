// Replace literal VPSHUFB lookups behind bit masks by a single VPERMB.
// See AsIf.X86.ByteLookup for the complete test on defined bytes.
// This is an explicit research plugin. One fewer operation may still
// lose on a core with expensive cross-lane permutations.
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Plugins/PassPlugin.h"
#include "llvm/TargetParser/X86TargetParser.h"
#include <array>

using namespace llvm;
namespace {
struct Target {
  bool Wide = false;
  bool Narrow = false;

  explicit Target(const Function &F) {
    if (!F.getParent()->getTargetTriple().isX86_64() || F.hasOptSize() ||
        F.hasOptNone() || !F.hasFnAttribute("target-features"))
      return;
    SmallVector<StringRef> List;
    F.getFnAttribute("target-features").getValueAsString().split(List, ',');
    StringMap<bool> Enabled;
    for (auto S : List) {
      if (S.size() < 2 || (S.front() != '+' && S.front() != '-'))
        return;
      bool On = S.front() == '+';
      auto Name = S.drop_front();
      X86::updateImpliedFeatures(Name, On, Enabled);
      Enabled[Name] = On;
    }
    // Require positive feature evidence even with a named target CPU.
    auto Has = [&](StringRef Name) {
      return Enabled.lookup(Name) && is_contained(List, ("+" + Name).str()) &&
             !is_contained(List, ("-" + Name).str());
    };
    if (is_contained(List, "-evex512"))
      return;
    Wide = Has("avx512vbmi") && Has("avx512bw") && Has("avx512f");
    Narrow = Wide && Has("avx512vl");
  }
};

using Bytes = std::array<uint8_t, 64>;
bool literal(Value *V, unsigned N, Bytes &Out) {
  auto *C = dyn_cast<Constant>(V);
  if (!C)
    return false;
  for (unsigned I = 0; I < N; ++I) {
    const auto *B = dyn_cast_or_null<ConstantInt>(C->getAggregateElement(I));
    if (!B || !B->getType()->isIntegerTy(8))
      return false;
    Out[I] = B->getZExtValue();
  }
  return true;
}

struct Step {
  BinaryOperator *Op;
  Value *Input;
  Bytes Mask;
};

// From outside in, peel up to three one-use AND, OR or XOR operations.
// Stop at a shared expression or a freeze. Never commute through a shift.
SmallVector<Step, 3> chain(Value *V, unsigned N) {
  SmallVector<Step, 3> Steps;
  while (Steps.size() < 3) {
    auto *B = dyn_cast<BinaryOperator>(V);
    if (!B || !B->hasOneUse() || B->hasMetadataOtherThanDebugLoc() ||
        (B->getOpcode() != Instruction::And &&
         B->getOpcode() != Instruction::Xor &&
         B->getOpcode() != Instruction::Or))
      break;
    if (auto *O = dyn_cast<PossiblyDisjointInst>(B); O && O->isDisjoint())
      break;
    Bytes Mask{};
    if (literal(B->getOperand(1), N, Mask))
      V = B->getOperand(0);
    else if (literal(B->getOperand(0), N, Mask))
      V = B->getOperand(1);
    else
      break;
    Steps.push_back({B, V, Mask});
  }
  return Steps;
}

// Control bits 4..6 affect neither the nibble nor the zeroing bit.
// Each of the 32 representatives has the same permute index as its
// counterpart with bit 7 flipped. Every position must agree.
bool synthesize(const Bytes &T, unsigned N, ArrayRef<Step> Steps, Bytes &P) {
  for (unsigned I = 0; I < N; ++I) {
    for (unsigned R = 0; R < 32; ++R) {
      unsigned J = (R & 15) | ((R & 16) << 3);
      for (const Step &S : reverse(Steps)) {
        if (S.Op->getOpcode() == Instruction::And)
          J &= S.Mask[I];
        else if (S.Op->getOpcode() == Instruction::Or)
          J |= S.Mask[I];
        else
          J ^= S.Mask[I];
      }
      uint8_t Y = J & 128 ? 0 : T[(I & ~15u) + (J & 15)];
      if (I == 0 && R < 16)
        P[R] = Y;
      else if (P[R & 15] != Y)
        return false;
    }
  }
  for (unsigned I = 16; I < N; ++I)
    P[I] = P[I & 15];
  return true;
}

bool canonical(const Function *F, Intrinsic::ID ID) {
  return F && F->isDeclaration() && F->getIntrinsicID() == ID &&
         F->getCallingConv() == CallingConv::C &&
         F->getFunctionType() == Intrinsic::getType(F->getContext(), ID) &&
         // Clang infers mustprogress from willreturn. Parsing that IR
         // into opt restores the generated intrinsic attribute list.
         F->getAttributes().removeFnAttribute(F->getContext(),
                                              Attribute::MustProgress) ==
             Intrinsic::getAttributes(F->getContext(), ID,
                                      F->getFunctionType());
}

bool rewrite(IntrinsicInst &Call, const Target &T) {
  Intrinsic::ID ID;
  switch (Call.getIntrinsicID()) {
  case Intrinsic::x86_ssse3_pshuf_b_128:
    ID = Intrinsic::x86_avx512_permvar_qi_128;
    break;
  case Intrinsic::x86_avx2_pshuf_b:
    ID = Intrinsic::x86_avx512_permvar_qi_256;
    break;
  case Intrinsic::x86_avx512_pshuf_b_512:
    ID = Intrinsic::x86_avx512_permvar_qi_512;
    break;
  default:
    return false;
  }
  if ((ID != Intrinsic::x86_avx512_permvar_qi_512 && !T.Narrow) ||
      !canonical(Call.getCalledFunction(), Call.getIntrinsicID()) ||
      Call.getCallingConv() != CallingConv::C || Call.hasOperandBundles() ||
      Call.isMustTailCall() || Call.isConvergent() || Call.isNoBuiltin() ||
      Call.hasMetadataOtherThanDebugLoc() ||
      Call.getAttributes().getParamAttrs(0).hasAttributes() ||
      Call.getAttributes().getParamAttrs(1).hasAttributes())
    return false;
  unsigned N = cast<FixedVectorType>(Call.getType())->getNumElements();
  Bytes Table{}, P{};
  if (!literal(Call.getArgOperand(0), N, Table))
    return false;
  auto Steps = chain(Call.getArgOperand(1), N);
  while (!Steps.empty() && !synthesize(Table, N, Steps, P))
    Steps.pop_back();
  if (Steps.empty())
    return false;
  Module *M = Call.getModule();
  if (GlobalValue *V = M->getNamedValue(Intrinsic::getName(ID)))
    if (!canonical(dyn_cast<Function>(V), ID))
      return false;
  Function *Perm = Intrinsic::getOrInsertDeclaration(M, ID);
  IRBuilder<> B(&Call);
  // Choose one concrete control per byte. A previously frozen value
  // remains fixed. For a poison or undef byte this is refinement only.
  Value *Raw = B.CreateFreeze(Steps.back().Input);
  Call.setCalledFunction(Perm);
  Call.setArgOperand(
      0, ConstantDataVector::get(Call.getContext(), ArrayRef(P).take_front(N)));
  Call.setArgOperand(1, Raw);
  for (auto &S : Steps)
    S.Op->eraseFromParent();
  return true;
}

struct ByteLookup : OptionalPassInfoMixin<ByteLookup> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    SmallVector<IntrinsicInst *> Calls;
    for (Instruction &I : instructions(F))
      if (auto *C = dyn_cast<IntrinsicInst>(&I))
        if (C->getIntrinsicID() == Intrinsic::x86_avx512_pshuf_b_512 ||
            C->getIntrinsicID() == Intrinsic::x86_avx2_pshuf_b ||
            C->getIntrinsicID() == Intrinsic::x86_ssse3_pshuf_b_128)
          Calls.push_back(C);
    if (Calls.empty())
      return PreservedAnalyses::all();
    Target T(F);
    bool Changed = false;
    if (T.Wide)
      for (auto *C : Calls)
        Changed |= rewrite(*C, T);
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};
} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "AsIfByteLookup", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &PM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name != "as-if-byte-lookup")
                    return false;
                  PM.addPass(ByteLookup());
                  return true;
                });
            PB.registerOptimizerLastEPCallback([](ModulePassManager &PM,
                                                  OptimizationLevel L,
                                                  ThinOrFullLTOPhase) {
              if (L == OptimizationLevel::O3)
                PM.addPass(createModuleToFunctionPassAdaptor(ByteLookup()));
            });
          }};
}
