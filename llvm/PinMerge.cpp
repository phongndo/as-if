// Post-allocation experiment for LLVM 23. For VEX VPINSRW r,m16,imm,
// vvvv names a merge register. When the source is undef this can create
// a hardware dependency that Machine IR does not have. Prefer an already
// live loop-invariant zero over a loop-carried result. No new instructions.
//
// Only for ordinary nontrapping code with FP status unobserved. The pass relies
// on Machine IR marking the entire merge operand undef. A separate
// lane proof covers the measured slice. Keep a defined source even if
// only one of the other words can be observed.
#include "llvm/ADT/STLExtras.h"
#include "llvm/CodeGen/MachineFunctionPass.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/CodeGen/TargetRegisterInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/Function.h"
#include "llvm/Pass.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Target/TargetMachine.h"

using namespace llvm;

namespace {
// Neither no-trapping-math nor an undef merge operand ensures that
// callers ignore MXCSR. Require the enclosing experiment to say so.
cl::opt<bool> UnobservedStatus(
    "as-if-pin-unobserved-status", cl::init(false),
    cl::desc("Assume FP status is unobserved by the program for PinMerge"));

using Block = MachineBasicBlock;
using Instr = MachineInstr;
using TRI = TargetRegisterInfo;

bool simple(const Block &B) {
  if (B.isEHPad() || B.isInlineAsmBrIndirectTarget() || B.hasAddressTaken())
    return false;
  for (const Instr &I : B) {
    if (I.isCall() || I.isInlineAsm() || I.isBundled() ||
        llvm::any_of(I.operands(),
                     [](const MachineOperand &Op) { return Op.isRegMask(); }))
      return false;
  }
  return true;
}

bool live(const Block &B, Register R, const TRI &Regs) {
  return llvm::any_of(B.liveins(), [&](auto In) {
    return In.LaneMask.all() && Regs.regsOverlap(In.PhysReg, R);
  });
}

// A single, ordinary preheader supplies a zero that is never overwritten,
// even through a wider or narrower register name on the back edge.
Register invariant(const Block &B, const TargetInstrInfo &Info,
                   const TRI &Regs) {
  if (B.pred_size() != 2 || !B.isSuccessor(&B) || B.isEntryBlock() ||
      !simple(B))
    return Register();
  const Block *P = nullptr;
  for (const Block *Pred : B.predecessors())
    if (Pred != &B)
      P = Pred;
  if (!P || P->succ_size() != 1 || !simple(*P))
    return Register();

  for (auto It = P->rbegin(); It != P->rend(); ++It) {
    const Instr &Z = *It;
    if (Info.getName(Z.getOpcode()) != "VPXORrr" || Z.getOperand(0).isDead() ||
        Z.getOperand(1).getReg() != Z.getOperand(2).getReg())
      continue;
    Register R = Z.getOperand(0).getReg();
    if (!live(B, R, Regs))
      continue;
    auto Clobbers = [&](const Instr &I) {
      return I.modifiesRegister(R, &Regs) || I.killsRegister(R, &Regs);
    };
    if (std::none_of(P->rbegin(), It, Clobbers) && llvm::none_of(B, Clobbers))
      return R;
  }
  return Register();
}

class PinMerge final : public MachineFunctionPass {
public:
  static char ID;
  PinMerge() : MachineFunctionPass(ID) {}

  bool runOnMachineFunction(MachineFunction &F) override {
    if (!UnobservedStatus || !F.getTarget().getTargetTriple().isX86() ||
        !F.getProperties().hasNoVRegs() ||
        !F.getProperties().hasTracksLiveness() ||
        F.getFunction().hasFnAttribute(Attribute::StrictFP) ||
        !F.getFunction().hasFnAttribute("no-trapping-math") ||
        F.getFunction().getFnAttribute("no-trapping-math").getValueAsString() !=
            "true" ||
        F.getFunction().hasOptNone())
      return false;
    const auto &Info = *F.getSubtarget().getInstrInfo();
    const auto &Regs = *F.getSubtarget().getRegisterInfo();
    // A direct observer anywhere in the function contradicts the opt-in.
    // This cannot identify observers hidden in callees or other threads.
    for (const Block &B : F)
      for (const Instr &I : B.instrs()) {
        StringRef Name = Info.getName(I.getOpcode());
        if (I.isInlineAsm() || Name.contains("MXCSR") || Name.contains("XSAVE"))
          return false;
      }
    bool Changed = false;
    for (Block &B : F) {
      if (!B.isSuccessor(&B))
        continue;
      Register Zero;
      for (auto It = B.begin(); It != B.end(); ++It) {
        Instr &I = *It;
        // A duplicate implicit undef could be correlated with the
        // explicit one. Match just the eight explicit operands.
        if (Info.getName(I.getOpcode()) != "VPINSRWrmi" ||
            I.getNumOperands() != 8)
          continue;
        auto &Merge = I.getOperand(1);
        if (!Merge.isReg() || !Merge.isUse() || !Merge.isUndef() ||
            !Merge.isRenamable() || Merge.isTied() || Merge.isImplicit() ||
            Merge.isInternalRead() || Merge.isKill() || Merge.getSubReg())
          continue;
        Register R = Merge.getReg();
        auto Defines = [&](const Instr &J) {
          return J.modifiesRegister(R, &Regs);
        };
        if (!live(B, R, Regs) || std::any_of(B.begin(), It, Defines) ||
            std::none_of(It, B.end(), Defines))
          continue;
        if (!Zero && !(Zero = invariant(B, Info, Regs)))
          break;
        auto *RC = I.getRegClassConstraint(1, &Info, &Regs);
        if (!RC || !RC->contains(Zero))
          continue;
        Merge.setReg(Zero);
        Merge.setIsUndef(false);
        Changed = true;
      }
    }
    return Changed;
  }
};
char PinMerge::ID = 0;
RegisterPass<PinMerge> Registration("as-if-pin-merge",
                                    "Use a live zero for undef VPINSRW");
} // namespace
