import AsIf.Optimizations.WideParallel
import AsIf.Optimizations.WideX86

/-!
Eight binary32 lanes enter and leave this AVX-512 leaf in YMM0.
VDIVPD writes ZMM1, leaving the widened input in ZMM0 for VSQRTPD.
The model uses nearest-even, gradual underflow and no traps. Its MXCSR
field stays unchanged and does not track hardware status flag updates.
-/

namespace AsIf.X86.WideParallelLeaf

open Format RootReduction X86 X86.ISA X86.ISA.FloatOps

set_option exponentiation.threshold 1100

local notation "one64" => (0x3ff0000000000000 : Nat)

def lane (x : DWord) : DWord :=
  let w := f32ToF64 x
  f64ToF32 (mul64 (sqrt64 w) (div64 (BitVec.ofNat 64 one64) w))

private theorem mul_eq {s r : Nat} (sf : s < binary64.inf) (rf : r < binary64.inf) :
    fmul binary64 qbit64 qnan64 s r =
      IEEE754.fmul binary64 .rn 0x7ff8000000000000 s r := by
  rw [IEEE754.fmul_nonneg_rn binary64 _ sf rf,
    ← IEEE754.fmul_nonneg_rn binary64 (nan2 binary64 qbit64 qnan64 s r) sf rf]
  unfold fmul IEEE754.fmul
  cases (Fused.read binary64 s).mul (Fused.read binary64 r) <;> rfl

/-- The five lane instructions implement the direct nearest-even result
for every positive finite binary32 word, including all subnormals. -/
theorem positive {x : DWord} (pos : 0 < x.toNat) (fin : x.toNat < binary32.inf) :
    (lane x).toNat = direct x.toNat := by
  obtain ⟨wp, wf, _⟩ := WideIEEE.widened_exact pos fin
  obtain ⟨_, sh, _, rh, _, yh, _⟩ := WideParallel.bounds pos fin
  have sf : WideIEEE.rooted x.toNat < binary64.inf := Nat.lt_of_le_of_lt sh (by decide)
  have rf : WideParallel.reciprocal x.toNat < binary64.inf := Nat.lt_of_le_of_lt rh (by decide)
  have bit : binary64.inf < 2^64 := by decide
  simp only [lane, f64ToF32, mul64, sqrt64, div64, f32ToF64, BitVec.toNat_ofNat,
    WideRootLeaf.widen_eq pos fin, Nat.mod_eq_of_lt (Nat.lt_trans wf bit),
    WideRootLeaf.sqrt_eq wp wf, Nat.mod_eq_of_lt (by decide : one64 < 2^64),
    WideRootLeaf.div_eq wp wf]
  change f64ToF32Nat (fmul binary64 qbit64 qnan64 (WideIEEE.rooted x.toNat % 2^64)
    (WideParallel.reciprocal x.toNat % 2^64) % 2^64) % 2^32 = _
  rw [Nat.mod_eq_of_lt (Nat.lt_trans sf bit), Nat.mod_eq_of_lt (Nat.lt_trans rf bit), mul_eq sf rf]
  change f64ToF32Nat (WideParallel.multiplied x.toNat % 2^64) % 2^32 = _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt yh (by decide : _ < 2^64))]
  change WideParallel.lane x.toNat % 2^32 = _
  rw [WideParallel.positive pos fin]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (direct_correct pos fin).2.1 (by decide))

def bytes : Code :=
  [ 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf0, 0x3f,
    0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xc8,
    0x62, 0xf1, 0x7c, 0x48, 0x5a, 0xc0,
    0x62, 0xf1, 0xf5, 0x48, 0x5e, 0xc8,
    0x62, 0xf1, 0xfd, 0x48, 0x51, 0xc0,
    0x62, 0xf1, 0xfd, 0x48, 0x59, 0xc1,
    0x62, 0xf1, 0xfd, 0x48, 0x5a, 0xc0, 0xc3 ]

def ops : List Instr :=
  [ .movImm64 rax (BitVec.ofNat 64 one64),
    .vpbcast64GPR 1 0 false rax,
    .vcvtps2pdReg 0 0 false 0,
    .vfp64 .div 1 0 false 1 (.reg 0),
    .vsqrt64 0 0 false (.reg 0),
    .vfp64 .mul 0 0 false 0 (.reg 1),
    .vcvtpd2ps 0 0 false (.reg 0) ]

theorem decode : decodeAt bytes 0 = some (ops, .ret) := by decide +kernel

private theorem execute (s : Machine) (i : Fin 16) :
    (eval s ops).zmm 0 i = if i.val < 8 then lane (s.zmm 0 i) else 0 := by
  by_cases hi : i.val < 8 <;>
    simp [ops, eval, ISA.step, evalVecSrc, applyMask64, maskActive, ZVal.broadcast64,
      ZVal.toQWord_ofQWord, fpBin64, hi, lane]

/-- Apart from the return itself, only RAX, ZMM0 and ZMM1 may change.
The core equality also covers the modeled CF and ZF flags. -/
structure Frame (s t : Machine) : Prop where
  core : t.toCore = (s.toCore.write rax (BitVec.ofNat 64 one64)).ret
  masks : t.k = s.k
  flags : t.sf = s.sf ∧ t.of = s.of ∧ t.pf = s.pf
  vectors : ∀ z, z ≠ 0 → z ≠ 1 → t.zmm z = s.zmm z

/-- The return slot is the only memory permission needed. Execution
preserves memory, meets the modeled System V return obligations and
clears the upper half of ZMM0. Each low lane satisfying the input
contract gives the direct result regardless of the other lanes. -/
theorem run {p : Permissions} {s : Machine} (stack : p.stack (s.reg rsp).toNat) :
    ∃ t, Run p bytes 0 s t ∧ Returns s.toCore t.toCore ∧ t.mem = s.mem ∧ Frame s t ∧
      (∀ i : Fin 16, 8 ≤ i.val → t.zmm 0 i = 0) ∧
      ∀ i : Fin 16, i.val < 8 → 0 < (s.zmm 0 i).toNat → (s.zmm 0 i).toNat < binary32.inf →
        (t.zmm 0 i).toNat = direct (s.zmm 0 i).toNat := by
  have safe : Safe p s ops := by simp [ops, Safe, Allowed, AllowedSrc]
  refine ⟨{eval s ops with toCore := (eval s ops).toCore.ret},
    Run.ret decode safe stack, ?_, rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z h₀ h₁
    change (eval s ops).zmm z = s.zmm z
    simp [ops, eval, ISA.step, h₀, h₁]
  · intro i hi
    exact (execute s i).trans (ite_eq_right (Nat.not_lt.mpr hi))
  · intro i hi pos fin
    change ((eval s ops).zmm 0 i).toNat = _
    rw [execute, ite_eq_left hi]
    exact positive pos fin

end AsIf.X86.WideParallelLeaf
