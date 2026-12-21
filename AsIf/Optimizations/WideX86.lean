import AsIf.Optimizations.WideIEEE
import AsIf.X86.ISA.Semantics

/-!
An eight-lane AVX-512 leaf for the widened reciprocal square root.
YMM0 holds both the input and the result. The constant is built in the
function and no vector data is loaded or stored. The ISA model uses
nearest-even with gradual underflow and no traps. It leaves MXCSR
unchanged and does not model hardware exception status updates.
-/

namespace AsIf.X86.WideRootLeaf

open Format RootReduction X86 X86.ISA X86.ISA.FloatOps

set_option exponentiation.threshold 1100

local notation "one64" => (0x3ff0000000000000 : Nat)

def lane (x : DWord) : DWord :=
  f64ToF32 (div64 (BitVec.ofNat 64 one64) (sqrt64 (f32ToF64 x)))

private theorem widen_eq {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    f32ToF64Nat x = WideIEEE.widened x := by
  have sign := Nat.lt_trans fin binary32.room
  simp only [f32ToF64Nat, WideIEEE.widened, Odd.widen, Nat.mod_eq_of_lt sign,
    Nat.not_lt.mpr (Nat.le_of_lt fin), Nat.ne_of_lt fin, Nat.ne_of_gt pos, ↓reduceIte]
  rw [Nat.mul_comm]
  rfl

private theorem sqrt_eq {w : Nat} (pos : 0 < w) (fin : w < binary64.inf) :
    fsqrt binary64 qbit64 qnan64 w = IEEE754.fsqrt binary64 .rn 0x7ff8000000000000 w := by
  have sign := Nat.lt_trans fin binary64.room
  simp [fsqrt, isNaN, IEEE754.fsqrt, Nat.mod_eq_of_lt sign, Nat.not_lt.mpr (Nat.le_of_lt fin),
    Nat.not_le.mpr sign, Nat.ne_of_lt fin, Nat.ne_of_gt pos]

private theorem div_eq {s : Nat} (pos : 0 < s) (fin : s < binary64.inf) :
    fdiv binary64 qbit64 qnan64 one64 s =
      IEEE754.fdiv binary64 .rn 0x7ff8000000000000 one64 s := by
  have sign := Nat.lt_trans fin binary64.room
  have one : one64 < binary64.inf := by decide
  have oneSign := Nat.lt_trans one binary64.room
  rw [IEEE754.fdiv_nonneg_rn binary64 _ one fin (by decide) pos]
  simp [fdiv, Division.divide, Nat.mod_eq_of_lt sign, Nat.mod_eq_of_lt oneSign,
    Nat.not_lt.mpr (Nat.le_of_lt fin), Nat.not_lt.mpr (Nat.le_of_lt one),
    Nat.not_le.mpr sign, Nat.not_le.mpr oneSign, Nat.ne_of_lt fin,
    Nat.ne_of_lt one, Nat.ne_of_gt pos, Format.pack]

/-- Word-level refinement of the four floating-point instructions. -/
theorem positive {x : DWord} (pos : 0 < x.toNat) (fin : x.toNat < binary32.inf) :
    (lane x).toNat = direct x.toNat := by
  obtain ⟨wp, wf, _⟩ := WideIEEE.widened_exact pos fin
  obtain ⟨sl, sh, _, qh, _⟩ := WideIEEE.bounds pos fin
  have sf : WideIEEE.rooted x.toNat < binary64.inf := Nat.lt_of_le_of_lt sh (by decide)
  have bit : binary64.inf < 2^64 := by decide
  rw [lane, f64ToF32, BitVec.toNat_ofNat, div64, BitVec.toNat_ofNat,
    sqrt64, BitVec.toNat_ofNat, f32ToF64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, widen_eq pos fin,
    Nat.mod_eq_of_lt (Nat.lt_trans wf bit), sqrt_eq wp wf]
  change f64ToF32Nat (fdiv binary64 qbit64 qnan64 one64 (WideIEEE.rooted x.toNat % 2^64) % 2^64) % 2^32 = _
  rw [Nat.mod_eq_of_lt (Nat.lt_trans sf bit), div_eq (Nat.lt_of_lt_of_le (by decide) sl) sf]
  change f64ToF32Nat (WideIEEE.quotient x.toNat % 2^64) % 2^32 = _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt qh (by decide : _ < 2^64))]
  change WideIEEE.lane x.toNat % 2^32 = _
  rw [WideIEEE.positive pos fin]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (direct_correct pos fin).2.1 (by decide))

/-- The two constant-setup instructions, four arithmetic and conversion
instructions and return, in execution order. -/
def bytes : Code :=
  [ 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf0, 0x3f,
    0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xc8,
    0x62, 0xf1, 0x7c, 0x48, 0x5a, 0xc0,
    0x62, 0xf1, 0xfd, 0x48, 0x51, 0xc0,
    0x62, 0xf1, 0xf5, 0x48, 0x5e, 0xc0,
    0x62, 0xf1, 0xfd, 0x48, 0x5a, 0xc0, 0xc3 ]

def ops : List Instr :=
  [ .movImm64 rax (BitVec.ofNat 64 one64),
    .vpbcast64GPR 1 0 false rax,
    .vcvtps2pdReg 0 0 false 0,
    .vsqrt64 0 0 false (.reg 0),
    .vfp64 .div 0 0 false 1 (.reg 0),
    .vcvtpd2ps 0 0 false (.reg 0) ]

theorem decode : decodeAt bytes 0 = some (ops, .ret) := by decide +kernel

private theorem execute (s : Machine) (i : Fin 16) :
    (eval s ops).zmm 0 i = if i.val < 8 then lane (s.zmm 0 i) else 0 := by
  by_cases hi : i.val < 8 <;>
    simp [ops, eval, ISA.step, evalVecSrc, applyMask64, maskActive, ZVal.broadcast64,
      ZVal.toQWord_ofQWord, fpBin64, hi, lane]

/-- Execution to RET preserves memory, meets the model's return and
callee-save obligations and gives the direct answer in every positive
finite lane, independently of the other lanes. ZMM0's upper half clears. -/
theorem run {p : Permissions} {s : Machine} (stack : p.stack (s.reg rsp).toNat) :
    ∃ t, Run p bytes 0 s t ∧ Returns s.toCore t.toCore ∧ t.mem = s.mem ∧
      (∀ i : Fin 16, 8 ≤ i.val → t.zmm 0 i = 0) ∧
      ∀ i : Fin 16, i.val < 8 → 0 < (s.zmm 0 i).toNat → (s.zmm 0 i).toNat < binary32.inf →
        (t.zmm 0 i).toNat = direct (s.zmm 0 i).toNat := by
  have safe : Safe p s ops := by simp [ops, Safe, Allowed, AllowedSrc]
  refine ⟨{eval s ops with toCore := (eval s ops).toCore.ret},
    Run.ret decode safe stack, ?_, rfl, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i hi
    exact (execute s i).trans (ite_eq_right (Nat.not_lt.mpr hi))
  · intro i hi pos fin
    change ((eval s ops).zmm 0 i).toNat = _
    rw [execute, ite_eq_left hi]
    exact positive pos fin

end AsIf.X86.WideRootLeaf
