import AsIf.MathCore.Log10Points
import AsIf.MathCore.Log2Decode

/-! The branches of the C function `as_if_log10f_cr`. -/

namespace AsIf.Log10
open Poly Program MathCore EFT.Lane LogTools
open Log2 (decode Decoded expWord significand word reduceC bodyC)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

/-- The value of the main branch. -/
def outcome (x : W) : W :=
  let mant := (decode x).1 &&& 0x7fffff#32
  let j := ((mant + 0x10000#32) >>> 17).toNat
  let r := tailC (bodyC (reduceC (0x3f800000#32 ||| mant) (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ (ofInt (decode x).2)
  fadd r.hi r.lo

theorem ordinary {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000) (one : x.toNat ≠ 0x3f800000)
    (soft : x ∉ hardWords) : as_if_log10f_cr x = outcome x := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x80000000#32 x = false := by
    rw [BitVec.ule, decide_eq_false_iff_not]; simp; omega
  have c4 : (x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at top; simp at top
  have c5 : (x == 0x3f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at one; simp at one
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG10 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_LOG10 (BitVec.ofNat 32 k)) 1#32)) none) 65 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOG10 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 65).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOG10 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_log10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, none]
  exact Bool.cond_self _ (outcome x)

/-- The main branch on the fields of the input. -/
theorem outcome_eq {x : W} {e : Int} {m : Nat} (d : Decoded x e m) : outcome x = roundC ((m+2^16)/2^17) m e := by
  have b := d.bound
  have he : (decode x).2 = BitVec.ofInt 32 e := by rw [← d.exp, BitVec.ofInt_toInt]
  have hm : (decode x).1 &&& 0x7fffff#32 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq; rw [d.frac, toNat_small (by omega)]
  unfold outcome
  dsimp only
  rw [he, hm]
  have j : ((BitVec.ofNat 32 m + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_small (by omega), Nat.shiftRight_eq_div_pow,
      show (0x10000#32 : W).toNat = 2^16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have s : 0x3f800000#32 ||| BitVec.ofNat 32 m = significand m := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by rw [toNat_small (by omega)]; exact b) (by decide), toNat_small (n := m) (by omega)]
    exact (toNat_small (n := 0x3f800000+m) (by omega)).symm
  rw [j, s]
  rfl

/-- The table entry for `x` passes the comparisons with its two midpoints. -/
def entryOk (x : W) : Bool :=
  let m := ((decode x).1 &&& 0x7fffff#32).toNat
  sideOk (target ((m+2^16)/2^17) m (decode x).2.toInt) (as_if_log10f_cr x)

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel

/-! The other branches. -/

theorem of_zero : as_if_log10f_cr 0#32 = 0xff800000#32 ∧ as_if_log10f_cr 0x80000000#32 = 0xff800000#32 := by
  decide +kernel

theorem of_infinity : as_if_log10f_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

theorem of_one : as_if_log10f_cr 0x3f800000#32 = 0#32 := by decide +kernel

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log10f_cr x = fadd x x := by
  have c : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, mag_eq x]; simp; omega
  unfold as_if_log10f_cr
  dsimp only
  rw [c, cond_t]

theorem of_negative {x : W} (h : 0x80000000 < x.toNat) (top : x.toNat ≤ 0xff800000) :
    as_if_log10f_cr x = 0x7fc00000#32 := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x80000000#32 x = true := by
    rw [BitVec.ule, decide_eq_true_eq]; simp; omega
  unfold as_if_log10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

end AsIf.Log10
