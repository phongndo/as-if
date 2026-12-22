import AsIf.MathCore.LogfOneSide
import AsIf.MathCore.LogfWalks
import AsIf.MathCore.LogfHits1
import AsIf.MathCore.LogfHits2
import AsIf.MathCore.LogfHits3
import AsIf.MathCore.Log2Side

/-! The branches of the C function `as_if_logf_cr`. -/

namespace AsIf.Logf
open Poly Program MathCore EFT.Lane LogTools
open Log2 (decode Decoded expWord significand word reduceC)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

theorem ups_hits : ∀ u ∈ ups, u.hits.all hitOk = true := by
  simp only [ups, List.forall_mem_cons]
  exact ⟨hits_upm7, hits_upm6, hits_upm5, hits_upm4, hits_upm3, hits_upm2, hits_upm1, hits_up0, hits_up1, hits_up2, hits_up3, hits_up4, hits_up5, hits_up6,
    fun _ h => nomatch h⟩

theorem downs_hits : ∀ u ∈ downs, u.hits.all hitOk = true := by
  simp only [downs, List.forall_mem_cons]
  exact ⟨hits_downm7, hits_downm6, hits_downm5, hits_downm4, hits_downm3, hits_downm2,
    hits_downm1, hits_down0, hits_down1, hits_down2, hits_down3, hits_down4, hits_down5,
    hits_down6,
    fun _ h => nomatch h⟩

/-- The significand and the exponent, as in the C function. -/
def fields (ux : W) : W × W :=
  cond (BitVec.ult ux 0x800000#32)
    (let lz : W := ((clz ux) - 8#32)
    let ux := ((127#32 <<< 23) ||| ((ux <<< lz.toNat) &&& 0x7fffff#32))
    let e := ((-126#32) - lz)
    (ux, e))
    (let ux' := ((127#32 <<< 23) ||| (ux &&& 0x7fffff#32))
    (ux', ((ux >>> 23) - 127#32)))

/-- The value of the main branch. -/
def outcome (x : W) : W :=
  let r := fields x
  let j := (((r.1 - 0x3f800000#32) + 0x10000#32) >>> 17).toNat
  fadd (tailC (bodyC (reduceC r.1 (ASIF_LOG2_INVC.getD j 0)))
      ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ (ofInt r.2)).hi
    (tailC (bodyC (reduceC r.1 (ASIF_LOG2_INVC.getD j 0)))
      ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ (ofInt r.2)).lo

/-- The checks before the branch near 1. -/
theorem first_checks {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000) (one : x.toNat ≠ 0x3f800000) :
    (x &&& 0x7fffffff#32 == 0#32) = false ∧ BitVec.ult 0x7f800000#32 x = false ∧ (x == 0x7f800000#32) = false ∧
      (x == 0x3f800000#32) = false := by
  have m := mag_eq x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  · rw [BitVec.ult, decide_eq_false_iff_not]; simp; omega
  · rw [beq_eq_false_iff_ne]; intro h; rw [h] at top; simp at top
  · rw [beq_eq_false_iff_ne]; intro h; rw [h] at one; simp at one

theorem near_check (x : W) : (BitVec.ule 0x3f7c0000#32 x && BitVec.ule x 0x3f820000#32) =
    decide (0x3f7c0000 ≤ x.toNat ∧ x.toNat ≤ 0x3f820000) := by
  rw [BitVec.ule, BitVec.ule, ← Bool.decide_and]; rfl

theorem near_branch {x : W} (lo : 0x3f7c0000 ≤ x.toNat) (hi : x.toNat ≤ 0x3f820000) (one : x.toNat ≠ 0x3f800000) :
    as_if_logf_cr x = oneC (fsub x 0x3f800000#32) := by
  obtain ⟨c1, c2, c3, c4⟩ := first_checks (x := x) (by omega) (by omega) one
  unfold as_if_logf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, near_check, decide_eq_true ⟨lo, hi⟩, cond_t]
  rfl

theorem ordinary {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000)
    (far : ¬(0x3f7c0000 ≤ x.toNat ∧ x.toNat ≤ 0x3f820000)) (soft : x ∉ hardWords) :
    as_if_logf_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4⟩ := first_checks pos top (by omega)
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_LOG (BitVec.ofNat 32 k)) 1#32)) none) 56 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOG (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 56).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOG (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_logf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, near_check, decide_eq_false far, cond_f, none]
  exact Bool.cond_self _ (outcome x)

theorem fields_eq {x : W} {e : Int} {m : Nat} (d : Decoded x e m) :
    fields x = (significand m, BitVec.ofInt 32 e) := by
  have b := d.bound
  have sig {y : W} (h : (y &&& 0x7fffff#32).toNat = m) : (127#32 <<< 23) ||| (y &&& 0x7fffff#32) = significand m := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by rw [h]; exact b) (by decide), h]
    exact (toNat_small (n := 0x3f800000+m) (by omega)).symm
  have he : (decode x).2 = BitVec.ofInt 32 e := by rw [← d.exp, BitVec.ofInt_toInt]
  have hm := d.frac
  unfold decode at he hm
  unfold fields
  cases h : BitVec.ult x 0x800000#32 with
  | false =>
    rw [h, cond_f] at he hm
    rw [cond_f]
    exact Prod.ext (sig hm) he
  | true =>
    rw [h, cond_t] at he hm
    rw [cond_t]
    refine Prod.ext (sig ?_) he
    dsimp only at hm ⊢
    have lt : ((x <<< ((clz x) - 8#32).toNat) &&& 0x7fffff#32).toNat < 2^23 := by rw [frac_eq]; omega
    rw [frac_eq, or_eq_add (k := 23) lt (by decide)] at hm
    generalize ((x <<< ((clz x) - 8#32).toNat) &&& 0x7fffff#32).toNat = f at *
    rw [show (127#32 <<< 23 : W).toNat = 0x3f800000 from rfl] at hm
    omega

theorem outcome_eq {x : W} {e : Int} {m : Nat} (d : Decoded x e m) :
    outcome x = roundC ((m+2^16)/2^17) m e := by
  have b := d.bound
  unfold outcome
  dsimp only
  rw [fields_eq d]
  dsimp only
  have j : (((significand m - 0x3f800000#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    have s : (significand m).toNat = 0x3f800000+m := toNat_small (by omega)
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, s, Nat.shiftRight_eq_div_pow,
      show (0x10000#32 : W).toNat = 2^16 from rfl, show (0x3f800000#32 : W).toNat = 0x3f800000 from rfl]
    omega
  rw [j]
  rfl

/-- The table entry for `x` passes the comparisons with its two midpoints. -/
noncomputable def entryOk (x : W) : Bool :=
  let m := ((decode x).1 &&& 0x7fffff#32).toNat
  sideOk (target ((m+2^16)/2^17) m (decode x).2.toInt) (as_if_logf_cr x)

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel

/-! The other branches. -/

theorem of_zero : as_if_logf_cr 0#32 = 0xff800000#32 ∧ as_if_logf_cr 0x80000000#32 = 0xff800000#32 := by
  decide +kernel

theorem of_infinity : as_if_logf_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

theorem of_one : as_if_logf_cr 0x3f800000#32 = 0#32 := by decide +kernel

/-- NaNs and all inputs with a sign except `-0`. -/
theorem of_invalid {x : W} (h : 0x7f800000 < x.toNat) (z : x.toNat ≠ 0x80000000) :
    as_if_logf_cr x = if 0x7f800000 < x.toNat % 2^31 then fadd x x else 0x7fc00000#32 := by
  have m := mag_eq x
  have lt := x.isLt
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ult 0x7f800000#32 x = true := by
    rw [BitVec.ult, decide_eq_true_eq]; simp; omega
  have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
    rw [BitVec.ult, m]; rfl
  unfold as_if_logf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t, c3, Bool.cond_decide]

end AsIf.Logf
