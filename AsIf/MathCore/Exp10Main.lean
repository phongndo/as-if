import AsIf.MathCore.Exp10Core
import AsIf.MathCore.ExpMain

/-! The branches of the C function `as_if_exp10f_cr`. -/

namespace AsIf.Exp10
open Program MathCore EFT EFT.Lane Grid
open AsIf.Exp (Run power scaleOf whole back rest rest_eq power_eq wordOf offset
  inCell precise pairOk pointOk pointRange hardOk powerFast_sound)

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXP10.map fun l => at1 l 0#32

/-- The core and the last rounding. -/
def outcome (x : W) : W := asif_mc_scale_df_pow2 (power (product x)) (scaleOf (product x))

/-- `exp10f` shifts `n` itself, not `n - n % 64`. -/
theorem shift_eq (n : W) : (n - (n &&& 63#32)).sshiftRight 6 = n.sshiftRight 6 := by
  apply BitVec.eq_of_toInt_eq
  have h := n.isLt
  have a : (n &&& 63#32).toNat = n.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have s : (n - (n &&& 63#32)).toNat = n.toNat - n.toNat % 64 := by
    rw [BitVec.toNat_sub, a]; omega
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, s]
  split <;> split <;> omega

/-- The tests before the core, in terms of the encoding. -/
theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (BitVec.ule 0x421a209b#32 x && BitVec.ule x 0x7f800000#32) =
      decide (0x421a209b ≤ x.toNat ∧ x.toNat ≤ 0x7f800000) ∧
    (BitVec.ult 0xc2349e35#32 x && BitVec.ule x 0xff800000#32) =
      decide (0xc2349e35 < x.toNat ∧ x.toNat ≤ 0xff800000) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x32000000#32 = decide (x.toNat % 2^31 < 0x32000000) := by
  have m := mag_eq x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.ult, m]; rfl
  · rw [BitVec.ule, BitVec.ule, Bool.decide_and]; rfl
  · rw [BitVec.ult, BitVec.ule, Bool.decide_and]; rfl
  · rw [BitVec.ult, m]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_exp10f_cr x = fadd x x := by
  obtain ⟨c1, -, -, -⟩ := tests x
  rw [decide_eq_true h] at c1
  unfold as_if_exp10f_cr
  dsimp only
  rw [c1, cond_t]

theorem of_infinity : as_if_exp10f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_exp10f_cr 0xff800000#32 = 0#32 := by decide +kernel

theorem of_large {x : W} (fx : finite x) (h : 0x421a209b ≤ x.toNat ∧ x.toNat ≤ 0x7f800000) :
    as_if_exp10f_cr x = 0x7f800000#32 := by
  have f := Exp.fields fx
  obtain ⟨c1, c2, -, -⟩ := tests x
  rw [decide_eq_false (by omega)] at c1
  rw [decide_eq_true h] at c2
  unfold as_if_exp10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_small {x : W} (fx : finite x) (h : 0xc2349e35 < x.toNat ∧ x.toNat ≤ 0xff800000) :
    as_if_exp10f_cr x = 0#32 := by
  have f := Exp.fields fx
  obtain ⟨c1, c2, c3, -⟩ := tests x
  rw [decide_eq_false (by omega)] at c1 c2
  rw [decide_eq_true h] at c3
  unfold as_if_exp10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

/-- Arguments near 0, zeros included. -/
theorem of_tiny {x : W} (h : x.toNat % 2^31 < 0x32000000) : as_if_exp10f_cr x = 0x3f800000#32 := by
  obtain ⟨c1, c2, c3, c4⟩ := tests x
  rw [decide_eq_false (by omega)] at c1 c2 c3
  rw [decide_eq_true h] at c4
  unfold as_if_exp10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (fx : finite x) (big : 0x32000000 ≤ x.toNat % 2^31)
    (hi : ¬(0x421a209b ≤ x.toNat ∧ x.toNat ≤ 0x7f800000))
    (lo : ¬(0xc2349e35 < x.toNat ∧ x.toNat ≤ 0xff800000)) (soft : x ∉ hardWords) :
    as_if_exp10f_cr x = outcome x := by
  have f := Exp.fields fx
  obtain ⟨c1, c2, c3, c4⟩ := tests x
  rw [decide_eq_false (by omega)] at c1 c4
  rw [decide_eq_false hi] at c2
  rw [decide_eq_false lo] at c3
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP10 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_EXP10 (BitVec.ofNat 32 k)) 1#32)) none) 27 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_EXP10 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 27).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_EXP10 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_exp10f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  dsimp only
  rw [Bool.cond_self, product_eq]
  unfold outcome
  generalize product x = t
  rw [show fmul (fneg (rintf (fmul t.hi 0x42800000#32))) 0x3c800000#32 = back t.hi from rfl, rest_eq]
  refine congr (congrArg asif_mc_scale_df_pow2 (power_eq ⟨get (rest t) 6, get (rest t) 8⟩
    ⟨at1 ASIF_EXP2_HI (toInt (whole t.hi) &&& 63#32), at1 ASIF_EXP2_LO (toInt (whole t.hi) &&& 63#32)⟩)) ?_
  exact (shift_eq (toInt (whole t.hi))).symm

/-! The skipped inputs. -/

/-- `ln 10` in units of `2^-100`. -/
def base : Nat := 2918873375210475425442079017697

noncomputable def argFast (x : W) (f : W → W → Bool) : Bool := runFast 7 9 reduction [x] 1 f

theorem argFast_eq (x : W) (f : W → W → Bool) : argFast x f = f (product x).hi (product x).lo := by
  have c : (reduction.map width).sum = 9 := by decide +kernel
  unfold argFast product
  rw [runFast_eq (n := 1) reduction _ rfl (by decide +kernel) (by simp [run_length, c])
    (by simp [run_length, c]), show [x].reverse = [x] from rfl]

/-- Skipped inputs of a run of `exp10f`. -/
noncomputable abbrev points (r : Run) (i n : Nat) : Bool := pointRange base hardWords argFast r i n

theorem point_sound {g : Nat} {s : Int} {x : W} (hx : wordOf g s = x) (soft : x ∉ hardWords)
    (h : pointOk base hardWords argFast g s = true) :
    ∃ c : Int, inCell (offset base g s c) = true ∧
      ∃ n : Int, (scaleOf (product x)).toInt = n/64 ∧
        pairOk (precise base g s c) (c/32) n (power (product x)).hi (power (product x)).lo = true := by
  simp only [pointOk, forceWord_eq, forceInt_eq, hx, argFast_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  obtain ⟨n, -, hk, ok⟩ := powerFast_sound h.2
  exact ⟨_, h.1, n, hk, ok⟩

/-- The table entries are right. -/
theorem entries_ok : (hardWords.all fun x => hardOk base x (as_if_exp10f_cr x)) = true := by
  decide +kernel

/-- The numerators that `hardOk` reads off the words. -/
theorem hard_shapes : (hardWords.all fun x =>
    let g := 150 - x.toNat % 2^31 / 2^23
    let m : Nat := 2^23 + x.toNat % 2^23
    decide (val x = (if 2^31 ≤ x.toNat then -(m : Int) else (m : Int))*2^(149-g))) = true := by
  decide +kernel

end AsIf.Exp10
