import AsIf.MathCore.Hypot1

/-!
The branches of `as_if_hypot1f_cr`, and the inputs that the sweep skips. The kernel runs the
arithmetic on each of them and compares the result with its two midpoints.
-/

namespace AsIf.Hypot1
open Alg Grid EFT EFT.Lane MathCore

set_option Elab.async false

def hardWords : List W := ASIF_HARD_HYPOT1.map fun l => at1 l 0#32

/-- The pair before the last rounding. -/
def core (x : W) : DF :=
  asif_sqrt_df2 (asif_df_add_f (asif_df_2prod (x &&& 0x7fffffff#32) (x &&& 0x7fffffff#32))
    0x3f800000#32)

theorem ordinary {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000)
    (soft : x ∉ hardWords) : as_if_hypot1f_cr x = fadd (core x).hi (core x).lo := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x45800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_HYPOT1 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_HYPOT1 (BitVec.ofNat 32 k)) 1#32)) none) 2 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_HYPOT1 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 2).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_HYPOT1 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_hypot1f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ (fadd (core x).hi (core x).lo)

/-- The same function, for the kernel. -/
noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_hypot1f_cr x)
    (forceWord (x &&& 0x7fffffff#32) fun a => twoProdF a a fun p => dfAddWordF p 0x3f800000#32 fun z =>
      dfSqrtF z fun r => addF r.hi r.lo fun w => w)

theorem fast_eq {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000) :
    fast x = as_if_hypot1f_cr x := by
  simp only [fast, forceWord_eq, twoProdF_eq, dfAddWordF_eq, dfSqrtF_eq, addF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f]
    exact (ordinary lo hi fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c).symm

/-- The table entries. -/
theorem entries_ok : hardWords.all (fun x => pointOk curve fast (decide (2^31 ≤ x.toNat)) false
    (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)) = true := by decide +kernel

theorem points_pos : pointsOk curve fast false false runs = true := by decide +kernel
theorem points_neg : pointsOk curve fast true false runs = true := by decide +kernel

/-- The points that are checked directly. -/
theorem point_of {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x45800000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip) :
    (as_if_hypot1f_cr x).toNat / 2^31 = 0 ∧
      pointBetween (curve (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23)
        ((as_if_hypot1f_cr x).toNat % 2^31) = true := by
  rw [← fast_eq lo hi]
  refine point_word (s := false) (by omega) ?_
  rcases h with h | ⟨u, hu, e, mem⟩
  · exact List.all_eq_true.mp entries_ok x h
  · rw [← e]
    cases decide (2^31 ≤ x.toNat)
    · exact List.all_eq_true.mp (List.all_eq_true.mp points_pos u hu) _ mem
    · exact List.all_eq_true.mp (List.all_eq_true.mp points_neg u hu) _ mem

/-! The other branches. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_hypot1f_cr x = fadd x x := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_hypot1f_cr
  dsimp only
  rw [c1, cond_t]

theorem of_infinity : as_if_hypot1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_hypot1f_cr 0xff800000#32 = 0x7f800000#32 := by decide +kernel

theorem of_small {x : W} (h : x.toNat % 2^31 < 0x39000000) :
    as_if_hypot1f_cr x = 0x3f800000#32 := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_hypot1f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_large {x : W} (h : 0x45800000 ≤ x.toNat % 2^31) (f : x.toNat % 2^31 < 0x7f800000) :
    as_if_hypot1f_cr x = x &&& 0x7fffffff#32 := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x45800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_hypot1f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

end AsIf.Hypot1
