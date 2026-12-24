import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.DefinedRound
import AsIf.Math64.Defined.HyperSide

/-!
C defines every operation of `kernels/math64/hyper_side.h`, for all arguments. The number of limbs
starts at `2^26 + 4` or below and doubles, and `asif_m64_more` stops the program before a size can
overflow.
-/

namespace AsIf.Math64.Defined

variable {n : Nat} {r w z p : List W64}

/-! ## Lengths -/

@[simp] theorem ln_two_sum_length (p : List W64) (n : Nat) :
    (asif_m64_ln_two_sum p n).length = p.length := by simp [asif_m64_ln_two_sum]

@[simp] theorem ln_two_length (p : List W64) (n : Nat) :
    (asif_m64_ln_two p n).length = p.length := by
  unfold asif_m64_ln_two
  cases Nat.ble n 8 <;> simp

@[simp] theorem ln_split_length (r : List W64) (n : Nat) :
    (asif_m64_ln_split r n).2.length = r.length := by simp [asif_m64_ln_split]

@[simp] theorem exp_limbs_length (w r : List W64) (minus : W) (n : Nat) :
    (asif_m64_exp_limbs w r minus n).length = w.length := by
  unfold asif_m64_exp_limbs
  cases minus != 0#32 <;> simp

@[simp] theorem hyper_level_length (z : List W64) (zm : W64) (ze k : W) (n : Nat) :
    (asif_m64_hyper_level z zm ze k n).length = z.length := by simp [asif_m64_hyper_level]

/-! ## Conditions -/

theorem ln_two_sum_defined (hp : p.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_ln_two_sum_defined p n = true := by
  unfold asif_m64_ln_two_sum_defined
  defined
  refine loopD_true (fun t : List W64 × List W64 => t.1.length = n ∧ t.2.length = n) (by simp [hp])
    ?_
  rintro k hk t ⟨h, h'⟩
  constructor <;> defined

theorem ln_two_defined (hp : p.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_ln_two_defined p n = true := by
  unfold asif_m64_ln_two_defined
  cases e : Nat.ble n 8
  · exact ln_two_sum_defined hp h1 hn
  · have le := Nat.ble_eq.mp e
    have table : ASIF_M64_LN2.length = 8 := rfl
    defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine ln_two_defined ?_ ?_ ?_)

theorem ln_split_defined (hr : r.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_ln_split_defined r n = true := by
  unfold asif_m64_ln_split_defined
  defined

/-- The multiple of `ln 2` is small for every array. -/
theorem ln_split_lt (r : List W64) (n : Nat) : (asif_m64_ln_split r n).1.toNat < 4096 := by
  unfold asif_m64_ln_split
  dsimp only
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

theorem exp_limbs_defined (minus : W) (hw : w.length = n) (hr : r.length = n) (h1 : 1 ≤ n)
    (hn : n < 2^57) : asif_m64_exp_limbs_defined w r minus n = true := by
  unfold asif_m64_exp_limbs_defined
  cases minus != 0#32
  all_goals
    defined
    · refine loopD_true (fun t : List W64 × List W64 × List W64 => t.1.length = n ∧
        t.2.1.length = 2 * n ∧ t.2.2.length = n) (by simp [hw]) ?_
      rintro k hk t ⟨h, h', h''⟩
      constructor <;> defined
    · refine loopD_true (fun t : List W64 × List W64 × List W64 => t.1.length = n ∧
        t.2.1.length = n ∧ t.2.2.length = 2 * n) ⟨?_, by simp [hw], by simp⟩ ?_
      · refine loop_keep (fun t : List W64 × List W64 × List W64 => t.1.length = n) (by simp) ?_
        intro k hk t h
        defined
      · rintro k hk t ⟨h, h', h''⟩
        constructor <;> defined

theorem hyper_level_defined (zm : W64) (ze : W) {k : W} (hk : k.toNat < 4096)
    (hz : z.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_hyper_level_defined z zm ze k n = true := by
  have s : (!(BitVec.ssubOverflow k 2#32)) = true := by
    have a := toInt_small (a := k) (by omega)
    have b : (2#32).toInt = 2 := rfl
    exact sub_iff.mpr (by omega)
  unfold asif_m64_hyper_level_defined
  rw [s, Bool.true_and]
  exact dyadic_defined _ _ (by omega) h1 (by omega)

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine ln_split_defined ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine exp_limbs_defined _ ?_ ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) =>
    `(tactic| with_reducible refine hyper_level_defined _ _ ?_ ?_ ?_ ?_)

theorem hyper_side_defined (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) (h1 : 1 ≤ n)
    (hn : n < 2^57) : asif_m64_hyper_side_defined kind m s zm ze n = true := by
  have lt := fun r => ln_split_lt r n
  have zero : (0#32).toNat < 4096 := by decide
  unfold asif_m64_hyper_side_defined
  cases BitVec.ult 3#32 kind <;> cases kind == 0#32 <;> cases kind == 2#32 <;>
    cases kind == 3#32 <;>
    simp only [Bool.or_true, Bool.or_false] <;> defined

/-- **`asif_m64_hyper_above` executes no undefined operation**, for all arguments. -/
theorem hyper_above_defined (fuel : Nat) (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) :
    asif_m64_hyper_above_defined fuel kind m s zm ze = true := by
  unfold asif_m64_hyper_above_defined
  dsimp only
  generalize cond (BitVec.ult (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32) s) s
    (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32) = low
  have q : (udiv low 64#32).toNat < 2^26 := by
    rw [udiv, BitVec.toNat_udiv, show (64#32).toNat = 64 from rfl]
    omega
  rw [size (by omega), Bool.true_and]
  refine searchD_true (fun n => 1 ≤ n ∧ n < 2^55) (by omega)
    (fun n h => hyper_side_defined kind m s zm ze h.1 (by omega)) ?_
  intro go h n hn
  cases e : stops n
  · have : ¬ 2^54 ≤ n := fun h => by rw [stops_iff.mpr h] at e; cases e
    exact h _ (by omega)
  · rfl

end AsIf.Math64.Defined
