import AsIf.Machine.Math64.Round
import AsIf.Machine.Math64.TrigPi
import AsIf.Machine.Math64.TrigPublic

/-!
What the proofs about `as_if_sinpi_cr` and `as_if_cospi_cr` share, and `as_if_tanpi_cr` in part: the
comparisons as the compilers write them, the half turns and their rest, and the end of the
functions.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range AsIf.Machine.Places

/-! ### Comparisons -/

section
variable {a c : W64} (na : isNaN64 a = false) (nc : isNaN64 c = false)
include na nc

/-- `a < c` from the flags of `vucomisd`. -/
theorem lt_test : (!dle a c || !(dlt c a || dlt a c)) = !dlt a c := by
  have l := @dlt_key a c
  have r := @dlt_key c a
  have e := @dle_key a c
  simp only [na, nc, true_and] at l r e
  cases h1 : dlt a c <;> cases h2 : dlt c a <;> cases h3 : dle a c <;>
    simp only [h1, h2, h3, Bool.false_eq_true, false_iff, true_iff] at l r e <;>
    first | rfl | omega

/-- `c <= a` from the flags of `fcmp`. -/
theorem ge_test : (dlt a c == (isNaN64 a || isNaN64 c)) = dle c a := by
  have l := @dlt_key a c
  have e := @dle_key c a
  rw [na, nc]
  simp only [na, nc, true_and] at l e
  cases h1 : dlt a c <;> cases h3 : dle c a <;>
    simp only [h1, h3, Bool.false_eq_true, false_iff, true_iff] at l e <;>
    first | rfl | omega

/-- `a != c` from the flags of `vucomisd`. -/
theorem ne_test : (dlt a c || dlt c a) = !deq a c := by
  rw [Round.deq_flags (by rw [na, nc]; rfl), Bool.not_not]
end

theorem nan_abs (a : W64) : isNaN64 (dabs a) = isNaN64 a := by
  unfold isNaN64
  rw [abs_toNat, Nat.mod_mod]

/-! ### Half turns -/

/-- The integer next to `|x|`, and what is left. -/
abbrev whole (x : W64) : W64 := drint (mag x)
abbrev part (x : W64) : W64 := dsub (mag x) (drint (mag x))

section
variable {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
include h

theorem mag_below : (mag x).toNat < 0x7ff0000000000000 := by
  have h := of_decide_eq_false h
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at h
  omega

theorem mag_in : In (mag x) (.num 0 (top - 1)) := by
  have l := mag_below h
  have k := key_eq (mag x)
  rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)] at k
  refine .of_key (nan_iff.mpr ⟨?_, ?_⟩) (by omega) ?_ <;> rw [k]
  · change (-0x7ff0000000000000 : Int) ≤ _; omega
  · change _ ≤ (0x7ff0000000000000 : Int); omega
  · change _ ≤ (0x7ff0000000000000 - 1 : Int); omega

theorem mag_num : isNaN64 (mag x) = false := (mag_in h).has.1

theorem mag_finite : Float64.finite (mag x) :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) (mag_below h)

/-- The rest is a number. -/
theorem part_num : isNaN64 (part x) = false := by
  have := mag_in h
  num64_range

variable (b : dle 0x4340000000000000#64 (mag x) = false)
include b

theorem part_in : Cuts 64 (whole x) ∧ In (part x) (.num (-0x3fe0000000000000) 0x3fe0000000000000) :=
  half_rest (mag_finite h) (mag_in h).has.2.1 b

theorem part_half : (dabs (part x)).toNat ≤ 0x3fe0000000000000 := by
  obtain ⟨-, l, u⟩ := (part_in h b).2.has
  have k := key_abs (part x)
  rw [abs_toNat]
  omega
end

/-- The bit of an odd integer, as a sign. -/
theorem odd_sign (k : W64) : (k &&& 1#64) <<< 63 = k <<< 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases e : i = 63
  · subst e; simp
  · simp [show i < 63 by omega]

theorem turns_big {y : W64} (b : dle 0x4340000000000000#64 y = true) :
    asif_m64_half_turns y = ⟨0#64, 0#64⟩ := by
  unfold asif_m64_half_turns; rw [b]; rfl

theorem turns_small {y : W64} (b : dle 0x4340000000000000#64 y = false) :
    asif_m64_half_turns y = ⟨dsub y (drint y), d2i64 (drint y) &&& 1#64⟩ := by
  unfold asif_m64_half_turns; rw [b]; rfl

/-- The rest as x86-64 clears it for a large argument. -/
theorem mask_on (w : W64) : (0#64 - bit64 (!false)) &&& w = w := by
  rw [show 0#64 - bit64 (!false) = BitVec.allOnes 64 by decide, BitVec.allOnes_and]

theorem mask_off (w : W64) : (0#64 - bit64 (!true)) &&& w = 0#64 := by
  rw [show 0#64 - bit64 (!true) = 0#64 by decide, BitVec.zero_and]

theorem xor_last (x p k : W64) : p ^^^ k ^^^ x = x ^^^ p ^^^ k := by
  rw [BitVec.xor_comm (p ^^^ k), BitVec.xor_assoc]

/-! ### `as_if_sinpi_cr` -/

theorem sinpi_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_sinpi_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_sinpi_cr; dsimp only; rw [h]; rfl

theorem sinpi_big {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = true) :
    limit (as_if_sinpi_cr · x) = x &&& 0x8000000000000000#64 :=
  limit_some fun n => by
    unfold as_if_sinpi_cr
    dsimp only
    rw [h, turns_big b, show deq (Sturn.mk 0#64 0#64).f 0#64 = true by decide +kernel]
    rfl

theorem sinpi_zero {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = false) (z : deq (part x) 0#64 = true) :
    limit (as_if_sinpi_cr · x) = x &&& 0x8000000000000000#64 :=
  limit_some fun n => by
    unfold as_if_sinpi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [z]
    rfl

/-- The guess, for a small angle or another one. -/
abbrev guessPi (g : W64) : Sguess :=
  cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_sinpi_guess 0#32 g)

theorem sinpi_ending {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = false) (z : deq (part x) 0#64 = false)
    (e : Ends (as_if_sinpi_cr · x)) :
    let g := dabs (part x)
    let r := guessPi g
    let sign := (x ^^^ part x ^^^ d2i64 (whole x) <<< 63) &&& 0x8000000000000000#64
    ((r.sure == 0#32) = true → Ends (asif_m64_sinpi_near · 0#32 g r.c) ∧
        limit (as_if_sinpi_cr · x) = sign ||| limit (asif_m64_sinpi_near · 0#32 g r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_sinpi_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_sinpi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [z, odd_sign, Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (sinpi_near_mono ..) e

/-! ### `as_if_cospi_cr` -/

theorem cospi_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_cospi_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_cospi_cr; dsimp only; rw [h]; rfl

theorem cospi_big {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = true) :
    limit (as_if_cospi_cr · x) = 0x3ff0000000000000#64 :=
  limit_some fun n => by
    unfold as_if_cospi_cr
    dsimp only
    rw [h, turns_big b, show dlt (dabs (Sturn.mk 0#64 0#64).f) 0x3e20000000000000#64 = true by
      decide +kernel]
    rfl

theorem cospi_small {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = false)
    (l : dlt (dabs (part x)) 0x3e20000000000000#64 = true) :
    limit (as_if_cospi_cr · x) = d2i64 (whole x) <<< 63 ||| 0x3ff0000000000000#64 :=
  limit_some fun n => by
    unfold as_if_cospi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [l, odd_sign]
    rfl

theorem cospi_ending {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
    (b : dle 0x4340000000000000#64 (mag x) = false)
    (l : dlt (dabs (part x)) 0x3e20000000000000#64 = false) (e : Ends (as_if_cospi_cr · x)) :
    let g := dabs (part x)
    let r := asif_m64_sinpi_guess 1#32 g
    let sign := d2i64 (whole x) <<< 63
    ((r.sure == 0#32) = true → Ends (asif_m64_sinpi_near · 1#32 g r.c) ∧
        limit (as_if_cospi_cr · x) = sign ||| limit (asif_m64_sinpi_near · 1#32 g r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_cospi_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_cospi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [l, odd_sign, Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (sinpi_near_mono ..) e

end AsIf.Machine.Math64.Trig
