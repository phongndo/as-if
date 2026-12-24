import AsIf.Machine.Math64.Tan
import AsIf.Machine.Math64.TrigPiPublic

/-!
What the proofs about `as_if_tan_cr` and `as_if_tanpi_cr` share. That the quotient of the sine and
the cosine is finite comes from the structure `Places`, which the error bounds in `real/` prove.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range AsIf.Machine.Places

/-! ### `as_if_tan_cr` -/

theorem tan_sign (x : W64) (t : Sangle) :
    (x ^^^ pack t <<< 31) &&& 0x8000000000000000#64 =
      (x ^^^ up t.q <<< 63) &&& 0x8000000000000000#64 :=
  top_congr (by rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, pack_bit t 0 (by decide)])

/-- The guess for the angle `u`. -/
abbrev guessTan (u : W64) : Sguess :=
  let t := asif_m64_quarter_turns 0#32 u
  asif_m64_tan_guess t.r.hi t.r.lo t.j

theorem tan_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_tan_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_tan_cr; dsimp only; rw [h]; rfl

section
variable {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
include h

theorem tan_small (l : BitVec.ult (mag x) 0x3e40000000000000#64 = true) :
    limit (as_if_tan_cr · x) = x :=
  limit_some fun n => by unfold as_if_tan_cr; dsimp only; rw [h, l]; rfl

theorem tan_range (l : BitVec.ult (mag x) 0x3e40000000000000#64 = false) :
    0x3e40000000000000 ≤ (mag x).toNat ∧ (mag x).toNat < 0x7ff0000000000000 :=
  ⟨Nat.not_lt.mp (of_decide_eq_false l), mag_below h⟩

theorem tan_ending (l : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (e : Ends (as_if_tan_cr · x)) :
    let r := guessTan (mag x)
    let sign := (x ^^^ up (asif_m64_quarter_turns 0#32 (mag x)).q <<< 63) &&& 0x8000000000000000#64
    ((r.sure == 0#32) = true → Ends (asif_m64_tan_near · (mag x) r.c) ∧
        limit (as_if_tan_cr · x) = sign ||| limit (asif_m64_tan_near · (mag x) r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_tan_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_tan_cr
    dsimp only
    rw [h, l, Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (tan_near_mono ..) e
end

/-! ### `as_if_tanpi_cr` -/

/-- A number that is not 1/2 has another code. -/
theorem below_half {g : W64} (le : g.toNat ≤ 0x3fe0000000000000)
    (n : deq g 0x3fe0000000000000#64 = false) : g.toNat < 0x3fe0000000000000 := by
  rcases Nat.lt_or_eq_of_le le with l | e
  · exact l
  · have e : g = 0x3fe0000000000000#64 := BitVec.eq_of_toNat_eq e
    rw [e] at n
    exact absurd n (by decide +kernel)

/-- A number that is not below `2^-60` has no smaller code. -/
theorem not_tiny {g : W64} (le : g.toNat ≤ 0x3fe0000000000000)
    (n : dlt g 0x3c30000000000000#64 = false) : 0x3c30000000000000 ≤ g.toNat := by
  refine Nat.not_lt.mp fun l => ?_
  have k := key_eq g
  rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)] at k
  have t : dlt g 0x3c30000000000000#64 = true := dlt_key.mpr ⟨(half_in le).has.1,
    by decide +kernel, by
      rw [k, show key 0x3c30000000000000#64 = 0x3c30000000000000 from rfl]; omega⟩
  rw [t] at n
  cases n

/-- The infinity of a pole, with its sign. -/
theorem pole_word (w : W64) : (w &&& 0x8000000000000000#64) + 0x7ff0000000000000#64 =
    w &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64 :=
  BitVec.add_eq_or_of_and_eq_zero _ _ (by
    rw [BitVec.and_assoc, show 0x8000000000000000#64 &&& 0x7ff0000000000000#64 = 0#64 by decide,
      BitVec.and_zero])

/-- Only the sign of a word that is shifted to the top. -/
theorem zero_word (x k : W64) : (x ^^^ k <<< 63) &&& 0x8000000000000000#64 =
    x &&& 0x8000000000000000#64 ^^^ k <<< 63 := by
  have m : ∀ i < 64, (0x8000000000000000#64).getLsbD i = decide (i = 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, m i hi,
    BitVec.getLsbD_shiftLeft]
  by_cases e : i = 63
  · subst e; simp
  · simp [e, show i < 63 by omega]

theorem tanpi_special {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = true) :
    limit (as_if_tanpi_cr · x) = dsub x x :=
  limit_some fun n => by unfold as_if_tanpi_cr; dsimp only; rw [h]; rfl

/-- The guess, for a small angle or another one. -/
abbrev guessTanpi (g : W64) : Sguess :=
  cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_tanpi_guess g)

theorem guess_tiny {g : W64} (c : dlt g 0x3c30000000000000#64 = true) :
    guessTanpi g = asif_m64_sinpi_tiny g := by
  unfold guessTanpi; rw [c, Bool.cond_true]

theorem guess_other {g : W64} (c : dlt g 0x3c30000000000000#64 = false) :
    guessTanpi g = asif_m64_tanpi_guess g := by
  unfold guessTanpi; rw [c, Bool.cond_false]

section
variable {x : W64} (h : BitVec.ule 0x7ff0000000000000#64 (mag x) = false)
include h

theorem tanpi_big (b : dle 0x4340000000000000#64 (mag x) = true) :
    limit (as_if_tanpi_cr · x) = x &&& 0x8000000000000000#64 :=
  limit_some fun n => by
    unfold as_if_tanpi_cr
    dsimp only
    rw [h, turns_big b, show deq (Sturn.mk 0#64 0#64).f 0#64 = true by decide +kernel]
    show some ((x ^^^ 0#64 <<< 63) &&& _) = _
    rw [BitVec.zero_shiftLeft, BitVec.xor_zero]

variable (b : dle 0x4340000000000000#64 (mag x) = false)
include b

theorem tanpi_zero (z : deq (part x) 0#64 = true) : limit (as_if_tanpi_cr · x) =
    x &&& 0x8000000000000000#64 ^^^ d2i64 (whole x) <<< 63 :=
  limit_some fun n => by
    unfold as_if_tanpi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [z, odd_sign, zero_word]
    rfl

variable (z : deq (part x) 0#64 = false)
include z

theorem tanpi_pole (p : deq (dabs (part x)) 0x3fe0000000000000#64 = true) :
    limit (as_if_tanpi_cr · x) =
      (x ^^^ part x) &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64 :=
  limit_some fun n => by
    unfold as_if_tanpi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [z, p]
    rfl

theorem tanpi_ending (p : deq (dabs (part x)) 0x3fe0000000000000#64 = false)
    (e : Ends (as_if_tanpi_cr · x)) :
    let g := dabs (part x)
    let r := guessTanpi g
    let sign := (x ^^^ part x) &&& 0x8000000000000000#64
    ((r.sure == 0#32) = true → Ends (asif_m64_tanpi_near · g r.c) ∧
        limit (as_if_tanpi_cr · x) = sign ||| limit (asif_m64_tanpi_near · g r.c)) ∧
      ((r.sure == 0#32) = false → limit (as_if_tanpi_cr · x) = sign ||| r.c) :=
  ending (fun n => by
    unfold as_if_tanpi_cr
    dsimp only
    rw [h, turns_small b]
    dsimp only
    rw [z, p, Bool.cond_false, Bool.cond_false, Bool.cond_false]
    exact congrArg (cond _ _) (match_bind _ _)) (tanpi_near_mono ..) e
end

end AsIf.Machine.Math64.Trig
