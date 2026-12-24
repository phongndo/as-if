import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Exps
import AsIf.MathCore.Source

/-!
Bounds of `asif_exp_df_scaled` for an argument from -20 to 5, for functions that apply it to its own
result: the pair is at most `2^10` in absolute value, and the exponent is at most 7. So the scaled
result is an argument that the function takes.
-/

namespace AsIf.Machine.ExpRange

open AsIf.MathCore Range32

open Lean Meta Elab Tactic in
/-- Proves `Span.Is e S`, with the set of a word in `e` cut into parts if needed. -/
local elab "in_parts" : tactic => withMainContext do
  let g ← getMainGoal
  let (``Span.Is, #[e, S]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "no set"
  let some p ← Cases.spanIn e (← Cases.setOf S) | throwError "the parts do not suffice"
  g.assign p
  replaceMainGoal []

theorem table (j : W) (h : j.toNat < 64) :
    Span.Is (at1 ASIF_EXP2_HI j) [(0x3f800000, 0x3fffffff)] ∧
      Span.Is (at1 ASIF_EXP2_LO j) [(0, 0x35000000), (0x80000000, 0xb5000000)] := by
  have t : ∀ n < 64, Span.mem (ASIF_EXP2_HI.getD n 0).toNat [(0x3f800000, 0x3fffffff)] = true ∧
      Span.mem (ASIF_EXP2_LO.getD n 0).toNat [(0, 0x35000000), (0x80000000, 0xb5000000)] = true :=
    by decide +kernel
  exact t _ h

theorem low_six (k : W) : (k &&& 63#32).toNat < 64 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- An argument of the function. -/
abbrev Arg (v : W) : Prop := Span.Is v [(0, 0x40a00000), (0x80000000, 0xc1a00000)]

variable {v : W}

theorem pair (h : Arg v) :
    Span.Is (asif_exp_df_scaled ⟨v, 0#32⟩).fst.hi [(0, 0x44800000), (0x80000000, 0xc4800000)] ∧
      Span.Is (asif_exp_df_scaled ⟨v, 0#32⟩).fst.lo
        [(0, 0x44800000), (0x80000000, 0xc4800000)] := by
  unfold Arg at h
  unfold asif_exp_df_scaled
  dsimp only
  have t := table _ (low_six (toInt (rintf (fmul
    (asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨v, 0#32⟩).hi 0x42800000#32))))
  generalize at1 ASIF_EXP2_HI _ = a at t ⊢
  generalize at1 ASIF_EXP2_LO _ = b at t ⊢
  obtain ⟨ta, tb⟩ := t
  constructor <;> in_parts

/-- `2^k` for the exponent `k` of the function. -/
theorem power_word {k : W} (h : -2000 ≤ k.toInt ∧ k.toInt ≤ 511) :
    Span.Is ((k - (k &&& 63#32)).sshiftRight 6 <<< 23 + 0x3f800000#32)
      [(0x2f800000, 0x43000000)] := by
  rw [Math32.Exps.shift_index]
  generalize e : k.sshiftRight 6 = q
  have q0 : q.toInt = k.toInt / 64 := by
    rw [← e, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have q1 := BitVec.toInt_eq_toNat_cond q
  have lt := q.isLt
  unfold Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change 0x2f800000 ≤ (q.toNat * 8388608 % 4294967296 + 0x3f800000) % 4294967296 ∧
    (q.toNat * 8388608 % 4294967296 + 0x3f800000) % 4294967296 ≤ 0x43000000
  split at q1 <;> omega

theorem power_half {k : W} (h : -2000 ≤ k.toInt ∧ k.toInt ≤ 511) :
    Span.Is ((k - (k &&& 63#32)).sshiftRight 6 <<< 23 + 0x3f000000#32)
      [(0x2f000000, 0x42800000)] := by
  rw [Math32.Exps.shift_index]
  generalize e : k.sshiftRight 6 = q
  have q0 : q.toInt = k.toInt / 64 := by
    rw [← e, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have q1 := BitVec.toInt_eq_toNat_cond q
  have lt := q.isLt
  unfold Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change 0x2f000000 ≤ (q.toNat * 8388608 % 4294967296 + 0x3f000000) % 4294967296 ∧
    (q.toNat * 8388608 % 4294967296 + 0x3f000000) % 4294967296 ≤ 0x42800000
  split at q1 <;> omega

open Lean Meta Elab Tactic in
/-- Proves `Word32.Signed x y e`. -/
local elab "by_signed" : tactic => withMainContext do
  let g ← getMainGoal
  let (``Word32.Signed, #[x, y, e]) := (← instantiateMVars (← g.getType)).getAppFnArgs |
    throwError "no range"
  let (h, l, u) ← Cases.find (Cases.signed e)
  let p ← mkDecideProof (← mkAppM ``LE.le #[x, toExpr l])
  let q ← mkDecideProof (← mkAppM ``LE.le #[toExpr u, y])
  g.assign (← mkAppM ``Word32.Signed.wider #[h, p, q])
  replaceMainGoal []

theorem power (h : Arg v) :
    Span.Is ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      [(0x2f800000, 0x43000000)] := by
  unfold Arg at h
  unfold asif_exp_df_scaled
  dsimp only
  refine power_word (show Word32.Signed (-2000) 511 _ from ?_)
  by_signed

theorem half (h : Arg v) :
    Span.Is ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f000000#32)
      [(0x2f000000, 0x42800000)] := by
  unfold Arg at h
  unfold asif_exp_df_scaled
  dsimp only
  refine power_half (show Word32.Signed (-2000) 511 _ from ?_)
  by_signed

/-! ### The products with `2^(k-1)` are numbers -/

theorem half_number {u s : W} (hu : Span.Is u [(0, 0x44800000), (0x80000000, 0xc4800000)])
    (hs : Span.Is s [(0x2f000000, 0x42800000)]) :
    isNaN32 (fmul u s) = false ∧ isNaN32 (fmul s u) = false := by
  have a : Span.Is (fmul u s) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by in_parts
  have b : Span.Is (fmul s u) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by in_parts
  exact ⟨a.number (by decide), b.number (by decide)⟩
theorem half_hi (h : Span.Is v [(0, 0x40a00000), (0x80000000, 0xc1a00000)]) :
    isNaN32 (fmul (asif_exp_df_scaled ⟨v, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f000000#32)) = false ∧
    isNaN32 (fmul ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f000000#32)
      (asif_exp_df_scaled ⟨v, 0#32⟩).fst.hi) = false := half_number (pair h).1 (half h)
theorem half_lo (h : Span.Is v [(0, 0x40a00000), (0x80000000, 0xc1a00000)]) :
    isNaN32 (fmul (asif_exp_df_scaled ⟨v, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f000000#32)) = false ∧
    isNaN32 (fmul ((asif_exp_df_scaled ⟨v, 0#32⟩).snd <<< 23 + 0x3f000000#32)
      (asif_exp_df_scaled ⟨v, 0#32⟩).fst.lo) = false := half_number (pair h).2 (half h)

theorem arg_neg {x : W} (h : Span.Is x [(0, 0x41a00000), (0x80000000, 0xc0a00000)]) :
    Arg (fneg x) := by
  unfold Arg
  in_parts

/-! ### The products with `2^k`, in the forms that the code and the definition have -/

section
variable {u s : W} (hu : Span.Is u [(0, 0x44800000), (0x80000000, 0xc4800000)])
  (hs : Span.Is s [(0x2f800000, 0x43000000)])
include hu hs
theorem form0 : Span.Is (fmul u s) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
theorem form1 : Span.Is (fmul s u) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
theorem form2 : Span.Is (fneg (fmul u s)) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
theorem form3 : Span.Is (fneg (fmul s u)) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
theorem form4 : Span.Is (fnmul u s) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
theorem form5 : Span.Is (fnmul s u) [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  in_parts
end

section
variable {x : W} (h : Span.Is x [(0, 0x41a00000), (0x80000000, 0xc0a00000)])
include h
theorem hi0 : Span.Is (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form0 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi0_number : isNaN32
    (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)) = false :=
  Span.Is.number (hi0 h) (by decide)
theorem hi1 : Span.Is (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi)
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form1 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi1_number : isNaN32
    (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi) = false :=
  Span.Is.number (hi1 h) (by decide)
theorem hi2 : Span.Is (fneg (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form2 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi2_number : isNaN32
    (fneg (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))) = false :=
  Span.Is.number (hi2 h) (by decide)
theorem hi3 : Span.Is (fneg (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form3 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi3_number : isNaN32
    (fneg (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi)) = false :=
  Span.Is.number (hi3 h) (by decide)
theorem hi4 : Span.Is (fnmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form4 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi4_number : isNaN32
    (fnmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)) = false :=
  Span.Is.number (hi4 h) (by decide)
theorem hi5 : Span.Is (fnmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi)
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form5 (pair (arg_neg h)).1 (power (arg_neg h))
theorem hi5_number : isNaN32
    (fnmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.hi) = false :=
  Span.Is.number (hi5 h) (by decide)
theorem lo0 : Span.Is (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form0 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo0_number : isNaN32
    (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)) = false :=
  Span.Is.number (lo0 h) (by decide)
theorem lo1 : Span.Is (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo)
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form1 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo1_number : isNaN32
    (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo) = false :=
  Span.Is.number (lo1 h) (by decide)
theorem lo2 : Span.Is (fneg (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form2 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo2_number : isNaN32
    (fneg (fmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))) = false :=
  Span.Is.number (lo2 h) (by decide)
theorem lo3 : Span.Is (fneg (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form3 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo3_number : isNaN32
    (fneg (fmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo)) = false :=
  Span.Is.number (lo3 h) (by decide)
theorem lo4 : Span.Is (fnmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32))
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form4 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo4_number : isNaN32
    (fnmul (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo
      ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)) = false :=
  Span.Is.number (lo4 h) (by decide)
theorem lo5 : Span.Is (fnmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo)
    [(0, 0x4a800000), (0x80000000, 0xca800000)] :=
  form5 (pair (arg_neg h)).2 (power (arg_neg h))
theorem lo5_number : isNaN32
    (fnmul ((asif_exp_df_scaled ⟨fneg x, 0#32⟩).snd <<< 23 + 0x3f800000#32)
      (asif_exp_df_scaled ⟨fneg x, 0#32⟩).fst.lo) = false :=
  Span.Is.number (lo5 h) (by decide)
end

end AsIf.Machine.ExpRange
