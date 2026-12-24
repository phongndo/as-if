import AsIfReal.Math64.Sin
import AsIfReal.Math64.TanCore
import AsIf.Math64.Source.Tan

/-!
**`as_if_tan_cr` rounds `tan x` correctly for every binary64 `x`**: `tan_correct` for the finite
ones but the zeros, `tan_zeros`, and `tan_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Tan
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineSign
open TrigSide (argument)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x u : W64}

/-! Small arguments -/

/-- The first cell after a number is wider than `2^-54` of it. -/
theorem nearest_above {V : ℝ} {i : ℕ} (hi : i < Format.binary64.inf)
    (lo : point .binary64 i ≤ V) (up : V ≤ point .binary64 i * (1 + 1/2^54)) :
    Nearest .binary64 V i := by
  have g := half_gap (f := .binary64) (2*i)
  rw [half_even, half_odd, show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow,
    Nat.cast_ofNat] at g
  have above : V < cut .binary64 i := by
    generalize cut .binary64 i = C at *
    generalize point .binary64 i = P at *
    norm_num at g up ⊢
    linarith
  exact (nearest_of_side hi lo (above.trans (cut_lt_point (Nat.lt_succ_self i))).le).2.1 above

/-- Below `2^-27` the tangent is closer to `x` than to the number after it. -/
theorem small (nz : real64 x ≠ 0) (h : x.toNat % 2^63 < 0x3e40000000000000) :
    Rounds64 (tan (real64 x)) x := by
  obtain ⟨c, -, -⟩ := real64_code x
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  have X1 : |real64 x| ≤ 1/2^27 := by
    obtain ⟨-, b⟩ := real64_power (w := 0x3e40000000000000#64) (b := 996) (by decide) (by norm_num)
      (by norm_num)
    rw [real64_pos (by decide),
      show (0x3e40000000000000#64).toNat = 0x3e40000000000000 from rfl,
      show (2:ℝ)^(((996:ℕ):ℤ) - 1023) = 1/2^27 by norm_num] at b
    have := point_le (f := .binary64) h.le
    rwa [b, ← c] at this
  have m0 : 0 < x.toNat % 2^63 := by
    by_contra z
    rw [Nat.eq_zero_of_not_pos z, point_zero] at c
    exact X0.ne' c
  have near : Nearest .binary64 (tan |real64 x|) (x.toNat % 2^63) := by
    have finite : x.toNat % 2^63 < Format.binary64.inf :=
      lt_trans h (by decide +kernel)
    refine nearest_above finite ?_ ?_ <;> rw [← c]
    · exact (lt_tan X0 (by linarith [pi_gt_three])).le
    · refine (TanCore.tan_upper X0 (by linarith)).trans ?_
      have : |real64 x|^2 ≤ (1/2^27)^2 := by gcongr
      gcongr
      exact this.trans (by norm_num)
  have T0 : 0 < tan |real64 x| :=
    tan_pos_of_pos_of_lt_pi_div_two X0 (by linarith [pi_gt_three])
  have s := real64_sign m0
  have xl := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^63) with p | n
  · rw [abs_of_pos (s.1 p)] at near T0
    rw [Nat.mod_eq_of_lt p] at near
    exact .inl ⟨T0, near⟩
  · rw [abs_of_neg (s.2 n), tan_neg] at near T0
    refine .inr ⟨by linarith, n, ?_⟩
    rwa [show x.toNat - Format.binary64.sign = x.toNat % 2^63 by
      rw [show Format.binary64.sign = 2^63 from rfl]; omega]

/-! From the argument to the guess and the sign -/

/-- An odd number of quarter turns before an angle turns the tangent around. -/
theorem tan_turns {X B : ℝ} {M : ℤ} {q : ℕ} (hq : M % 4 = q) (e : X = M*(π/2) + B) :
    tan X = cond (decide (q % 2 = 1)) (-tan (if q % 2 = 1 then π/2 - B else B))
      (tan (if q % 2 = 1 then π/2 - B else B)) := by
  rcases Int.emod_two_eq_zero_or_one M with h | h
  · have m : (M:ℝ) = 2*((M/2 : ℤ) : ℝ) := by
      exact_mod_cast (show M = 2*(M/2) by omega)
    rw [ite_eq_right (by omega), decide_eq_false (by omega), Bool.cond_false, e, m,
      show 2*((M/2 : ℤ) : ℝ)*(π/2) + B = B + (M/2 : ℤ)*π by ring, tan_add_int_mul_pi]
  · have m : (M:ℝ) = 2*((M/2 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (show M = 2*(M/2) + 1 by omega)
    rw [ite_eq_left (by omega), decide_eq_true (by omega), Bool.cond_true, e, m,
      show (2*((M/2 : ℤ) : ℝ) + 1)*(π/2) + B = -(π/2 - B) + π + (M/2 : ℤ)*π by ring,
      tan_add_int_mul_pi, tan_add_pi, tan_neg]

/-- The sign of an odd number of quarter turns. -/
theorem turn_bit (q : W) : isNeg (BitVec.setWidth 64 q <<< 63) = decide (q.toNat % 2 = 1) := by
  have := q.isLt
  rw [isNeg, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth]
  exact decide_eq_decide.mpr (by omega)

/-- The part of the program that ends with a guess. -/
theorem turn (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let t := asif_m64_quarter_turns 0#32 u
    ∃ T, 0 < T ∧ T < 2^64 ∧ tan (real64 u) = cond (decide (t.q.toNat % 2 = 1)) (-T) T ∧
      DdRound.Right T (asif_m64_tan_guess t.r.hi t.r.lo t.j) := by
  intro t
  have real := quarter_turns_ends (cosine := 0#32) (by decide) lo hi
  have ht : t = asif_m64_quarter_turns 0#32 u := rfl
  rw [← ht] at real
  clear_value t
  obtain ⟨M, B, x, B0, B1, hq, hj, f1, f2, r1, r2, r0, r3, near⟩ := real
  rw [show (0#32 : W).toNat = 0 from rfl, Nat.cast_zero, zero_mul, add_zero] at x
  have w := tan_turns hq x
  obtain ⟨A, hA⟩ : ∃ A, A = if t.q.toNat % 2 = 1 then π/2 - B else B := ⟨_, rfl⟩
  have p := pi_pos
  have A0 : 1/2^64*(π/2) ≤ A := by rw [hA]; split <;> linarith
  have A1 : A ≤ (1 - 1/2^64)*(π/2) := by rw [hA]; split <;> linarith
  simp only [← hA] at near w
  have pos : 0 < A := lt_of_lt_of_le (by positivity) A0
  have top : A < π/2 := lt_of_le_of_lt A1 (by linarith [show 0 < 1/2^64*(π/2) by positivity])
  exact ⟨tan A, tan_pos_of_pos_of_lt_pi_div_two pos top, TanCore.tan_below pos.le A1, w,
    TanCore.tan_right hj f1 f2 r1 r2 r0 r3 pos.le top.le near.1 near.2⟩

/-! From the guess to the result -/

/-- The exact step, for a value between two neighbors. -/
theorem near_spec {T : ℝ} (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) (hT : T = |tan (real64 u)|) (T1 : T < 2^64)
    {r : Sguess} (h : DdRound.Right T r) (s : r.sure = 0#32) :
    ∃ n y, Nearest64 T y ∧ ∀ fuel ≥ n, asif_m64_tan_near fuel u r.c = some y := by
  obtain ⟨hc, l, -⟩ := h.2 s
  obtain ⟨m54, cut⟩ := TanCore.mid_args hc (l.trans T1)
  have form (fuel : ℕ) : asif_m64_tan_near fuel u r.c =
      match asif_m64_tan_above fuel ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
        (cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52)))
          (BitVec.setWidth 32 (u >>> 52) - 1022#32) 0#32)
        (cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52))) 0#32
          (1022#32 - BitVec.setWidth 32 (u >>> 52)))
        ((asif_m64_mid r.c).m >>> 10) ((0#32 - (asif_m64_mid r.c).e) &&& 2047#32) with
      | none => none
      | some side => some (r.c + BitVec.setWidth 64 side) := rfl
  simp only [form]
  obtain ⟨m0, m53, d31, arg⟩ := SinCos.word_argument lo hi
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  generalize cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52)))
    (BitVec.setWidth 32 (u >>> 52) - 1022#32) 0#32 = up at *
  generalize cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52))) 0#32
    (1022#32 - BitVec.setWidth 32 (u >>> 52)) = down at *
  obtain ⟨n, all⟩ := tan_above_ends m up down ((asif_m64_mid r.c).m >>> 10)
    ((0#32 - (asif_m64_mid r.c).e) &&& 2047#32) m0 m53 d31 m54
  rw [arg, cut, ← hT] at all
  have ne : T ≠ AsIfReal.Math64.cut .binary64 r.c.toNat := by
    have ne : ∀ a b : ℤ, tan (real64 u) ≠ a * 2^b := by
      intro a b
      rw [← arg, TrigSide.argument_dyadic]
      exact tan_ne_dyadic _ _ (by omega)
    rw [hT, ← cut, TrigSide.dyadic_nat, mul_left_comm, ← zpow_natCast (2:ℝ) 10,
      ← zpow_add₀ (by norm_num)]
    intro q
    rcases abs_choice (tan (real64 u)) with h | h <;> rw [h] at q
    · exact ne _ _ q
    · exact ne _ _ ((neg_eq_iff_eq_neg.mp q).trans (by rw [← neg_mul, ← Int.cast_neg]))
  exact ⟨n, _, h.side s ne rfl, fun fuel hf => by rw [all fuel hf]⟩

/-! The program -/

/-- The test for a small argument. -/
theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e40000000000000#64 = true ↔
    x.toNat % 2^63 < 0x3e40000000000000 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]; rfl

/-- The program for any three parts: with unknown parts, Lean cannot try to evaluate them. -/
def program (Q : W → W64 → Sangle) (R : W64 → W64 → W → Sguess)
    (N : ℕ → W64 → W64 → Option W64) (fuel : ℕ) (x : W64) : Option W64 :=
  let u : W64 := dabs x
  cond (BitVec.ule 0x7ff0000000000000#64 u) (some (dsub x x)) <|
  cond (BitVec.ult u 0x3e40000000000000#64) (some x) <|
  let t : Sangle := Q 0#32 u
  let sign : W64 := (x ^^^ (BitVec.setWidth 64 t.q <<< 63)) &&& 0x8000000000000000#64
  let r : Sguess := R t.r.hi t.r.lo t.j
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel u r.c with
  | none => none
  | some c => some (sign ||| c)

theorem program_eq (fuel : ℕ) (x : W64) : as_if_tan_cr fuel x =
    program asif_m64_quarter_turns asif_m64_tan_guess asif_m64_tan_near fuel x := rfl

variable {Q : W → W64 → Sangle} {R : W64 → W64 → W → Sguess} {N : ℕ → W64 → W64 → Option W64}
  {fuel : ℕ}

theorem program_special (h : ¬ finite x) :
    program Q R N fuel x = some 0x7ff8000000000000#64 := by
  simp only [program, special_test h, Bool.cond_true, dsub_self_special h]

theorem program_small (fx : finite x) (h : x.toNat % 2^63 < 0x3e40000000000000) :
    program Q R N fuel x = some x := by
  simp only [program, finite_test fx, (small_test x).mpr h, Bool.cond_false, Bool.cond_true]

theorem program_large {t : Sangle} {r : Sguess} {y : W64} (fx : finite x)
    (h : ¬ x.toNat % 2^63 < 0x3e40000000000000) (ht : Q 0#32 (dabs x) = t)
    (hr : R t.r.hi t.r.lo t.j = r)
    (cases : ((r.sure != 0#32) = true ∧ y = r.c) ∨
      ((r.sure != 0#32) = false ∧ N fuel (dabs x) r.c = some y)) :
    program Q R N fuel x =
      some (((x ^^^ (BitVec.setWidth 64 t.q <<< 63)) &&& 0x8000000000000000#64) ||| y) := by
  simp only [program, finite_test fx, Bool.eq_false_iff.mpr (mt (small_test x).mp h),
    Bool.cond_false, ht, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [c, Bool.cond_true, e]
  · rw [c, Bool.cond_false, e]

/-- **`as_if_tan_cr` returns the rounding of `tan x`** for every finite `x` but the zeros, for every
large enough number of steps. -/
theorem _root_.AsIfReal.Math64.tan_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (tan (real64 x)) y ∧ ∀ fuel ≥ n, as_if_tan_cr fuel x = some y := by
  by_cases s : x.toNat % 2^63 < 0x3e40000000000000
  · refine ⟨0, x, small nz s, fun _ _ => ?_⟩
    rw [program_eq, program_small fx s]
  · have lo : 0x3e40000000000000 ≤ (dabs x).toNat := by rw [dabs_toNat]; omega
    have hi : (dabs x).toNat < 0x7ff0000000000000 := by rw [dabs_toNat]; exact fx
    obtain ⟨T, T0, T1, value, right⟩ := turn lo hi
    have hT : T = |tan (real64 (dabs x))| := by
      rw [value]
      cases decide ((asif_m64_quarter_turns 0#32 (dabs x)).q.toNat % 2 = 1)
      · exact (abs_of_pos T0).symm
      · rw [Bool.cond_true, abs_neg, abs_of_pos T0]
    obtain ⟨t, ht⟩ : ∃ t, t = asif_m64_quarter_turns 0#32 (dabs x) := ⟨_, rfl⟩
    rw [← ht] at value right
    obtain ⟨r, hr⟩ : ∃ r, r = asif_m64_tan_guess t.r.hi t.r.lo t.j := ⟨_, rfl⟩
    rw [← hr] at right
    obtain ⟨n, y, near, cases⟩ : ∃ n y, Nearest64 T y ∧ (((r.sure != 0#32) = true ∧ y = r.c) ∨
        ((r.sure != 0#32) = false ∧ ∀ fuel ≥ n, asif_m64_tan_near fuel (dabs x) r.c = some y)) := by
      by_cases c : r.sure = 0#32
      · obtain ⟨n, y, near, all⟩ := near_spec lo hi hT T1 right c
        exact ⟨n, y, near, .inr ⟨by rw [c, bne_self_eq_false], all⟩⟩
      · exact ⟨0, r.c, right.1 c, .inl ⟨bne_iff_ne.mpr c, rfl⟩⟩
    have result := signed T0 near (isNeg (x ^^^ (BitVec.setWidth 64 t.q <<< 63)))
    have total : tan (real64 x) = cond (isNeg (x ^^^ (BitVec.setWidth 64 t.q <<< 63))) (-T) T := by
      have value : tan |real64 x| = cond (decide (t.q.toNat % 2 = 1)) (-T) T := by
        rw [← real64_dabs]; exact value
      rw [neg_xor, turn_bit]
      conv_lhs => rw [real_sign x]
      cases isNeg x
      · rw [Bool.cond_false, value, Bool.false_xor]
      · rw [Bool.cond_true, tan_neg, value]
        cases decide (t.q.toNat % 2 = 1) <;> simp
    rw [← sign_word, ← total] at result
    refine ⟨n, _, result, fun fuel hf => ?_⟩
    rw [program_eq]
    exact program_large fx s ht.symm hr.symm (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)

/-- A zero gives itself: `tan 0 = 0` and `tan(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.tan_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_tan_cr fuel x = some x := by
  have m0 : x.toNat % 2^63 = 0 := by
    by_contra n
    have s := real64_sign (Nat.pos_of_ne_zero n)
    rcases Nat.lt_or_ge x.toNat (2^63) with l | l
    · exact (s.1 l).ne' h
    · exact (s.2 l).ne h
  have fx : finite x := by
    show x.toNat % 2^63 < 0x7ff0000000000000
    omega
  rw [program_eq, program_small fx (by omega)]

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.tan_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_tan_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq, program_special h]

end AsIfReal.Math64.Tan
