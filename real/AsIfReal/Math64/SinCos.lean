import AsIfReal.Math64.SineClose
import AsIfReal.Math64.SineSign
import AsIfReal.Math64.TrigReduce
import AsIfReal.Math64.TrigSide

/-!
What `sin` and `cos` share: from an argument `x ≥ 2^-27` to the guess and the sign (`turn`), and
from the guess to the rounding of `|sin x|` or `|cos x|` (`finish`).
-/

namespace AsIfReal.Math64.SinCos
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open TrigSide (wave argument)
open SineSign (isNeg)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! The result from the angle -/

/-- Quarter turns 2 and 3 have the other sign. -/
theorem turn_bit {q : W} (h : q.toNat < 4) :
    isNeg (BitVec.setWidth 64 q <<< 62) = decide (2 ≤ q.toNat) := by
  have word {n : ℕ} (h : q.toNat = n) : q = BitVec.ofNat 32 n := by
    rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cases : q.toNat = 0 ∨ q.toNat = 1 ∨ q.toNat = 2 ∨ q.toNat = 3 := by omega
  rcases cases with h | h | h | h <;> rw [word h] <;> decide

/-- `M` quarter turns before an angle. -/
theorem wave_turns {c : ℕ} (hc : c ≤ 1) {x B : ℝ} {M : ℤ} {q : ℕ} (hq : M % 4 = q)
    (e : x + c*(π/2) = M*(π/2) + B) :
    q < 4 ∧ wave (c != 0) x =
      cond (decide (2 ≤ q)) (-sin (if q % 2 = 1 then π/2 - B else B))
        (sin (if q % 2 = 1 then π/2 - B else B)) := by
  have w : wave (c != 0) x = sin (x + c*(π/2)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · simp [wave]
    · simp [wave, sin_add_pi_div_two]
  have q4 : q < 4 := by omega
  refine ⟨q4, ?_⟩
  have m : (M:ℝ) = 4*((M/4 : ℤ) : ℝ) + q := by
    have := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_add_emod M 4)
    rw [hq] at this
    push_cast at this
    exact this.symm
  rw [w, e, m, show (4*((M/4 : ℤ) : ℝ) + q)*(π/2) + B = (q*(π/2) + B) + (M/4 : ℤ)*(2*π) by ring,
    sin_add_int_mul_two_pi]
  interval_cases q
  · simp
  · simp [add_comm, sin_add_pi_div_two, sin_pi_div_two_sub]
  · rw [show ((2:ℕ):ℝ)*(π/2) + B = B + π by push_cast; ring, sin_add_pi]
    simp
  · rw [show ((3:ℕ):ℝ)*(π/2) + B = (B + π/2) + π by push_cast; ring, sin_add_pi, sin_add_pi_div_two,
      ← sin_pi_div_two_sub]
    simp

variable {cosine : W} {u : W64}

/-- The sine of the angle is large enough for the rounding step. -/
theorem least {j : ℕ} {h l A : ℝ} (hx : |h| ≤ 0.003068) (hy : |l| ≤ |h|/2^51)
    (h0 : j = 0 → 1/2^64 ≤ h) (A0 : 0 ≤ A) (A1 : A ≤ π/2)
    (hA : |π*j/512 + h + l - A| ≤ A/2^72) : 1/2^65 ≤ sin A := by
  have least : 0.99/2^64 ≤ A := by
    have n := abs_le.mp hA
    have a := abs_le.mp hx
    have b := abs_le.mp hy
    have p := pi_gt_three
    rcases Nat.eq_zero_or_pos j with z | pos
    · have h0 := h0 z
      rw [abs_of_nonneg (le_trans (by positivity) h0)] at b
      rw [z, Nat.cast_zero, mul_zero, zero_div, zero_add] at n
      norm_num at n b h0 ⊢; linarith
    · have : (1:ℝ) ≤ j := by exact_mod_cast pos
      have t : π*1/512 ≤ π*j/512 := by gcongr
      have : |h|/2^51 ≤ 0.003068/2^51 := by gcongr
      norm_num at n a b this t ⊢
      linarith
  have s := mul_le_sin A0 A1
  have q : 0.63 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    have := pi_lt_d4
    norm_num at this ⊢; linarith
  have : 0.63*A ≤ 2/π*A := by gcongr
  norm_num at least this ⊢; linarith

/-- The part of the program that ends with a guess. -/
theorem turn (hc : cosine = 0#32 ∨ cosine = 1#32) (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) :
    let t := asif_m64_quarter_turns cosine u
    let V := wave (cosine != 0#32) (real64 u)
    t.q.toNat < 4 ∧ ∃ S, 0 < S ∧ S = |V| ∧ V = cond (decide (2 ≤ t.q.toNat)) (-S) S ∧
      SineRound.Right S (asif_m64_sine_round (asif_m64_sine_core t.r.hi t.r.lo t.j)) := by
  intro t V
  have c1 : cosine.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  have cb : (cosine != 0#32) = (cosine.toNat != 0) := by rcases hc with rfl | rfl <;> decide
  have real := quarter_turns_real c1 lo hi
  have hV : V = wave (cosine.toNat != 0) (real64 u) := by rw [← cb]
  have ht : t = asif_m64_quarter_turns cosine u := rfl
  rw [← ht] at real
  clear_value t V
  obtain ⟨M, B, x, B0, B1, hq, hj, f1, f2, r1, r2, r0, near⟩ := real
  obtain ⟨q4, w⟩ := wave_turns c1 hq x
  rw [← hV] at w
  obtain ⟨A, hA⟩ : ∃ A, A = if t.q.toNat % 2 = 1 then π/2 - B else B := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; split <;> linarith
  have A1 : A ≤ π/2 := by rw [hA]; split <;> linarith
  simp only [← hA] at near w
  have big := least r1 r2 r0 A0 A1 near
  have S0 : 0 < sin A := lt_of_lt_of_le (by positivity) big
  refine ⟨q4, sin A, S0, ?_, w,
    SineRound.sine_round (SineClose.core_close hj f1 f2 r1 r2 r0 A0 A1 near) big (sin_le_one A)⟩
  rw [w]
  cases decide (2 ≤ t.q.toNat)
  · exact (abs_of_pos S0).symm
  · rw [Bool.cond_true, abs_neg, abs_of_pos S0]

/-- The arguments of the exact step: `m`, `up` and `down` from the code `u` of the number. -/
theorem word_argument (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let m := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
    let e := BitVec.setWidth 32 (u >>> 52)
    let down := cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e)
    0 < m.toNat ∧ m.toNat < 2^53 ∧ down.toNat < 2^31 ∧
      argument m (cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32) down = real64 u := by
  dsimp only
  have en : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat/2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have mn : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = 2^52 + u.toNat % 2^52 := by
    have f : (u &&& 0xfffffffffffff#64).toNat = u.toNat % 2^52 := by
      rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.or_comm, BitVec.toNat_or, f, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  have x := real64_normal (w := u) (by omega) (by omega)
  generalize BitVec.setWidth 32 (u >>> 52) = e at *
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  obtain ⟨up, hu⟩ : ∃ up, up = cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32 := ⟨_, rfl⟩
  obtain ⟨down, hd⟩ : ∃ down, down = cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e) := ⟨_, rfl⟩
  rw [← hu, ← hd]
  have shifts : (up.toNat : ℤ) - down.toNat = u.toNat/2^52 - 1022 ∧ down.toNat < 2^31 := by
    rw [hu, hd]
    cases b : BitVec.ult 1022#32 e with
    | true =>
      have b := BitVec.ult_iff_lt.mp b
      rw [BitVec.lt_def, show (1022#32).toNat = 1022 from rfl] at b
      rw [Bool.cond_true, Bool.cond_true, BitVec.toNat_sub, show (1022#32).toNat = 1022 from rfl,
        show (0#32).toNat = 0 from rfl]
      omega
    | false =>
      have b := mt BitVec.ult_iff_lt.mpr (Bool.eq_false_iff.mp b)
      rw [BitVec.lt_def, show (1022#32).toNat = 1022 from rfl] at b
      rw [Bool.cond_false, Bool.cond_false, BitVec.toNat_sub, show (1022#32).toNat = 1022 from rfl,
        show (0#32).toNat = 0 from rfl]
      omega
  have arg : argument m up down = real64 u := by
    rw [TrigSide.argument_dyadic, x, mn, Int.cast_natCast]
    congr 2
    push_cast
    omega
  exact ⟨by omega, by omega, shifts.2, arg⟩

/-- The exact step, for a value between two neighbors. -/
theorem near_spec {c : W64} (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000)
    (hc : c.toNat < 0x3ff0000000000000)
    (l : point .binary64 c.toNat < |wave (cosine != 0#32) (real64 u)|)
    (r : |wave (cosine != 0#32) (real64 u)| < point .binary64 (c.toNat + 1)) :
    ∃ n y, Nearest64 |wave (cosine != 0#32) (real64 u)| y ∧
      ∀ fuel ≥ n, asif_m64_trig_near fuel cosine u c = some y := by
  have form (fuel : ℕ) : asif_m64_trig_near fuel cosine u c =
      match asif_m64_trig_above fuel cosine ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
        (cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52)))
          (BitVec.setWidth 32 (u >>> 52) - 1022#32) 0#32)
        (cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52))) 0#32
          (1022#32 - BitVec.setWidth 32 (u >>> 52)))
        ((asif_m64_mid c).m >>> 10) ((-10#32) - (asif_m64_mid c).e) with
      | none => none
      | some side => some (c + BitVec.setWidth 64 side) := by
    rw [← SineRound.mid_mask hc]; rfl
  simp only [form]
  obtain ⟨m0, m53, d31, arg⟩ := word_argument lo hi
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  generalize cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52)))
    (BitVec.setWidth 32 (u >>> 52) - 1022#32) 0#32 = up at *
  generalize cond (BitVec.ult 1022#32 (BitVec.setWidth 32 (u >>> 52))) 0#32
    (1022#32 - BitVec.setWidth 32 (u >>> 52)) = down at *
  have y54 := (SineRound.mid_args hc).1
  have ne : |wave (cosine != 0#32) (real64 u)| ≠ cut .binary64 c.toNat := by
    have m0 : (m.toNat:ℤ) ≠ 0 := by omega
    have ne : ∀ a b : ℤ, wave (cosine != 0#32) (real64 u) ≠ a * 2^b := by
      intro a b
      rw [← arg, TrigSide.argument_dyadic]
      unfold wave
      cases cosine != 0#32
      · exact sin_ne_dyadic _ _ m0
      · exact cos_ne_dyadic _ _ m0
    rw [← (SineRound.mid_args hc).2, TrigSide.dyadic_nat]
    intro q
    rcases abs_choice (wave (cosine != 0#32) (real64 u)) with h | h <;> rw [h] at q
    · exact ne _ _ q
    · exact ne _ _ ((neg_eq_iff_eq_neg.mp q).trans (by rw [← neg_mul, ← Int.cast_neg]))
  obtain ⟨n, all⟩ := trig_above_ends cosine m up down ((asif_m64_mid c).m >>> 10)
    ((-10#32) - (asif_m64_mid c).e) m0 m53 d31 (by omega)
  rw [arg] at all
  exact ⟨n, _, SineRound.sine_side hc l r ne rfl, fun fuel hf => by rw [all fuel hf]⟩

/-- **From the guess to the rounding** of `S = |sin x|` or `S = |cos x|`: the code of the guess, or
the result of the exact step. -/
theorem finish {r : Sguess} {S : ℝ} (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) (hS : S = |wave (cosine != 0#32) (real64 u)|)
    (h : SineRound.Right S r) :
    ∃ n y, Nearest64 S y ∧ (((r.sure != 0#32) = true ∧ y = r.c) ∨ ((r.sure != 0#32) = false ∧
      ∀ fuel ≥ n, asif_m64_trig_near fuel cosine u r.c = some y)) := by
  obtain ⟨sure, unsure⟩ := h
  by_cases c : r.sure = 0#32
  · obtain ⟨hc, l, r'⟩ := unsure c
    rw [hS] at l r' ⊢
    obtain ⟨n, y, near, all⟩ := near_spec lo hi hc l r'
    exact ⟨n, y, near, .inr ⟨by rw [c, bne_self_eq_false], all⟩⟩
  · exact ⟨0, r.c, sure c, .inl ⟨bne_iff_ne.mpr c, rfl⟩⟩

end AsIfReal.Math64.SinCos
