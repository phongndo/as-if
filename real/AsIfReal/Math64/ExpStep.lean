import AsIfReal.Math64.ExpCore
import AsIfReal.Math64.PowerRound

/-!
What `exp` and `exp2` share around their core: the exact difference in the reduction of the
argument, the table index and the exponent, the step from the core to the hypothesis of
`asif_m64_power_round`, and results that are infinite or zero.
-/

namespace AsIfReal.Math64.ExpStep
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open ExpCore (size_near size_mul near_trans)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **An exact difference.** `c` is a multiple of `2^-61`, and either 0 or close to an `x` that is
not tiny. -/
theorem difference {x c : W64} (fx : finite x) (fc : finite c) {B : ℤ} (hc : real64 c = B/2^61)
    (far : 1/2^9 ≤ |real64 x| ∨ real64 c = 0) (near : |real64 x - real64 c| ≤ 1/2^8) :
    finite (dsub x c) ∧ real64 (dsub x c) = real64 x - real64 c := by
  have r := dsub_rounded fx fc
  rcases far with far | z
  · obtain ⟨m, e, hx, hm, -, -, -⟩ := mantissa fx
    have he : -61 ≤ e := by
      by_contra n
      have : |real64 x| < 1/2^9 := by
        have hm : |(m:ℝ)| < 2^(53:ℤ) := by rw [← Int.cast_abs]; exact_mod_cast hm
        have p : (0:ℝ) < 2^e := by positivity
        rw [hx, abs_mul, abs_of_pos p]
        calc |(m:ℝ)| * 2^e < 2^(53:ℤ) * 2^e := mul_lt_mul_of_pos_right hm p
          _ ≤ 2^(53:ℤ) * 2^(-62:ℤ) := by
            gcongr
            · norm_num
            · omega
          _ = 1/2^9 := by norm_num
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℕ, e + 61 = k := ⟨(e+61).toNat, by omega⟩
    have eq : real64 x - real64 c = ((m*2^k - B : ℤ) : ℝ) * 2^(-61:ℤ) := by
      rw [hx, hc, show e = k + (-61:ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]
      push_cast
      norm_num
      ring
    refine r.exact_of eq ?_ (by norm_num) (ExpCore.range near (by norm_num))
    rw [eq, abs_mul, abs_of_pos (show (0:ℝ) < 2^(-61:ℤ) by positivity),
      ← le_div_iff₀ (by positivity),
      ← Int.cast_abs] at near
    have : ((|m*2^k - B| : ℤ) : ℝ) ≤ ((2^53 : ℤ) : ℝ) := near.trans (by norm_num)
    exact_mod_cast this
  · exact r.exact fx (by rw [z, sub_zero])

/-- The words on both sides of a border. -/
theorem border {x c d : W64} (next : c.toNat + 1 = d.toNat) (hd : d.toNat < 2^63) :
    (real64 x < real64 d → real64 x ≤ real64 c) ∧ (real64 c < real64 x → real64 d ≤ real64 x) := by
  rw [real64_pos hd, real64_pos (show c.toNat < 2^63 by omega)]
  rcases Nat.lt_or_ge x.toNat (2^63) with p | n
  · rw [real64_pos p]
    constructor <;> intro h <;> refine point_le ?_ <;> by_contra q
    · exact absurd (point_le (f := .binary64) (show d.toNat ≤ x.toNat by omega)) (not_le.mpr h)
    · exact absurd (point_le (f := .binary64) (show x.toNat ≤ c.toNat by omega)) (not_le.mpr h)
  · have := (real64_code x).2.2 n
    exact ⟨fun _ => this.trans (point_nonneg _), fun h => by
      linarith [point_nonneg (f := .binary64) c.toNat]⟩

/-- The table index and the exponent. -/
theorem split_word {w : W} {n : ℤ} (h : w.toInt = n) :
    ((w &&& 127#32).toNat : ℤ) = n % 128 ∧ (w.sshiftRight 7).toInt = n / 128 ∧
      (w &&& 127#32).toNat < 128 := by
  have a : (w &&& 127#32).toNat = w.toNat % 128 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have t := BitVec.toInt_eq_toNat_cond w
  have l := w.isLt
  refine ⟨?_, ?_, by omega⟩
  · rw [a, ← h, t]; split <;> omega
  · rw [BitVec.toInt_sshiftRight, h, Int.shiftRight_eq_div_pow]; rfl

/-- The table entry is below 1.9894. -/
theorem entry_lt {j : ℕ} (h : j < 128) : (2:ℝ)^((j:ℝ)/128) ≤ 1.9894 ∧ 1 ≤ (2:ℝ)^((j:ℝ)/128) := by
  obtain ⟨-, -, -, h2, h3, h4⟩ := ExpTable.entry h
  have a := (abs_le.mp h3).2
  have b := (abs_le.mp h4).1
  refine ⟨by norm_num at a b h2 ⊢; linarith, one_le_rpow (by norm_num) (by positivity)⟩

/-- `exp` on a short interval. -/
theorem exp_move {s t d : ℝ} (hs : |s| ≤ 0.01) (h : |s - t| ≤ d) (hd : d ≤ 1/2^60) :
    |exp s - exp t| ≤ 1.02*d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans h
  have small : |t - s| ≤ 1 := by rw [abs_sub_comm]; exact h.trans (hd.trans (by norm_num))
  have q := abs_exp_sub_one_sub_id_le small
  have e : exp s ≤ 1.011 := by
    have a := add_one_le_exp (-s)
    have b : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
    have c := (abs_le.mp hs).2
    have : exp s * 0.99 ≤ 1 := by rw [← b]; gcongr; norm_num at c ⊢; linarith
    norm_num at this ⊢; linarith
  have sq : (t - s)^2 ≤ d*(1/2^60) := by
    rw [← sq_abs, abs_sub_comm, sq]
    exact mul_le_mul h (h.trans hd) (abs_nonneg _) d0
  have f : |exp (t - s) - 1| ≤ d + d*(1/2^60) := by
    calc |exp (t - s) - 1| = |(exp (t - s) - 1 - (t - s)) + (t - s)| := by congr 1; ring
      _ ≤ (t - s)^2 + |t - s| := (abs_add_le _ _).trans (by gcongr)
      _ ≤ _ := by rw [abs_sub_comm]; linarith
  rw [show exp s - exp t = -(exp s * (exp (t - s) - 1)) by rw [mul_sub, ← exp_add]; ring_nf,
    abs_neg, abs_mul, abs_of_pos (exp_pos _)]
  calc exp s * |exp (t - s) - 1| ≤ 1.011 * (d + d*(1/2^60)) := by gcongr
    _ = d * (1.011 * (1 + 1/2^60)) := by ring
    _ ≤ d * 1.02 := by gcongr; norm_num
    _ = 1.02 * d := by ring

/-- **From the core to the rounding.** `t` is the exact remainder. -/
theorem close {rh rl : W64} {j k : W} {R t : ℝ} (fh : finite rh) (fl : finite rl)
    (hx : |real64 rh| ≤ 0.00271) (hy : |real64 rl| ≤ 1/2^61) (hj : j.toNat < 128)
    (near : |real64 rh + real64 rl - t| ≤ 1/2^78)
    (hR : R / 2^k.toInt = (2:ℝ)^((j.toNat:ℝ)/128) * exp t) :
    PowerRound.Close (asif_m64_exp_core rh rl j) k R := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ExpCore.core_spec fh fl hx hy hj
  obtain ⟨T2, T1⟩ := entry_lt hj
  refine ⟨f1, f2, h1, h2, h3, ?_⟩
  rw [hR]
  generalize (2:ℝ)^((j.toNat:ℝ)/128) = T at *
  have hs : |real64 rh + real64 rl| ≤ 0.01 := (ExpCore.size_add hx hy).trans (by norm_num)
  have m := exp_move hs near (by norm_num)
  have m2 : |T * exp (real64 rh + real64 rl) - T * exp t| ≤ 1.9894*(1.02*(1/2^78)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]; gcongr
  refine (near_trans h4 m2).trans ?_
  calc 17/2^74*T + 1.9894*(1.02*(1/2^78)) ≤ 17/2^74*1.9894 + 1.9894*(1.02*(1/2^78)) := by gcongr
    _ ≤ _ := by norm_num

/-- `b^y` cannot be a midpoint when it is a number of the format. -/
theorem point_ne_cut (i j : ℕ) : point .binary64 i ≠ cut .binary64 j := by
  rcases Nat.lt_or_ge j i with h | h
  · exact (cut_lt_point h).ne'
  · exact ((point_le h).trans_lt (point_lt_cut j)).ne

/-- A power of two is not a midpoint, down to the least number. -/
theorem pow_ne_cut {e : ℤ} (lo : -1074 ≤ e) (hi : e ≤ 1023) (j : ℕ) :
    (2:ℝ)^e ≠ cut .binary64 j := by
  obtain ⟨c, -, hc⟩ := exists_pow lo hi
  have p : (0:ℝ) < 2^e := by positivity
  have := (real64_code c).1
  rw [hc, abs_of_pos p] at this
  rw [this]
  exact point_ne_cut _ _

/-- The midpoints as dyadic numbers. -/
theorem cut_dyadic (j : ℕ) : ∃ m : ℤ, cut .binary64 j = m * 2^(-1075:ℤ) := by
  refine ⟨((value Format.binary64.n j + value Format.binary64.n (j+1) : ℕ) : ℤ), ?_⟩
  unfold cut
  rw [Int.cast_natCast, zpow_neg, div_eq_mul_inv]
  rfl

/-- Results above the largest finite number. -/
theorem nearest_inf {v : ℝ} (h : 2^1024 ≤ v) : Nearest64 v 0x7ff0000000000000#64 := by
  refine ⟨le_of_eq rfl, fun i hi => ⟨fun _ => .inl ?_, fun _ => hi⟩⟩
  have := cut_le (f := .binary64) (show i ≤ Format.binary64.last by
    have := Format.binary64.endpoint; omega)
  rw [last_cut] at this
  have : (0:ℝ) < 2^970 := by positivity
  linarith

/-- Results up to half of the least number. -/
theorem nearest_zero {v : ℝ} (h : v ≤ 2^(-1075:ℤ)) : Nearest64 v 0x0000000000000000#64 := by
  have c : cut .binary64 0 = 2^(-1075:ℤ) := by
    unfold cut
    rw [show value Format.binary64.n 0 + value Format.binary64.n (0+1) = 1 by decide +kernel,
      Nat.cast_one, zpow_neg, one_div]
    rfl
  refine ⟨Nat.zero_le _, fun i _ => ⟨fun l => absurd l (Nat.not_lt_zero _), fun o => ?_⟩⟩
  exfalso
  rcases Nat.eq_zero_or_pos i with rfl | p
  · rw [c] at o
    rcases o with o | ⟨-, o⟩
    · linarith
    · exact absurd o (by decide)
  · have := cut_lt (f := .binary64) p
    rw [c] at this
    rcases o with o | ⟨o, -⟩ <;> linarith

/-- A number below another one by a little. -/
theorem exp_below {s t : ℝ} (h : s ≤ t - 1/2^46) : exp s ≤ exp t * (1 - 1/2^50) := by
  have a := abs_exp_sub_one_sub_id_le (x := -(1/2^46)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
  have a := (abs_le.mp a).2
  calc exp s ≤ exp (t + -(1/2^46)) := exp_le_exp.mpr (by linarith)
    _ = exp t * exp (-(1/2^46)) := exp_add _ _
    _ ≤ _ := by
      gcongr
      norm_num at a ⊢
      linarith

end AsIfReal.Math64.ExpStep
