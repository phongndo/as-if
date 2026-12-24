import AsIf.Math64.Source.LogRound
import AsIfReal.Math64.LogCore
import AsIfReal.Math64.LnSide

/-!
The last steps of `log`, `log2` and `log10`, from a sum of two words near the logarithm to the
rounded logarithm: the test in floating point, and the exact comparison of `asif_m64_log_exact`.
-/

namespace AsIfReal.Math64.LogRound
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- Two numbers that round to the same word enclose only numbers that round to it. -/
theorem rounds_between {a b v : ℝ} {y z : W64} (ha : Rounded64 a y) (hb : Rounded64 b z)
    (same : real64 y = real64 z) (av : a ≤ v) (vb : v ≤ b) (s : 0 < a ∨ b < 0) : Rounds64 v y := by
  have code : y.toNat % 2^63 = z.toNat % 2^63 := by
    have h1 := (real64_code y).1
    have h2 := (real64_code z).1
    rw [same, h2] at h1
    exact Nat.le_antisymm (point_le_iff.mp h1.ge) (point_le_iff.mp h1.le)
  have na := ha.near
  have nb := hb.near
  rw [← code] at nb
  rcases s with p | p
  · rw [abs_of_pos p] at na
    rw [abs_of_pos (by linarith)] at nb
    refine Rounded64.rounds ⟨?_, fun _ => ha.pos p, fun c => by linarith⟩ (by linarith)
    rw [abs_of_pos (by linarith)]
    exact na.between nb av vb
  · rw [abs_of_neg (by linarith)] at na
    rw [abs_of_neg p] at nb
    refine Rounded64.rounds ⟨?_, fun c => by linarith, fun _ => ha.neg (by linarith)⟩ (by linarith)
    rw [abs_of_neg (by linarith)]
    exact nb.between na (by linarith) (by linarith)

/-- **The test in floating point.** `hi + lo` is `v` up to a bit less than `d`. If
`hi + (lo - d)` and `hi + (lo + d)` round to the same word, it is the rounding of `v`. -/
theorem fast {hi lo d : W64} {v : ℝ} (fh : finite hi) (fl : finite lo) (fd : finite d)
    (h20 : |real64 hi| ≤ 2^20) (l20 : |real64 lo| ≤ 1) (d1 : real64 d ≤ 1)
    (e : |real64 hi + real64 lo - v| + (|real64 lo| + real64 d)/2^53 ≤ real64 d)
    (away : 4*real64 d < |v|)
    (same : deq (dadd hi (dsub lo d)) (dadd hi (dadd lo d)) = true) :
    Rounds64 v (dadd hi (dsub lo d)) := by
  have big {x : ℝ} (h : |x| ≤ 2^21) : |x| ≤ 2^1023 :=
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have l0 := abs_nonneg (real64 lo)
  have e0 := abs_nonneg (real64 hi + real64 lo - v)
  have d0 : 0 ≤ real64 d := by linarith
  have ad : |real64 d| = real64 d := abs_of_nonneg d0
  have s1 := abs_dif (le_refl |real64 lo|) ad.le
  have s2 := abs_sum (le_refl |real64 lo|) ad.le
  obtain ⟨f1, e1⟩ := dsub_spec fl fd (big (by linarith))
  obtain ⟨f2, e2⟩ := dadd_spec fl fd (big (by linarith))
  have b1 := abs_sum e1 s1
  rw [sub_add_cancel] at b1
  have b2 := abs_sum e2 s2
  rw [sub_add_cancel] at b2
  have r1 := dadd_rounded fh f1
  have r2 := dadd_rounded fh f2
  have g1 := r1.finite (big (by linarith [abs_sum h20 b1]))
  have g2 := r2.finite (big (by linarith [abs_sum h20 b2]))
  have eq := (deq_iff g1 g2).mp same
  rw [abs_le] at e1 e2
  have ev := abs_le.mp (le_refl |real64 hi + real64 lo - v|)
  refine rounds_between r1 r2 eq (by linarith [e1.2, ev.1]) (by linarith [e2.1, ev.2]) ?_
  rcases le_total 0 v with p | p
  · left; rw [abs_of_nonneg p] at away; linarith [e1.1, ev.1, ev.2]
  · right; rw [abs_of_nonpos p] at away; linarith [e2.2, ev.1, ev.2]

/-- A rounded magnitude with the sign of the number. -/
theorem signed {v : ℝ} {c s : W64} (h : Nearest64 |v| c)
    (hs : (0 < v ∧ s = 0#64) ∨ (v < 0 ∧ s = 0x8000000000000000#64)) : Rounds64 v (s + c) := by
  have c1 : c.toNat ≤ 0x7ff0000000000000 := h.1
  rcases hs with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [BitVec.zero_add]
    exact .inl ⟨p, by rwa [abs_of_pos p] at h⟩
  · have e : (0x8000000000000000#64 + c).toNat = 2^63 + c.toNat := by
      rw [BitVec.toNat_add, show (0x8000000000000000#64).toNat = 2^63 from rfl]; omega
    have g : Format.binary64.sign = 2^63 := rfl
    refine .inr ⟨p, ?_, ?_⟩
    · rw [e, g]; omega
    · rw [e, g, Nat.add_sub_cancel_left, ← abs_of_neg p]; exact h

/-- The sign bit of a word. -/
theorem sign_bit (a : W64) : (a.toNat < 2^63 → a &&& 0x8000000000000000#64 = 0#64) ∧
    (2^63 ≤ a.toNat → a &&& 0x8000000000000000#64 = 0x8000000000000000#64) := by
  have t : 0x8000000000000000#64 = BitVec.twoPow 64 63 := rfl
  have m : a.getLsbD 63 = decide (2^63 ≤ a.toNat) := BitVec.msb_eq_decide a
  rw [t, BitVec.and_twoPow, m]
  constructor <;> intro h
  · rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true h]; rfl

/-- The number `n.m * 2^(n.e - 1126)` as an argument of `asif_m64_ln_side`. -/
theorem argument {n : Sscaled} (m1 : 2^52 ≤ n.m.toNat) (m2 : n.m.toNat < 2^53)
    (e1 : n.e.toNat ≤ 2097) : Mantissa (n.m <<< 5) ∧
      scaled (n.m <<< 5) (BitVec.setWidth 32 n.e - 0x432#32) =
        n.m.toNat * 2^((n.e.toNat : ℤ) - 1126) := by
  have m : (n.m <<< 5).toNat = n.m.toNat * 2^5 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have e : (BitVec.setWidth 32 n.e - 0x432#32).toInt = (n.e.toNat : ℤ) - 1074 := by
    have a : (BitVec.setWidth 32 n.e).toNat = n.e.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have b : (BitVec.setWidth 32 n.e).toInt = n.e.toNat := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), a]
    rw [BitVec.toInt_sub, b, show (0x432#32).toInt = 1074 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [scaled_eq, m, e, show (n.e.toNat : ℤ) - 1126 = ((n.e.toNat : ℤ) - 1074 - 57) + (5:ℕ) by omega,
    zpow_add₀ two_ne_zero, zpow_natCast]
  push_cast
  ring

/-- **The exact comparison.** `hi + lo` is `v` up to the part `2^-64`. The program
`asif_m64_ln_side` compares `v` with a midpoint, which `v` is not. It has to give an answer for the
other numbers only. -/
theorem exact {hi lo : W64} {n : Sscaled} {mb : W64} {eb : W} {v : ℝ} (fh : finite hi)
    (fl : finite lo) (v1 : 1/2^60 ≤ |v|) (v2 : |v| ≤ 2^19)
    (small : |real64 lo| ≤ |real64 hi|/2^51) (e : |real64 hi + real64 lo - v| ≤ 3/4*(|v|/2^64))
    (free : ∀ i, |v| ≠ cut .binary64 i)
    (side : ∀ (minus : W) (y : W64) (s : W), y ≠ 0#64 → v ≠ dyadic minus y s →
      ∃ N, ∀ fuel ≥ N,
      asif_m64_ln_side fuel minus y s mb eb (n.m <<< 5) (BitVec.setWidth 32 n.e - 0x432#32) =
        some (if v < dyadic minus y s then 1#32 else 0#32)) :
    ∃ y, Rounds64 v y ∧ ∃ N, ∀ fuel ≥ N, asif_m64_log_exact fuel hi lo n mb eb = some y := by
  have h0 := abs_nonneg (real64 hi)
  have near := abs_le.mp e
  -- the magnitudes and the sign
  obtain ⟨σ, s, m, hσ, hs, hm, a, b⟩ : ∃ (σ : ℝ) (s : W64) (m : W),
      (σ = 1 ∧ 0 < v ∧ s = 0#64 ∧ m = 0#32 ∨
        σ = -1 ∧ v < 0 ∧ s = 0x8000000000000000#64 ∧ m = 1#32) ∧
      hi &&& 0x8000000000000000#64 = s ∧ BitVec.setWidth 32 (s >>> 63) = m ∧
      (finite (hi ^^^ s) ∧ real64 (hi ^^^ s) = |real64 hi| ∧ |real64 hi| = σ * real64 hi) ∧
      (finite (lo ^^^ s) ∧ real64 (lo ^^^ s) = σ * real64 lo) := by
    have l := abs_le.mp small
    obtain ⟨-, cp, cn⟩ := real64_code hi
    rcases le_total 0 v with p | p
    · rw [abs_of_nonneg p] at *
      have h : 0 < real64 hi := by
        by_contra c
        rw [abs_of_nonpos (not_lt.mp c)] at l
        linarith [l.1, l.2, near.1, near.2]
      refine ⟨1, 0#64, 0#32, .inl ⟨rfl, by linarith, rfl, rfl⟩, (sign_bit hi).1 ?_, rfl, ?_⟩
      · by_contra c
        exact absurd (cn (not_lt.mp c)) (not_le.mpr h)
      · rw [BitVec.xor_zero, BitVec.xor_zero, one_mul, one_mul, abs_of_pos h]
        exact ⟨⟨fh, rfl, rfl⟩, fl, rfl⟩
    · rw [abs_of_nonpos p] at *
      have h : real64 hi < 0 := by
        by_contra c
        rw [abs_of_nonneg (not_lt.mp c)] at l
        linarith [l.1, l.2, near.1, near.2]
      refine ⟨-1, 0x8000000000000000#64, 1#32, .inr ⟨rfl, by linarith, rfl, rfl⟩,
        (sign_bit hi).2 ?_, rfl, ?_⟩
      · by_contra c
        exact absurd (cp (not_le.mp c)) (not_le.mpr h)
      · rw [neg_one_mul, neg_one_mul, abs_of_neg h]
        exact ⟨⟨finite_dneg.mpr fh, real64_dneg hi, rfl⟩, finite_dneg.mpr fl, real64_dneg lo⟩
  have σv : σ * v = |v| := by
    rcases hσ with ⟨rfl, p, -⟩ | ⟨rfl, p, -⟩
    · rw [abs_of_pos p, one_mul]
    · rw [abs_of_neg p, neg_one_mul]
  have near : |real64 (hi ^^^ s) + real64 (lo ^^^ s) - (|v|)| ≤ 3/4*(|v|/2^64) := by
    rw [a.2.1, a.2.2, b.2, ← σv, ← mul_add, ← mul_sub, abs_mul]
    rw [show |σ| = 1 by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, one_mul, σv]
    exact e
  have big : 1/2^61 ≤ |real64 hi| := by
    have := abs_le.mp near
    have l := abs_le.mp (show |σ * real64 lo| ≤ |real64 hi|/2^51 by
      rw [abs_mul, show |σ| = 1 by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, one_mul]
      exact small)
    rw [a.2.1, b.2] at this
    linarith [this.1, this.2, l.1, l.2]
  unfold asif_m64_log_exact
  dsimp only
  rw [hs, hm]
  obtain ⟨A1, A2, E1, E2, F⟩ := to_fix_real a.1 b.1 (by
    rw [a.2.1]
    refine le_trans ?_ big
    rw [show (-900:ℤ) = -((900:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by
      rw [a.2.1, b.2, abs_mul,
        show |σ| = 1 by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, one_mul]
      exact small)
  generalize asif_m64_to_fix (hi ^^^ s) (lo ^^^ s) = f at *
  -- the ends of the interval
  have q : (f.v >>> 64).toNat = f.v.toNat / 2^64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have low : (f.v - f.v >>> 64).toNat = f.v.toNat - f.v.toNat / 2^64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, q]; exact Nat.div_le_self _ _), q]
  have high : (f.v + f.v >>> 64).toNat = f.v.toNat + f.v.toNat / 2^64 := by
    rw [BitVec.toNat_add, q]; exact Nat.mod_eq_of_lt (by omega)
  have T0 : (0:ℝ) < 2^f.e.toInt := by positivity
  have p1 : (2:ℝ)^112 * 2^f.e.toInt ≤ fixed f.v.toNat f.e.toInt := by
    unfold fixed; gcongr; exact_mod_cast A1
  have p2 : fixed f.v.toNat f.e.toInt ≤ 2^64 * (fixed
      (f.v.toNat/2^64) f.e.toInt + 2^f.e.toInt) := by
    have : f.v.toNat ≤ 2^64 * (f.v.toNat/2^64 + 1) := by omega
    have : (f.v.toNat : ℝ) ≤ 2^64 * ((f.v.toNat/2^64 : ℕ) + 1) := by exact_mod_cast this
    unfold fixed
    calc _ ≤ 2^64 * (((f.v.toNat/2^64 : ℕ) : ℝ) + 1) * 2^f.e.toInt := by gcongr
      _ = _ := by ring
  have split1 : fixed (f.v.toNat - f.v.toNat/2^64) f.e.toInt =
      fixed f.v.toNat f.e.toInt - fixed (f.v.toNat/2^64) f.e.toInt := by
    unfold fixed; rw [Nat.cast_sub (Nat.div_le_self _ _)]; ring
  have split2 : fixed (f.v.toNat + f.v.toNat/2^64) f.e.toInt =
      fixed f.v.toNat f.e.toInt + fixed (f.v.toNat/2^64) f.e.toInt := by
    unfold fixed; rw [Nat.cast_add]; ring
  have F := abs_lt.mp F
  have near := abs_le.mp near
  have e0 : f.e.toInt ≤ 0 := by
    by_contra c
    have : (1:ℝ) ≤ 2^f.e.toInt := one_le_zpow₀ (by norm_num) (by omega)
    linarith [F.1, F.2, near.1, near.2]
  have top : f.e.toInt + (f.v + f.v >>> 64).toNat.log2 < 1024 := by
    have : (f.v + f.v >>> 64).toNat.log2 < 116 :=
      (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  obtain ⟨same, differ⟩ := nearest_cases (v := f.v - f.v >>> 64) (w := f.v + f.v >>> 64) (e := f.e)
    (x := |v|) (by omega) (by omega) top (by rw [low, split1]; linarith [F.1, F.2, near.1, near.2])
    (by rw [high, split2]; linarith [F.1, F.2, near.1, near.2])
  generalize asif_m64_nearest (f.v - f.v >>> 64) f.e = c at *
  generalize asif_m64_nearest (f.v + f.v >>> 64) f.e = c' at *
  have sgn' : (0 < v ∧ s = 0#64) ∨ (v < 0 ∧ s = 0x8000000000000000#64) := by
    rcases hσ with ⟨-, p, r, -⟩ | ⟨-, p, r, -⟩
    exacts [.inl ⟨p, r⟩, .inr ⟨p, r⟩]
  by_cases eq : c.toNat = c'.toNat
  · refine ⟨s + c, signed (same eq) sgn', 0, fun fuel _ => ?_⟩
    rw [BitVec.eq_of_toNat_eq eq, beq_self_eq_true]
    rfl
  have ne : (c == c') = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => eq (congrArg BitVec.toNat h)
  obtain ⟨c1, up, down⟩ := differ eq (by rw [low, high]; omega)
  obtain ⟨M1, M2, M3, M4⟩ := mid_real c1
  rw [ne]
  dsimp only [Bool.cond_false]
  generalize asif_m64_mid c = y at *
  -- the midpoint is below 2^21
  have c21 : cut .binary64 c.toNat < 2^21 := by
    rcases le_or_gt (cut .binary64 c.toNat) |v| with l | l
    · linarith
    · obtain ⟨k0, k1⟩ := real64_power (w := 0x4130000000000000#64) (b := 1043) rfl (by decide)
        (by decide)
      obtain ⟨-, k2⟩ := real64_power (w := 0x4140000000000000#64) (b := 1044) rfl (by decide)
        (by decide)
      rw [real64_pos (by decide)] at k1 k2
      have le := (down l).mono (nearest_point (le_of_lt k0)) (by
        rw [Nat.mod_eq_of_lt (by decide), k1]
        exact v2.trans (by norm_num))
      refine (cut_lt_point (j := (0x4140000000000000#64).toNat) ?_).trans_eq (k2.trans
          (by norm_num))
      refine lt_of_le_of_lt le ?_
      decide
  have M0 : y.e.toInt ≤ 0 := by
    by_contra n
    have a1 : (1:ℝ) ≤ 2^y.e.toInt := one_le_zpow₀ (by norm_num) (by omega)
    have a2 : (2:ℝ)^63 ≤ y.m.toNat := by exact_mod_cast M1
    rw [← M4] at c21
    unfold fixed at c21
    nlinarith
  have M5 : dyadic m y.m (0#32 - y.e) = σ * cut .binary64 c.toNat := by
    have r : (0#32 - y.e).toNat = (-y.e.toInt).toNat := by
      have := y.e.isLt
      rw [BitVec.toInt_eq_toNat_cond] at *
      rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
      split at * <;> omega
    rw [dyadic_eq, ← M4, r, show (((-y.e.toInt).toNat : ℕ) : ℤ) = -y.e.toInt by omega, neg_neg]
    unfold fixed
    rcases hσ with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · rw [show sgn 0#32 = 1 from rfl]; push_cast; ring
    · rw [show sgn 1#32 = -1 from rfl]; push_cast; ring
  have ne := free c.toNat
  obtain ⟨N, hN⟩ := side m y.m (0#32 - y.e) (by
    intro z
    rw [z] at M1
    exact absurd M1 (by decide)) (by
    rw [M5]
    intro h
    rcases hσ with ⟨rfl, p, -⟩ | ⟨rfl, p, -⟩
    · rw [abs_of_pos p] at ne; exact ne (by linarith)
    · rw [abs_of_neg p] at ne; exact ne (by linarith))
  rw [M5] at hN
  have less : v < σ * cut .binary64 c.toNat ↔
      (m = 0#32 ∧ |v| < cut .binary64 c.toNat ∨ m = 1#32 ∧ cut .binary64 c.toNat < |v|) := by
    rcases hσ with ⟨rfl, p, -, rfl⟩ | ⟨rfl, p, -, rfl⟩
    · rw [abs_of_pos p, one_mul]; simp
    · rw [abs_of_neg p, neg_one_mul, lt_neg]; simp
  rcases lt_or_gt_of_ne ne with g | g
  · refine ⟨s + c, signed (down g) sgn', N, fun fuel le => ?_⟩
    rw [hN fuel le]
    rcases hσ with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · rw [ite_eq_left (less.mpr (.inl ⟨rfl, g⟩))]; rfl
    · rw [ite_eq_right (fun h => by
        rcases less.mp h with h | h
        exacts [absurd h.1 (by decide), absurd h.2 g.not_gt])]
      rfl
  · refine ⟨s + (c + 1#64), signed (up g) sgn', N, fun fuel le => ?_⟩
    rw [hN fuel le]
    rcases hσ with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · rw [ite_eq_right (fun h => by
        rcases less.mp h with h | h
        exacts [absurd h.2 g.not_gt, absurd h.1 (by decide)])]
      rfl
    · rw [ite_eq_left (less.mpr (.inr ⟨rfl, g⟩))]; rfl

/-- The last lines of `as_if_log_cr`, `as_if_log2_cr` and `as_if_log10_cr`. -/
def close (fuel : ℕ) (hi lo cap : W64) (n : Sscaled) (mb : W64) (eb : W) : Option W64 :=
  let d : W64 := dmul (dabs hi) 0x3bf0000000000000#64
  let d := cond (dlt cap d) (let d := cap; d) d
  let r : W64 := dadd hi (dsub lo d)
  cond (deq r (dadd hi (dadd lo d))) (some r) <| asif_m64_log_exact fuel hi lo n mb eb

/-- **The last lines give the rounding of `v`**, if `hi + lo` is `v` up to `3/4` of the bounds that
they use, and `v` is not a midpoint. -/
theorem close_rounds_cut {hi lo cap : W64} {n : Sscaled} {mb : W64} {eb : W} {v : ℝ}
    (fh : finite hi) (fl : finite lo) (fc : finite cap) (c0 : 1/2^71 ≤ real64 cap)
    (c1 : real64 cap ≤ 1)
    (v1 : 1/2^60 ≤ |v|) (v2 : |v| ≤ 2^12) (small : |real64 lo| ≤ |real64 hi|/2^51)
    (e1 : |real64 hi + real64 lo - v| ≤ 3/4*real64 cap)
    (e2 : |real64 hi + real64 lo - v| ≤ 3/4*(|v|/2^64))
    (free : ∀ i, |v| ≠ cut .binary64 i)
    (side : ∀ (minus : W) (y : W64) (s : W), y ≠ 0#64 → v ≠ dyadic minus y s →
      ∃ N, ∀ fuel ≥ N,
      asif_m64_ln_side fuel minus y s mb eb (n.m <<< 5) (BitVec.setWidth 32 n.e - 0x432#32) =
        some (if v < dyadic minus y s then 1#32 else 0#32)) :
    ∃ y, Rounds64 v y ∧ ∃ N, ∀ fuel ≥ N, close fuel hi lo cap n mb eb = some y := by
  have h0 := abs_nonneg (real64 hi)
  -- `hi` is near `v`
  have a := abs_dif (abs_dif (le_refl |real64 hi + real64 lo|) e2) small
  have b := abs_sum e2 (le_refl |v|)
  rw [sub_add_cancel] at b
  have b := abs_dif b small
  rw [add_sub_cancel_right] at b
  have a := abs_dif (abs_sum small (le_refl |real64 hi|)) e2
  rw [show real64 lo + real64 hi - (real64 hi + real64 lo - v) = v by ring] at a
  -- the bound of the error
  obtain ⟨p1, p2⟩ := real64_power (w := 0x3bf0000000000000#64) (b := 959) rfl (by decide)
    (by decide)
  have p2 : real64 0x3bf0000000000000#64 = 2^(-64:ℤ) := by rw [p2]; norm_num
  have p3 : (2:ℝ)^(-64:ℤ) = 1/2^64 := by rw [zpow_neg]; norm_num
  have ha : real64 (dabs hi) = |real64 hi| := real64_dabs hi
  have ab : |(|real64 hi|) * (2:ℝ)^(-64:ℤ)| = |real64 hi|/2^64 := by
    rw [abs_mul, abs_abs, p3, abs_of_pos (by norm_num : (0:ℝ) < 1/2^64)]; ring
  have range : |real64 hi|/2^64 ≤ 2^1023 := by
    have : (1:ℝ) ≤ 2^1023 := one_le_pow₀ (by norm_num)
    linarith
  have least : (2:ℝ)^(-1022:ℤ) ≤ |real64 hi|/2^64 := by
    have : (2:ℝ)^(-1022:ℤ) ≤ 1/2^130 := by
      rw [show (-1022:ℤ) = -((1022:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  obtain ⟨d1, d2⟩ := dmul_pow (finite_dabs.mpr fh) p1 p2 (by rw [ha, ab]; exact range)
    (.inl (by rw [ha, ab]; exact least))
  rw [ha, p3, mul_one_div] at d2
  unfold close
  dsimp only
  generalize dmul (dabs hi) 0x3bf0000000000000#64 = d at *
  obtain ⟨g, hg, g1, g2, g3, g4⟩ : ∃ g, cond (dlt cap d) cap d = g ∧ finite g ∧ real64 g ≤ 1 ∧
      |real64 hi + real64 lo - v| + (|real64 lo| + real64 g)/2^53 ≤ real64 g ∧
      4*real64 g < |v| := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : dlt cap d = true
    · have l := (dlt_iff fc d1).mp c
      rw [c, Bool.cond_true]
      rw [d2] at l
      exact ⟨fc, c1, by linarith, by linarith⟩
    · have l := mt (dlt_iff fc d1).mpr c
      rw [Bool.eq_false_iff.mpr c, Bool.cond_false]
      rw [d2] at l ⊢
      exact ⟨d1, by linarith, by linarith, by linarith⟩
  rw [hg]
  by_cases same : deq (dadd hi (dsub lo g)) (dadd hi (dadd lo g)) = true
  · refine ⟨_, fast fh fl g1 (by linarith) (by linarith) g2 g3 g4 same, 0, fun fuel _ => ?_⟩
    rw [same]; rfl
  · obtain ⟨y, hy, N, hN⟩ := exact fh fl v1 (by linarith) small e2 free side
    refine ⟨y, hy, N, fun fuel le => ?_⟩
    rw [Bool.eq_false_iff.mpr same]
    exact hN fuel le

/-- The same for a `v` that is not dyadic. -/
theorem close_rounds {hi lo cap : W64} {n : Sscaled} {mb : W64} {eb : W} {v : ℝ}
    (fh : finite hi) (fl : finite lo) (fc : finite cap) (c0 : 1/2^71 ≤ real64 cap)
    (c1 : real64 cap ≤ 1)
    (v1 : 1/2^60 ≤ |v|) (v2 : |v| ≤ 2^12) (small : |real64 lo| ≤ |real64 hi|/2^51)
    (e1 : |real64 hi + real64 lo - v| ≤ 3/4*real64 cap)
    (e2 : |real64 hi + real64 lo - v| ≤ 3/4*(|v|/2^64)) (free : ∀ m k : ℤ, v ≠ m * 2^k)
    (side : ∀ (minus : W) (y : W64) (s : W), y ≠ 0#64 → ∃ N, ∀ fuel ≥ N,
      asif_m64_ln_side fuel minus y s mb eb (n.m <<< 5) (BitVec.setWidth 32 n.e - 0x432#32) =
        some (if v < dyadic minus y s then 1#32 else 0#32)) :
    ∃ y, Rounds64 v y ∧ ∃ N, ∀ fuel ≥ N, close fuel hi lo cap n mb eb = some y := by
  refine close_rounds_cut fh fl fc c0 c1 v1 v2 small e1 e2 (fun i h => ?_)
    fun minus y s h _ => side minus y s h
  obtain ⟨M, c⟩ : ∃ M : ℤ, cut .binary64 i = M * 2^(-1075:ℤ) := by
    refine ⟨((value Format.binary64.n i + value Format.binary64.n (i+1) : ℕ) : ℤ), ?_⟩
    unfold cut
    rw [Int.cast_natCast, zpow_neg, div_eq_mul_inv]
    rfl
  rw [c] at h
  rcases abs_choice v with a | a <;> rw [a] at h
  · exact free _ _ h
  · refine free (-M) (-1075) ((neg_eq_iff_eq_neg.mp h).trans ?_)
    rw [Int.cast_neg, neg_mul]

/-- The size of a logarithm other than 0. -/
theorem log_size {m : ℕ} {e : ℤ} {X : ℝ} (m1 : 2^52 ≤ m) (m2 : m < 2^53) (e1 : -1126 ≤ e)
    (e2 : e ≤ 971) (hX : X = m * 2^e) (ne : X ≠ 1) :
    0 < X ∧ 1/2^53 ≤ |Real.log X| ∧ |Real.log X| ≤ 750 := by
  have M1 : (2:ℝ)^52 ≤ m := by exact_mod_cast m1
  have M2 : (m:ℝ) ≤ 2^53 - 1 := by
    have : (m:ℝ) + 1 ≤ 2^53 := by exact_mod_cast m2
    linarith
  have m0 : (0:ℝ) < m := by linarith
  have X0 : 0 < X := by rw [hX]; positivity
  refine ⟨X0, ?_, ?_⟩
  · have a := log_le_sub_one_of_pos X0
    have b := one_sub_inv_le_log_of_pos X0
    have up (l : X ≤ 1 - 1/2^53) : 1/2^53 ≤ |Real.log X| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have down (l : 1 + 1/2^52 ≤ X) : 1/2^53 ≤ |Real.log X| := by
      have : X⁻¹ ≤ 1 - 1/2^53 := by
        rw [inv_le_comm₀ X0 (by norm_num)]; exact le_trans (by norm_num) l
      rw [abs_of_nonneg (by linarith)]; linarith
    rcases (show e ≤ -54 ∨ e = -53 ∨ e = -52 ∨ -51 ≤ e by omega) with h | h | h | h
    · refine up ?_
      have : (2:ℝ)^e ≤ 2^(-54:ℤ) := zpow_le_zpow_right₀ (by norm_num) h
      rw [show (2:ℝ)^(-54:ℤ) = 1/2^54 by rw [zpow_neg]; norm_num] at this
      rw [hX]
      calc (m:ℝ) * 2^e ≤ 2^53 * (1/2^54) := by gcongr; linarith
        _ ≤ _ := by norm_num
    · refine up ?_
      rw [hX, h, show (2:ℝ)^(-53:ℤ) = 1/2^53 by rw [zpow_neg]; norm_num]
      linarith
    · refine down ?_
      have e : (2:ℝ)^(-52:ℤ) = 1/2^52 := by rw [zpow_neg]; norm_num
      have : 2^52 + 1 ≤ m := by
        by_contra c
        apply ne
        rw [hX, h, e, show m = 2^52 by omega]
        norm_num
      have : (2:ℝ)^52 + 1 ≤ m := by exact_mod_cast this
      rw [hX, h, e]
      linarith
    · refine down ?_
      have : (2:ℝ)^(-51:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) h
      rw [show (2:ℝ)^(-51:ℤ) = 1/2^51 by rw [zpow_neg]; norm_num] at this
      rw [hX]
      calc 1 + 1/2^52 ≤ (2:ℝ)^52 * (1/2^51) := by norm_num
        _ ≤ _ := by gcongr
  · obtain ⟨l1, l2⟩ := LogCore.log_two_bounds
    have a := log_le_log (by positivity) M1
    have b := log_le_log m0 (show (m:ℝ) ≤ 2^53 by linarith)
    rw [log_pow] at a b
    push_cast at a b
    rw [hX, log_mul m0.ne' (by positivity), log_zpow]
    have c1 : (-1126:ℝ) ≤ e := by exact_mod_cast e1
    have c2 : (e:ℝ) ≤ 971 := by exact_mod_cast e2
    have k1 := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ Real.log 2)
    have k2 := mul_le_mul_of_nonneg_right c2 (by linarith : 0 ≤ Real.log 2)
    rw [abs_le]
    constructor <;> linarith

/-- The words that are not positive finite numbers. -/
theorem special (x : W64) :
    (x.toNat % 2^63 = 0 → asif_m64_log_special x = 0xfff0000000000000#64) ∧
    (x.toNat = 0x7ff0000000000000 → asif_m64_log_special x = x) ∧
    (0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat →
      asif_m64_log_special x = 0x7ff8000000000000#64) := by
  have xl := x.isLt
  have z : x <<< 1 = 0#64 ↔ x.toNat % 2^63 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (0#64).toNat = 0 from rfl]
    omega
  have i : x = 0x7ff0000000000000#64 ↔ x.toNat = 0x7ff0000000000000 := by
    rw [← BitVec.toNat_inj]; rfl
  unfold asif_m64_log_special
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [beq_iff_eq.mpr (z.mpr h)]; rfl
  · rw [beq_eq_false_iff_ne.mpr (mt z.mp (by omega)), beq_iff_eq.mpr (i.mpr h)]; rfl
  · rw [beq_eq_false_iff_ne.mpr (mt z.mp (by omega)), beq_eq_false_iff_ne.mpr (mt i.mp (by omega))]
    rfl

/-- The test for the special words. -/
theorem range (x : W64) : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) =
    !decide (0 < x.toNat ∧ x.toNat < 0x7ff0000000000000) := by
  have xl := x.isLt
  rw [BitVec.ule_eq_decide, BitVec.toNat_sub, ← decide_not,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl,
    show (1#64).toNat = 1 from rfl]
  congr 1
  apply propext
  omega

theorem positive {x : W64} (fx : finite x) (pos : 0 < real64 x) :
    0 < x.toNat ∧ x.toNat < 0x7ff0000000000000 := by
  obtain ⟨p, t⟩ := magnitude_range fx pos.ne'
  have l : x.toNat < 2^63 := by
    by_contra c
    exact absurd ((real64_sign p).2 (not_lt.mp c)) (not_lt.mpr pos.le)
  omega

theorem real64_one : real64 0x3ff0000000000000#64 = 1 := by
  rw [(real64_power (w := 0x3ff0000000000000#64) (b := 1023) rfl (by decide) (by decide)).2]
  norm_num

theorem eq_one {x : W64} (h : x.toNat < 2^63) (e : real64 x = 1) : x = 0x3ff0000000000000#64 := by
  rw [← real64_one, real64_pos h, real64_pos (by decide)] at e
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm (point_le_iff.mp e.le) (point_le_iff.mp e.ge))

/-- The kinds of input, with the test for the special words and their results. -/
theorem cases (x : W64) :
    (x.toNat % 2^63 = 0 ∧ BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = true ∧
      asif_m64_log_special x = 0xfff0000000000000#64) ∨
    (x = 0x3ff0000000000000#64 ∧ real64 x = 1) ∨
    (finite x ∧ 0 < real64 x ∧ real64 x ≠ 1) ∨
    (x = 0x7ff0000000000000#64 ∧ BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = true ∧
      asif_m64_log_special x = x) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧
      BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = true ∧
      asif_m64_log_special x = 0x7ff8000000000000#64) := by
  have xl := x.isLt
  obtain ⟨z, i, n⟩ := special x
  have r (h : ¬ (0 < x.toNat ∧ x.toNat < 0x7ff0000000000000)) :
      BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = true := by
    rw [range, decide_eq_false h]; rfl
  by_cases h : 0 < x.toNat ∧ x.toNat < 0x7ff0000000000000
  · by_cases one : real64 x = 1
    · exact .inr (.inl ⟨eq_one (by omega) one, one⟩)
    · refine .inr (.inr (.inl ⟨?_, (real64_sign (x := x) (by omega)).1 (by omega), one⟩))
      change x.toNat % 2^63 < 0x7ff0000000000000
      omega
  · have r := r h
    rcases (show x.toNat % 2^63 = 0 ∨ x.toNat = 0x7ff0000000000000 ∨
      0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat by omega) with c | c | c
    · exact .inl ⟨c, r, z c⟩
    · exact .inr (.inr (.inr (.inl ⟨BitVec.eq_of_toNat_eq c, r, i c⟩)))
    · exact .inr (.inr (.inr (.inr ⟨c, r, n c⟩)))

end AsIfReal.Math64.LogRound
