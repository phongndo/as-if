import AsIfReal.Math64.SineClose
import AsIfReal.Math64.Convert
import AsIfReal.Math64.ExpCore
import AsIfReal.Math64.Round
import AsIfReal.Math64.TrigSide
import AsIfReal.Math64.Irrational
import AsIfReal.Math64.Normal
import AsIf.Math64.Source.TrigTurn

/-!
`kernels/math64/trig_turn.h`: the exact reductions of `sinpi` and `cospi`, and `π d` as a pair.
-/

namespace AsIfReal.Math64.Turn
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineCore SineRound SineClose

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- `∞ - ∞` and every difference of a NaN with itself give the NaN of the model. -/
theorem _root_.AsIfReal.Math64.dsub_self_special {x : W64} (h : ¬ finite x) :
    dsub x x = 0x7ff8000000000000#64 := by
  have f : ¬ x.toNat % 2^63 < 0x7ff0000000000000 := h
  have l := x.isLt
  have word {n : ℕ} (e : x.toNat = n) : x = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← e, Nat.mod_eq_of_lt l])
  by_cases n : 0x7ff0000000000000 < x.toNat % 2^63
  · unfold dsub Float64.sub Float64.add
    rw [show Fused.read Float64.F x.toNat = .nan from ite_eq_left n]
    rfl
  · rcases (show x.toNat = 0x7ff0000000000000 ∨ x.toNat = 0xfff0000000000000 by omega) with e | e
    · rw [word e]; decide +kernel
    · rw [word e]; decide +kernel

/-! The two parts of a number of half turns. -/

theorem two53 : finite 0x4340000000000000#64 ∧ real64 0x4340000000000000#64 = 2^53 := by
  obtain ⟨f, h⟩ := real64_power (w := 0x4340000000000000#64) (b := 1076) (by decide) (by norm_num)
    (by norm_num)
  exact ⟨f, by rw [h]; norm_num⟩

theorem odd_word (w : W64) : (w &&& 1#64).toNat = w.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64).toNat = 2^1-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **`y = k + f` without an error**, and `odd` is the last bit of `k`. -/
theorem half_turns {y : W64} (fy : finite y) (y0 : 0 ≤ real64 y) :
    let t := asif_m64_half_turns y
    ∃ k : ℕ, finite t.f ∧ real64 y = k + real64 t.f ∧ |real64 t.f| ≤ 1/2 ∧ t.odd.toNat = k % 2 ∧
      (|real64 t.f| = 1/2 → k % 2 = 0) := by
  intro t
  obtain ⟨f53, e53⟩ := two53
  have c := dle_iff f53 fy
  rw [e53] at c
  have et : t = asif_m64_half_turns y := rfl
  clear_value t
  unfold asif_m64_half_turns at et
  by_cases h : (2:ℝ)^53 ≤ real64 y
  · rw [c.mpr h, Bool.cond_true] at et
    subst et
    obtain ⟨m, e, ey, hm, -, -, -⟩ := mantissa fy
    have e1 : 1 ≤ e := by
      by_contra n
      have p : (2:ℝ)^e ≤ 2^(0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have m' : (m:ℝ) < 2^53 := by exact_mod_cast (abs_lt.mp hm).2
      have q : (0:ℝ) < 2^e := by positivity
      rw [zpow_zero] at p
      rw [ey] at h
      nlinarith
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = n + 1 := ⟨(e-1).toNat, by omega⟩
    have pos : 0 ≤ m := by
      by_contra n'
      have m' : (m:ℝ) < 0 := by exact_mod_cast not_le.mp n'
      have := mul_neg_of_neg_of_pos m' (show (0:ℝ) < 2^((n:ℤ)+1) by positivity)
      rw [← ey] at this
      linarith
    obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le pos
    refine ⟨M*2^n*2, finite_zero, ?_, ?_, ?_, fun _ => by omega⟩
    · rw [real64_zero, ey, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
      push_cast; ring
    · rw [real64_zero]; norm_num
    · rw [Nat.mul_mod_left]; rfl
  · rw [Bool.eq_false_iff.mpr (mt c.mp h), Bool.cond_false] at et
    obtain ⟨n, fk, ek, near, tie⟩ := drint_spec fy
    generalize drint y = k at *
    have h := not_le.mp h
    have n0 : 0 ≤ n := by
      by_contra c'
      have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := (abs_le.mp near).2
      linarith
    have n1 : n ≤ 2^53 := by
      by_contra c'
      have : ((2^53 + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast (show (2^53+1 : ℤ) ≤ n by omega)
      have := (abs_le.mp near).1
      push_cast at *
      linarith
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le n0
    rw [Int.cast_natCast] at ek near tie
    -- The difference is exact.
    have exact : finite (dsub y k) ∧ real64 (dsub y k) = real64 y - N := by
      rcases Nat.eq_zero_or_pos N with z | p
      · subst z
        have d := dsub_rounded fy fk
        rw [ek] at d
        simp only [Nat.cast_zero, sub_zero] at d ⊢
        exact d.exact fy rfl
      · have p1 : (1:ℝ) ≤ N := by exact_mod_cast p
        have a := abs_le.mp near
        rw [← ek]
        refine dsub_exact fy fk ?_ ?_
        · rw [ek, abs_of_nonneg y0]; exact near.trans (by linarith)
        · rw [ek, abs_of_nonneg (show (0:ℝ) ≤ N by positivity)]; exact near.trans (by linarith)
    have conv := d2i64_int (a := k) (n := N) (by rw [ek]; rfl) (by omega) (by omega)
    subst et
    refine ⟨N, exact.1, by rw [exact.2]; ring, by rw [exact.2]; exact near, ?_, ?_⟩
    · rw [odd_word]
      have := BitVec.toInt_eq_toNat_cond (d2i64 k)
      rw [conv] at this
      have := (d2i64 k).isLt
      split at * <;> omega
    · rw [exact.2]; intro h; have := tie h; omega

/-! `π d` as a pair. -/

theorem piHi : finite 0x400921fb54442d18#64 ∧
    real64 0x400921fb54442d18#64 = 0x1921fb54442d18/2^51 := by
  exact ⟨by unfold finite; decide,
    ExpCore.const (m := 0x1921fb54442d18) (k := 1023) (n := 51) (by decide +kernel) (by norm_num)⟩

theorem piLo : finite 0x3ca1a62633145c07#64 ∧
    real64 0x3ca1a62633145c07#64 = 0x11a62633145c07/2^105 := by
  exact ⟨by unfold finite; decide,
    ExpCore.const (m := 0x11a62633145c07) (k := 969) (n := 105) (by decide +kernel) (by norm_num)⟩

theorem pi_parts : |π - (0x1921fb54442d18/2^51 + 0x11a62633145c07/2^105)| ≤ 1/2^105 := by
  have h := abs_le.mp SineTable.pi192_near
  unfold SineTable.pi192 at h
  norm_num at h
  rw [abs_le]
  constructor <;> norm_num <;> linarith [h.1, h.2]

/-- The pair of the C code. -/
def pair (d : W64) : Sdd :=
  let p := asif_m64_two_prod d 0x400921fb54442d18#64
  ⟨p.hi, dfma d 0x3ca1a62633145c07#64 p.lo⟩

/-- **The product with `π`**, for a number that is not close to an underflow. -/
theorem pair_spec {d : W64} (fd : finite d) (r : |real64 d| ≤ 2^1000)
    (n : real64 d = 0 ∨ 1/2^900 ≤ |real64 d|) :
    finiteDD (pair d) ∧ |realDD (pair d) - π * real64 d| ≤ |real64 d| /2^100 ∧
      |real64 (pair d).hi| ≤ |real64 d| * 3.1415926536 ∧
      |real64 (pair d).lo| ≤ |real64 (pair d).hi| /2^51 := by
  obtain ⟨fh, eh⟩ := piHi
  obtain ⟨fl, el⟩ := piLo
  have d0 := abs_nonneg (real64 d)
  have t : tiny ≤ |real64 d| /2^150 ∨ real64 d = 0 := by
    rcases n with z | n
    · exact .inr z
    · left
      refine (tiny_le (k := 1050) (by norm_num)).trans ?_
      calc (1:ℝ)/2^1050 = 1/2^900/2^150 := by rw [div_div, ← pow_add]
        _ ≤ _ := by gcongr
  have a1 : |real64 d * real64 0x400921fb54442d18#64| = |real64 d| * (0x1921fb54442d18/2^51) := by
    rw [abs_mul, eh, abs_of_pos (show (0:ℝ) < 0x1921fb54442d18/2^51 by positivity)]
  have big {v : ℝ} (h : |v| ≤ |real64 d| * 4) : |v| ≤ 2^1023 := by
    calc |v| ≤ 2^1000 * 2^2 := h.trans (by norm_num at r ⊢; linarith)
      _ = 2^1002 := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨⟨f1, f2⟩, -, e1, e2⟩ := two_prod_exact fd fh
    (big (by rw [a1]; norm_num; linarith)) (by
      rcases n with z | n
      · right; rw [z, zero_mul]
      · left
        rw [a1]
        calc (2:ℝ)^(-969:ℤ) ≤ 2^(-900:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1/2^900 * 1 := by
            rw [show (-900:ℤ) = -((900:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]; ring
          _ ≤ _ := by gcongr; norm_num)
  rw [a1] at e2
  rw [eh] at e1
  unfold realDD at e1
  unfold pair
  extract_lets p
  change finite p.hi at f1
  change finite p.lo at f2
  change real64 p.hi + real64 p.lo = _ at e1
  change |real64 p.lo| ≤ _ at e2
  clear_value p
  have a2 : |real64 d * real64 0x3ca1a62633145c07#64| = |real64 d| * (0x11a62633145c07/2^105) := by
    rw [abs_mul, el, abs_of_pos (show (0:ℝ) < 0x11a62633145c07/2^105 by positivity)]
  have s := abs_sum a2.le e2
  obtain ⟨f3, e3⟩ := dfma_spec fd fl f2 (big (s.trans (by norm_num; linarith)))
  have e3' : |real64 (dfma d 0x3ca1a62633145c07#64 p.lo) - (real64 d * real64
      0x3ca1a62633145c07#64 + real64 p.lo)| ≤ |real64 d| /2^102 := by
    rcases t with t | z
    · refine e3.trans ((add_le_add_left (div_le_div_of_nonneg_right s (by positivity)) _).trans ?_)
      norm_num at t ⊢; linarith
    · have p0 : real64 p.lo = 0 := by
        rw [z] at e2; exact abs_nonpos_iff.mp (e2.trans (by simp))
      have := (dfma_rounded fd fl f2).exact finite_zero (by rw [z, p0, real64_zero]; ring)
      rw [this.2, sub_self, abs_zero]; positivity
  have low := size e3' s
  have hhi : |real64 p.hi - real64 d * (0x1921fb54442d18/2^51)| ≤
      |real64 d| * (0x1921fb54442d18/2^51)/2^53 := by
    rw [show real64 p.hi - real64 d * (0x1921fb54442d18/2^51) = -real64 p.lo by rw [← e1]; ring,
      abs_neg]
    exact e2
  have v1 : |real64 d * (0x1921fb54442d18/2^51)| = |real64 d| * (0x1921fb54442d18/2^51) := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 0x1921fb54442d18/2^51 by positivity)]
  have up := size hhi v1.le
  rw [abs_sub_comm] at hhi
  have down := size hhi (le_refl |real64 p.hi|)
  rw [v1] at down
  refine ⟨⟨f1, f3⟩, ?_, up.trans (by norm_num; linarith),
    low.trans (by norm_num at down ⊢; linarith)⟩
  have parts := pi_parts
  rw [abs_sub_comm] at parts
  have this := abs_sum e3' (mul_abs_le (le_refl |real64 d|) parts)
  rw [el] at this
  refine (le_of_eq ?_).trans (this.trans (by norm_num; linarith))
  unfold realDD
  congr 1
  simp only
  linear_combination e1

/-! The reduction to a multiple of `1/512`. -/

/-- **`g = N/512 + r` without an error.** -/
theorem split_spec {g : W64} (fg : finite g) (lo : 1/2^60 ≤ real64 g) (hi : real64 g ≤ 1/2) :
    let n := drint (dmul g 0x4080000000000000#64)
    let r := dfma n (dneg 0x3f60000000000000#64) g
    ∃ N : ℕ, N ≤ 256 ∧ (d2i32 n).toNat = N ∧ finite r ∧ real64 r = real64 g - N/512 ∧
      |real64 r| ≤ 1/1024 ∧ (real64 r = 0 ∨ 1/2^62 ≤ |real64 r|) := by
  intro n r
  have g0 : 0 < real64 g := lt_of_lt_of_le (by positivity) lo
  obtain ⟨f9, e9⟩ := real64_power (w := 0x4080000000000000#64) (b := 1032) (by decide)
    (by norm_num) (by norm_num)
  obtain ⟨f9', e9'⟩ := real64_power (w := 0x3f60000000000000#64) (b := 1014) (by decide)
    (by norm_num) (by norm_num)
  have big {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1023 := in_range h
  obtain ⟨fm, em⟩ := dmul_pow fg f9 e9 (big (by
    rw [abs_mul, abs_of_pos g0]; norm_num [abs_of_pos]; linarith)) (.inr (by norm_num))
  obtain ⟨N, fn, en, near, -⟩ := drint_spec fm
  change finite n at fn
  change real64 n = _ at en
  rw [em, show ((1032:ℕ):ℤ) - 1023 = (9:ℕ) by norm_num, zpow_natCast] at near
  have nr := abs_le.mp near
  have N0 : 0 ≤ N := by
    by_contra c
    have : (N:ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    linarith [nr.2]
  have N1 : N ≤ 256 := by
    by_contra c
    have : (257:ℝ) ≤ N := by exact_mod_cast (show 257 ≤ N by omega)
    linarith [nr.1]
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le N0
  have conv := d2i32_int en (by omega) (by omega)
  have form : real64 n * real64 (dneg 0x3f60000000000000#64) + real64 g = real64 g - N/512 := by
    rw [en, real64_dneg, e9']; norm_num; ring
  have h := dfma_rounded fn (finite_dneg.mpr f9') fg
  rw [form] at h
  change Rounded64 _ r at h
  have small : |real64 g - N/512| ≤ 1/1024 := by
    rw [Int.cast_natCast] at nr
    rw [abs_le]; constructor <;> linarith [nr.1, nr.2]
  have exact : finite r ∧ real64 r = real64 g - N/512 ∧
      (real64 g - N/512 = 0 ∨ 1/2^62 ≤ |real64 g - (N:ℝ)/512|) := by
    rcases Nat.eq_zero_or_pos N with z | p
    · subst z
      simp only [Nat.cast_zero, zero_div, sub_zero] at h ⊢
      obtain ⟨a, b⟩ := h.exact fg rfl
      refine ⟨a, b, .inr ?_⟩
      rw [abs_of_pos g0]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans lo
    · have p1 : (1:ℝ) ≤ N := by exact_mod_cast p
      have g1 : 1/1024 ≤ real64 g := by linarith [(abs_le.mp small).1]
      obtain ⟨m, e, eg, hm, -, -, norm⟩ := mantissa fg
      have hm' : |(m:ℝ)| < 2^53 := by rw [← Int.cast_abs]; exact_mod_cast hm
      have q : (0:ℝ) < 2^e := by positivity
      have lower : -63 < e := by
        by_contra c
        have : (2:ℝ)^e ≤ 2^(-63:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : real64 g < 2^53 * 2^(-63:ℤ) := by
          rw [eg]
          calc (m:ℝ) * 2^e ≤ |(m:ℝ)| * 2^e := by gcongr; exact le_abs_self _
            _ < 2^53 * 2^e := by gcongr
            _ ≤ _ := by gcongr
        norm_num at this; linarith
      have upper : e ≤ -53 := by
        by_contra c
        have hm : (2:ℝ)^52 ≤ |(m:ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast norm.resolve_left (by omega)
        have : (2:ℝ)^(-52:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : (2:ℝ)^52 * 2^(-52:ℤ) ≤ |real64 g| := by
          rw [eg, abs_mul, abs_of_pos q]; gcongr
        rw [abs_of_pos g0] at this
        norm_num at this; linarith
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k:ℤ) = -9 - e := ⟨(-9-e).toNat, by omega⟩
      have M : real64 g - N/512 = ((m - N*2^k : ℤ) : ℝ) * 2^e := by
        have : (2:ℝ)^k * 2^e = 1/512 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hk]; norm_num
        rw [eg]; push_cast
        linear_combination (N:ℝ) * this
      have low : (2:ℝ)^(-62:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have s := small
      rw [M, abs_mul, abs_of_pos q, ← Int.cast_abs] at s
      have fit : |m - N*2^k| ≤ 2^53 := by
        by_contra c
        have c : ((2^53 : ℤ) : ℝ) ≤ (|m - N*2^k| : ℤ) := by exact_mod_cast (not_le.mp c).le
        have := mul_le_mul c low (by positivity) ((by positivity : (0:ℝ) ≤ ((2^53:ℤ):ℝ)).trans c)
        have := this.trans s
        norm_num at this
      obtain ⟨a, b⟩ := h.exact_of M fit (by omega) (big (small.trans (by norm_num)))
      refine ⟨a, b, ?_⟩
      by_cases z : m - N*2^k = 0
      · left; rw [M, z]; simp
      · right
        rw [M, abs_mul, abs_of_pos q, ← Int.cast_abs]
        have o : ((1:ℤ):ℝ) ≤ (|m - N*2^k| : ℤ) := by exact_mod_cast Int.one_le_abs z
        rw [Int.cast_one] at o
        calc (1:ℝ)/2^62 = 1 * 2^(-62:ℤ) := by norm_num
          _ ≤ _ := by gcongr
  refine ⟨N, by omega, ?_, exact.1, exact.2.1, by rw [exact.2.1]; exact small, ?_⟩
  · change (d2i32 n).toInt = _ at conv
    have := BitVec.toInt_eq_toNat_cond (d2i32 n)
    rw [conv] at this
    have := (d2i32 n).isLt
    split at * <;> omega
  · rw [exact.2.1]; exact exact.2.2

/-! The guesses. -/

/-- The core and the rounding for the angle `π (j/512 + d)`. -/
theorem pair_right {d : W64} {j : W} {A : ℝ} (hj : j.toNat ≤ 256) (fd : finite d)
    (d1 : |real64 d| ≤ 1/1024) (d0 : real64 d = 0 ∨ 1/2^62 ≤ |real64 d|)
    (z : j.toNat = 0 → 0 < real64 d) (e : A = π * (j.toNat/512 + real64 d)) (A1 : A ≤ π/2) :
    Right (sin A) (asif_m64_sine_round (asif_m64_sine_core (pair d).hi (pair d).lo j)) := by
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  have small : (1:ℝ)/2^900 ≤ 1/2^62 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨⟨f1, f2⟩, near, hi, lo⟩ := pair_spec fd
    (d1.trans (by have : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num); linarith))
    (d0.imp_right small.trans)
  -- The angle is large enough.
  have dA : |real64 d| ≤ A ∧ 1/2^62 ≤ A := by
    rcases Nat.eq_zero_or_pos j.toNat with j0 | j0
    · have d2 := z j0
      rw [j0, Nat.cast_zero, zero_div, zero_add] at e
      rw [abs_of_pos d2] at d0 ⊢
      have d0 := d0.resolve_left d2.ne'
      rw [e]
      constructor <;> nlinarith
    · have : (1:ℝ) ≤ j.toNat := by exact_mod_cast j0
      have b := (abs_le.mp d1).1
      have : 1/1024 ≤ (j.toNat:ℝ)/512 + real64 d := by linarith
      have : 3 * (1/1024) ≤ A := by rw [e]; gcongr
      constructor
      · linarith
      · norm_num; linarith
  have A0 : 0 ≤ A := (abs_nonneg _).trans dA.1
  have big := mul_le_sin A0 A1
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at big
  have V0 : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi A0 (by linarith)
  refine sine_round (core_close hj f1 f2 (hi.trans (by norm_num at d1 ⊢; linarith)) lo ?_ A0 A1 ?_)
    ?_ (sin_le_one _)
  · intro j0
    have d2 := z j0
    have d0 := d0.resolve_left d2.ne'
    unfold realDD at near
    rw [abs_of_pos d2] at d0 near
    have a := abs_le.mp near
    have b := abs_le.mp lo
    have c := le_abs_self (real64 (pair d).hi)
    have : 3 * real64 d ≤ π * real64 d := by gcongr
    have h : 0 ≤ real64 (pair d).hi := by
      by_contra n
      rw [abs_of_neg (not_le.mp n)] at b
      norm_num at a b n
      linarith [a.1, b.2]
    rw [abs_of_nonneg h] at b
    norm_num at a b d0 ⊢
    linarith [a.1, b.2]
  · rw [show π * j.toNat/512 + real64 (pair d).hi + real64 (pair d).lo - A =
      realDD (pair d) - π * real64 d by unfold realDD; rw [e]; ring]
    refine near.trans ?_
    calc |real64 d| /2^100 ≤ A/2^100 := by gcongr; exact dA.1
      _ ≤ A/2^72 := by gcongr <;> norm_num
  · have : A ≤ sin A * 1.58 := by nlinarith
    norm_num at dA ⊢; linarith [dA.2]

/-- **The first guess** for `sin(π g)` or `cos(π g)`. -/
theorem guess_spec {cosine : W} {g : W64} (fg : finite g) (lo : 1/2^60 ≤ real64 g)
    (hi : real64 g ≤ 1/2) (ne : cosine ≠ 0#32 → real64 g ≠ 1/2) :
    Right (TrigSide.wave (cosine != 0#32) (π * real64 g)) (asif_m64_sinpi_guess cosine g) := by
  obtain ⟨N, N1, i, fr, er, r1, r0⟩ := split_spec fg lo hi
  have p0 := pi_pos
  unfold asif_m64_sinpi_guess
  extract_lets n r i' d j p
  change finite r at fr
  change real64 r = _ at er
  change |real64 r| ≤ _ at r1
  change real64 r = 0 ∨ _ ≤ |real64 r| at r0
  change i'.toNat = N at i
  change Right _ (asif_m64_sine_round (asif_m64_sine_core (pair d).hi (pair d).lo j))
  have g0 : 0 < real64 g := lt_of_lt_of_le (by positivity) lo
  by_cases c : cosine = 0#32
  · have ed : d = r := by simp only [d, c]; rfl
    have ej : j = i' := by simp only [j, c]; rfl
    rw [ed, ej, c]
    refine pair_right (by omega) fr r1 r0 (fun z => ?_) ?_ (by nlinarith)
    · rw [er, ← i, z]; simpa using g0
    · rw [er, i]; ring
  · have ed : d = dneg r := by simp only [d, bne_iff_ne.mpr c]; rfl
    have ej : j = 256#32 - i' := by simp only [j, bne_iff_ne.mpr c]; rfl
    have n256 : (256#32 - i').toNat = 256 - N := by rw [SineTable.other (by omega), i]
    rw [ed, ej, bne_iff_ne.mpr c]
    unfold TrigSide.wave
    rw [Bool.cond_true, ← sin_pi_div_two_sub]
    refine pair_right (by omega) (finite_dneg.mpr fr) (by rwa [real64_dneg, abs_neg])
      (by rwa [real64_dneg, neg_eq_zero, abs_neg]) (fun z => ?_) ?_ (by nlinarith)
    · have : N = 256 := by omega
      rw [real64_dneg, er, this]
      have := lt_of_le_of_ne hi (ne c)
      norm_num; linarith
    · rw [real64_dneg, er, n256, Nat.cast_sub N1]; push_cast; ring

/-- **The guess below `2^-60`**, also for subnormal results, for every number next to `π g`. -/
theorem tiny_near {g : W64} {S : ℝ} (fg : finite g) (g0 : 0 < real64 g) (g1 : real64 g < 1/2^60)
    (s2 : π * real64 g * (1 - 1/2^110) ≤ S) (s1 : S ≤ π * real64 g * (1 + 1/2^110)) (S1 : S ≤ 1) :
    Right S (asif_m64_sinpi_tiny g) := by
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  obtain ⟨f, e⟩ := real64_power (w := 0x7e70000000000000#64) (b := 2023) (by decide)
    (by norm_num) (by norm_num)
  have e : real64 0x7e70000000000000#64 = 2^((1000:ℕ):ℤ) := by rw [e]; norm_num
  have up : real64 g * 2^1000 ≤ 2^940 := by
    calc real64 g * 2^1000 ≤ 1/2^60 * 2^1000 := by gcongr
      _ = _ := by rw [show 1000 = 60 + 940 by norm_num, pow_add]; field_simp
  have pos : 0 < real64 g * 2^1000 := by positivity
  obtain ⟨ft, et⟩ := dmul_pow fg f e (by
    rw [zpow_natCast, abs_of_pos pos]
    exact up.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (.inr (by norm_num))
  rw [zpow_natCast] at et
  have down : 1/2^74 ≤ real64 g * 2^1000 := by
    have h : 1/2^1074 ≤ real64 g := by
      unfold real64 at g0 ⊢
      gcongr
      have := (div_pos_iff_of_pos_right (two_pow_pos 1074)).mp g0
      exact_mod_cast this
    calc (1:ℝ)/2^74 = 1/2^1074 * 2^1000 := by
          rw [show 1074 = 74 + 1000 by norm_num, pow_add]; field_simp
      _ ≤ _ := by gcongr
  unfold asif_m64_sinpi_tiny
  extract_lets t p
  change finite t at ft
  change real64 t = _ at et
  change Right _ (asif_m64_sine_hard (pair t) (-1000#32))
  have k : (-1000#32 : W).toInt = -1000 := by decide
  have t0 : 0 < real64 t := by rw [et]; exact pos
  obtain ⟨fp, near, -, lo⟩ := pair_spec ft
    (by rw [et, abs_of_pos pos]; exact up.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (.inr (by
      rw [et, abs_of_pos pos]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans down))
  have scale : 2^(1000:ℕ) * (π * real64 g) = π * real64 t := by rw [et]; ring
  have s1 := mul_le_mul_of_nonneg_left s1 (two_pow_pos 1000).le
  have s2 := mul_le_mul_of_nonneg_left s2 (two_pow_pos 1000).le
  rw [← mul_assoc, scale] at s1 s2
  have back : (2:ℝ)^(-1000#32 : W).toInt * (2^(1000:ℕ) * S) = S := by
    rw [k, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp
  generalize hV : 2^(1000:ℕ) * S = V at *
  have t3 : 3 * real64 t ≤ π * real64 t := by gcongr
  have t4 : π * real64 t ≤ 3.15 * real64 t := by gcongr
  unfold realDD at near
  rw [abs_of_pos t0] at near
  have a := abs_le.mp near
  have b := abs_le.mp lo
  have h : 0 ≤ real64 (pair t).hi := by
    by_contra n
    rw [abs_of_neg (not_le.mp n)] at b
    norm_num at a b n
    linarith [a.1, b.2]
  rw [abs_of_nonneg h] at b lo
  have V1 : real64 t ≤ V := by norm_num at s2; linarith
  rw [← back]
  refine sine_hard ⟨fp, lo.trans ?_, ?_⟩ ?_ (by rw [k]) (by rw [k]; norm_num) ?_
  · norm_num at a b s2 ⊢; linarith [a.2, b.1]
  · unfold realDD
    rw [abs_le]
    constructor <;> norm_num at a s1 s2 ⊢ <;> linarith [a.1, a.2]
  · refine (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
        ((down.trans (le_of_eq et.symm)).trans V1)
  · rwa [back]

/-- The sine is one of these numbers. -/
theorem tiny_spec {g : W64} (fg : finite g) (g0 : 0 < real64 g) (g1 : real64 g < 1/2^60) :
    Right (sin (π * real64 g)) (asif_m64_sinpi_tiny g) := by
  have p1 := pi_lt_d2
  have z0 : 0 < π * real64 g := by positivity
  have z1 : π * real64 g ≤ 1/2^58 := by
    calc π * real64 g ≤ 4 * (1/2^60) := by gcongr; linarith
      _ = _ := by norm_num
  refine tiny_near fg g0 g1 ?_ ((sin_lt z0).le.trans ?_) (sin_le_one _)
  · have l := (sin_gt_sub_cube z0).le
    have : (π * real64 g)^2 ≤ (1/2^58)^2 := by gcongr
    have := mul_le_mul_of_nonneg_left this z0.le
    rw [show π * real64 g * (π * real64 g)^2 = (π * real64 g)^3 by ring] at this
    norm_num at this l ⊢; linarith
  · exact le_mul_of_one_le_right z0.le (by norm_num)

/-! The exact step. -/

/-- The fields of a positive word below 1. -/
theorem fields {g : W64} (h : g.toNat < 0x3ff0000000000000) :
    let e := BitVec.setWidth 32 (g >>> 52)
    let f := g &&& 0xfffffffffffff#64
    let m := cond (e == 0#32) f (f ||| 0x10000000000000#64)
    let s := cond (e == 0#32) 0x432#32 (0x433#32 - e)
    m.toNat < 2^53 ∧ (m.toNat:ℝ)/2^s.toNat = real64 g := by
  intro e f m s
  have en : e.toNat = g.toNat/2^52 := by
    simp only [e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have fn : f.toNat = g.toNat % 2^52 := by
    simp only [f, BitVec.toNat_and]
    rw [show (0xfffffffffffff#64).toNat = 2^52-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have on : (f ||| 0x10000000000000#64).toNat = 2^52 + g.toNat % 2^52 := by
    rw [BitVec.or_comm, BitVec.toNat_or, fn, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  rw [(real64_split g).1 (by omega), Nat.mod_eq_of_lt (show g.toNat < 2^63 by omega)]
  have em : m = cond (e == 0#32) f (f ||| 0x10000000000000#64) := rfl
  have es : s = cond (e == 0#32) 0x432#32 (0x433#32 - e) := rfl
  clear_value m s f e
  generalize g.toNat = i at *
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 1074 := ⟨_, rfl⟩
  rw [show (2:ℝ)^1074 = 2^D by rw [hD]]
  unfold value spacing
  by_cases z : i/2^52 = 0
  · have : e = 0#32 := BitVec.eq_of_toNat_eq (by rw [en, z]; rfl)
    rw [this] at em es
    simp only [beq_self_eq_true, Bool.cond_true] at em es
    subst em es
    refine ⟨by rw [fn]; omega, ?_⟩
    rw [fn, ite_eq_left z, z, show (0x432#32).toNat = D from hD.symm]
    simp
  · have : (e == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact z en.symm
    rw [this, Bool.cond_false] at em es
    subst em es
    refine ⟨by rw [on]; omega, ?_⟩
    have s : (0x433#32 - e).toNat = D - (i/2^52 - 1) := by
      rw [BitVec.toNat_sub, en, show (0x433#32).toNat = 1075 from rfl]
      omega
    rw [on, ite_eq_right z, s, div_eq_div_iff (by positivity) (by positivity), Nat.cast_mul,
      mul_assoc]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1
    omega

/-- **The exact step** rounds `V` between two neighbors, from some amount of fuel on. -/
theorem near_spec {cosine : W} {g c : W64} {V : ℝ} (hg : g.toNat < 0x3ff0000000000000)
    (g0 : 0 < real64 g) (g1 : real64 g < 1/2)
    (hV : V = TrigSide.wave (cosine != 0#32) (π * real64 g)) (hc : c.toNat < 0x3ff0000000000000)
    (lo : point .binary64 c.toNat < V) (hi : V < point .binary64 (c.toNat + 1)) :
    ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, asif_m64_sinpi_near fuel cosine g c = some y := by
  have parts := fields hg
  obtain ⟨y54, -⟩ := mid_args hc
  extract_lets e f m s at parts
  obtain ⟨m53, eg⟩ := parts
  have test : (BitVec.ule 0x3ff0000000000000#64 g || BitVec.ule 0x3ff0000000000000#64 c) = false := by
    rw [BitVec.ule, BitVec.ule, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
      decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  unfold asif_m64_sinpi_near
  dsimp only
  simp only [test, Bool.cond_false]
  change ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n,
    (match asif_m64_sinpi_above fuel cosine m s ((asif_m64_mid c).m >>> 10)
      ((-10#32) - (asif_m64_mid c).e) with
    | none => none
    | some side => some (c + BitVec.setWidth 64 side)) = some y
  generalize hz : asif_m64_mid c = z at *
  have p : (0:ℝ) < 2^s.toNat := by positivity
  have m0 : 0 < m.toNat := by
    by_contra n
    rw [show m.toNat = 0 by omega, Nat.cast_zero, zero_div] at eg
    linarith
  rw [← eg, div_lt_iff₀ p] at g1
  have ms : 2 * m.toNat < 2^s.toNat := by
    have : (2:ℝ) * m.toNat < 2^s.toNat := by linarith
    exact_mod_cast this
  obtain ⟨n, h⟩ := sinpi_above_ends cosine m s (z.m >>> 10) ((-10#32) - z.e) m0 (by omega)
    (by omega) (by omega) (lt_trans y54 (by norm_num))
  rw [eg, ← hV] at h
  refine ⟨n, _, sine_side hc lo hi ?_ (by rw [hz]), fun fuel hf => ?_⟩
  · -- `V` is not a midpoint.
    have irr : ∀ j : ℤ, (2:ℝ) * (((m.toNat:ℤ):ℝ) * 2^(-(s.toNat:ℤ))) ≠ j := by
      intro j hj
      rw [zpow_neg, zpow_natCast, Int.cast_natCast, ← div_eq_mul_inv] at hj
      have a : (0:ℝ) < j := by rw [← hj]; positivity
      have b : (j:ℝ) < 1 := by
        rw [← hj, ← mul_div_assoc, div_lt_one p]; exact_mod_cast ms
      have a : 0 < j := by exact_mod_cast a
      have b : j < 1 := by exact_mod_cast b
      omega
    have form : real64 g = ((m.toNat:ℤ):ℝ) * 2^(-(s.toNat:ℤ)) := by
      rw [← eg, zpow_neg, zpow_natCast, Int.cast_natCast, div_eq_mul_inv]
    have cut : cut .binary64 c.toNat = ((value Format.binary64.n c.toNat +
        value Format.binary64.n (c.toNat+1) : ℕ) : ℤ) * 2^(-((Format.binary64.q+1 : ℕ):ℤ)) := by
      unfold AsIfReal.Math64.cut
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, Int.cast_natCast]
    rw [hV, form, cut]
    unfold TrigSide.wave
    cases cosine != 0#32
    · exact sin_pi_mul_ne_dyadic _ _ irr
    · exact cos_pi_mul_ne_dyadic _ _ irr
  · rw [h fuel hf]

end AsIfReal.Math64.Turn
