import AsIfReal.Exp
import AsIfReal.Asin
import AsIf.MathCore.ExpNegSqAll

/-!
**The C function `as_if_exp_neg_sqf_cr` rounds `exp (-x^2)` correctly for every binary32 input.**
-/

namespace AsIfReal.ExpNegSq
open AsIf AsIf.Exp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Softsign
open AsIf.Exp2 (entry)
open AsIf.ExpNegSq (expo Far minusSq)

set_option maxRecDepth 10000

/-- A word of a magnitude: its value is `|x|`. -/
theorem mag_real (x : W) : real (x &&& 0x7fffffff#32) = |real x| := by
  have T : (0:ℝ) < 2^149 := by positivity
  have a := (val_code x).1
  have b := (val_code (x &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (x &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← a] at c
  have e : (val (x &&& 0x7fffffff#32) : ℝ) = |(val x : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; congr 1; omega
  unfold real
  rw [e, abs_div, abs_of_pos T]

/-- The square of a word of at least `2^-13` is exact. -/
theorem square_valid {a : W} {e : ℕ} (fa : finite a) (a0 : 1/2^13 ≤ real a) (he : e ≤ 7)
    (h : real a^2 ≤ 2^e*(1-1/2^24)) : AsIf.Exp.Valid (minusSq a) e ∧ realPair (minusSq a) = -real a^2 := by
  show AsIf.Exp.Valid ⟨fneg (asif_df_2prod a a).hi, fneg (asif_df_2prod a a).lo⟩ e ∧
    real (fneg (asif_df_2prod a a).hi) + real (fneg (asif_df_2prod a a).lo) = -real a^2
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have E0 : (0:ℝ) < 2^e := by positivity
  have a00 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f2, -⟩ := mul_real fa fa (by
    rw [← pow_two, abs_of_nonneg (by positivity)]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) a0) (le_trans (by norm_num) a0)
  generalize asif_df_2prod a a = q at *
  have on := ok_neg o
  have os := o.small
  have sq : 0 < real a^2 := by positivity
  have d : dv q = real q.hi + real q.lo := rfl
  rw [← pow_two] at ev
  refine ⟨⟨on.hi, on.lo, ?_, he, ?_⟩, ?_⟩
  · have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
    have s := on.small
    dsimp only at s ⊢
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at s
    rw [mul_comm]
    exact_mod_cast s
  · have n : |real (fneg q.hi)| = ((val (fneg q.hi)).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
    have : |real q.hi| ≤ 2^e := by
      have := abs_le.mp os
      have h0 : 0 < real q.hi := by
        by_contra c
        have c := not_lt.mp c
        rw [abs_of_nonpos c] at this
        norm_num at *; linarith
      rw [abs_of_pos h0] at this ⊢
      have k : real q.hi*(1-1/2^24) ≤ 2^e*(1-1/2^24) := by norm_num at *; linarith
      exact le_of_mul_le_mul_right k (by norm_num)
    rw [real_neg, abs_neg] at n
    rw [n, div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this
  · rw [real_neg, real_neg]; linarith

/-- The core at `-a^2`. -/
theorem computed {a : W} (fa : finite a) {e : ℕ} (a0 : 1/2^13 ≤ real a) (he : e ≤ 7)
    (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    Computed (-real a^2) e (asif_exp_df_scaled (minusSq a)).1 (asif_exp_df_scaled (minusSq a)).2 := by
  obtain ⟨v, d⟩ := square_valid fa a0 he h
  have c := exp_core v
  rw [d] at c
  exact ⟨c.1, c.2.1, he, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

set_option exponentiation.threshold 400 in
/-- **An input that a sweep clears**: its exponent is exact. -/
theorem of_far {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) (hX : |X| ≤ 128) {E m : ℕ}
    (hE : X = (expo E m : ℝ)/2^80) (far : Far e E m) : Nearest (exp X) (asif_mc_scale_df_pow2 v k) := by
  obtain ⟨c, c1, c2, far⟩ := far
  obtain ⟨L1, L2, L3⟩ := LN_near
  have l := ln2_bounds
  have Y : ((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80 = (expo E m : ℝ)/2^80 - (2*c+1)*((LN:ℝ)/2^80) := by
    push_cast; ring
  have size : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ (LN:ℝ)/2^80 := by
    have a : |expo E m - (2*c+1)*LN| ≤ (LN : ℤ) := by rw [abs_le]; constructor <;> linarith
    have a : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)| ≤ (LN : ℝ) := by exact_mod_cast a
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr
  have n1 : (1:ℝ)/2^80 ≤ 1/2^30 := by norm_num
  have n2 : (0.6932:ℝ)/64 + 1/2^30 ≤ 0.010832 := by norm_num
  have size' : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ 0.010832 := by linarith [l.2]
  have step : |X - (expo E m : ℝ)/2^80| ≤ 1.01/2^57 := by rw [hE]; norm_num
  have near := centre (c := c) hX step (by norm_num) L1 L2 (by rw [← Y]; linarith)
  rw [← Y] at near
  have near : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 :=
    near.trans (by norm_num)
  have inside : Inside (X - (2*c+1)*(log 2/64)) := by
    have n3 : (1:ℝ)/2^56 + 1/2^80 ≤ 1/2^29 := by norm_num
    unfold Inside
    rw [abs_le] at *
    constructor <;> linarith [near.1, near.2, size.1, size.2]
  exact h.nearest inside (sides_of_clear inside size' near far (h.near c))

/-- A positive word from `2^-37` to `2^7` as `m/2^g`. -/
theorem word_pos {a : W} (lo : 90*2^23 ≤ a.toNat) (hi : a.toNat < 0x43800000) :
    real a = ((2^23 + a.toNat % 2^23 : ℕ) : ℝ)/2^(150 - a.toNat/2^23) ∧
      wordOf (150 - a.toNat/2^23) ((2^23 + a.toNat % 2^23 : ℕ) : ℤ) = a := by
  have m : a.toNat % 2^31 = a.toNat := Nat.mod_eq_of_lt (by omega)
  obtain ⟨g, s, hg, hs, sn, -, -, v, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [m] at hg hs
  have s0 : s = ((2^23 + a.toNat % 2^23 : ℕ) : ℤ) := by
    have : ¬ s < 0 := fun h => by have := sn.mp h; omega
    omega
  subst hg s0
  exact ⟨real_shape (by omega) v, w⟩

set_option maxRecDepth 100000 in
/-- A hard input: the table holds the right result. -/
theorem nearest_hard {a y : W} (ok : ExpNegSq.hardOk a y = true) : Nearest (exp (-real a^2)) y := by
  unfold ExpNegSq.hardOk at ok
  extract_lets g m base s c P K at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, a1⟩, a2⟩, sq⟩, cell⟩, top⟩, pos⟩, k1⟩, k2⟩, lo⟩, hi⟩ := ok
  have ra := (word_pos (by omega) a2).1
  change real a = (m : ℝ)/2^g at ra
  have X : -real a^2 = s*(base*2^(60-60) : ℕ)/2^160 := by
    rw [ra]
    change -((m:ℝ)/2^g)^2 = ((-((m*m : ℕ) : ℤ) : ℤ) : ℝ)*((2^(160-2*g)*2^(60-60) : ℕ) : ℝ)/2^160
    rw [show (2:ℝ)^160 = 2^(160-2*g)*(2^g*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
    push_cast; field_simp
  have hX : |-real a^2| ≤ 128 := by
    have q : m*m*2^(160-2*g) ≤ (128*(2^g*2^g))*2^(160-2*g) := by
      rw [show 128*(2^g*2^g)*2^(160-2*g) = 2^167 by
        rw [← pow_add, show 128 = 2^7 from rfl, ← pow_add, ← pow_add]; congr 1; omega]
      exact sq
    have q := Nat.le_of_mul_le_mul_right q (by positivity)
    have q : ((m*m : ℕ) : ℝ) ≤ ((128*(2^g*2^g) : ℕ) : ℝ) := by exact_mod_cast q
    push_cast at q
    rw [abs_neg, abs_of_nonneg (by positivity), ra, div_pow, div_le_iff₀ (by positivity), pow_two, pow_two]
    exact q
  have near : |(P:ℝ)/(3628800*2^1700) - fraction c (-real a^2)| ≤ 1/2^86 :=
    (point_near hX (by rw [X, _root_.sub_self, abs_zero]; positivity) cell).2.2
  have near := abs_le.mp near
  have split (i : ℕ) : (((mid i : ℤ)*units (1550-K).toNat : ℤ) : ℝ) =
      cut i*(2:ℝ)^(-K)*(3628800*2^1700) := by
    have e : (2:ℝ)^(1550 - K).toNat = 2^1550*(2:ℝ)^(-K) :=
      split_power (by push_cast; ring) (by omega)
    unfold units cut
    push_cast
    rw [e, pow_split (a := 1550) (b := 150) (c := 1700) rfl]
    generalize (2:ℝ)^1550 = B
    field_simp
  have eD := margin_real
  have N0 : (0:ℝ) < 3628800*2^1700 := by positivity
  have eP : (P:ℝ) = (P:ℝ)/(3628800*2^1700)*(3628800*2^1700) := by field_simp
  have lo : (((mid (y.toNat-1) : ℤ)*units (1550-K).toNat : ℤ) : ℝ) + (units 1615 : ℤ) < (P:ℝ) := by
    exact_mod_cast lo
  have hi : (P:ℝ) + (units 1615 : ℤ) < (((mid y.toNat : ℤ)*units (1550-K).toNat : ℤ) : ℝ) := by
    exact_mod_cast hi
  rw [split, eD, eP, ← add_mul] at lo hi
  clear eP eD split
  generalize (P:ℝ)/(3628800*2^1700) = p at *
  generalize (3628800:ℝ)*2^1700 = N at *
  have lo := lt_of_mul_lt_mul_right lo N0.le
  have hi := lt_of_mul_lt_mul_right hi N0.le
  have n1 : (1:ℝ)/2^86 < 1/2^85 := by norm_num
  have two (i : ℕ) : cut i = 2^K*(cut i*(2:ℝ)^(-K)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have K0 : (0:ℝ) < 2^K := by positivity
  rw [exp_split c (-real a^2)]
  refine nearest_between top pos ?_ ?_
  · rw [two]; exact mul_lt_mul_of_pos_left (by linarith [near.1]) K0
  · rw [two y.toNat]; exact mul_lt_mul_of_pos_left (by linarith [near.2]) K0

/-- What the runs provide. -/
def Cover : Prop := ∀ g m : ℕ, 20 ≤ g → g ≤ 36 → 2^23 ≤ m → m < 2^24 → (g = 20 → m < 0xA33333) → ExpNegSq.Located g m

/-- **An input of the arithmetic**, not in the table. -/
theorem nearest_main (loc : Cover) {a : W} (lo : 0x39000000 ≤ a.toNat) (hi : a.toNat < 0x41233333)
    (soft : a ∉ ExpNegSq.hardWords) : Nearest (exp (-real a^2)) (ExpNegSq.main a) := by
  obtain ⟨ra, wa⟩ := word_pos (a := a) (by omega) (by omega)
  have g1 : 20 ≤ 150 - a.toNat/2^23 := by omega
  have g2 : 150 - a.toNat/2^23 ≤ 36 := by omega
  have m1 : 2^23 ≤ 2^23 + a.toNat % 2^23 := by omega
  have m2 : 2^23 + a.toNat % 2^23 < 2^24 := by omega
  have top : 150 - a.toNat/2^23 = 20 → 2^23 + a.toNat % 2^23 < 0xA33333 := by omega
  have fa : finite a := by show a.toNat % F.sign < F.inf; rw [F_sign, F_inf]; omega
  generalize 150 - a.toNat/2^23 = g at ra wa g1 g2 top
  generalize 2^23 + a.toNat % 2^23 = m at ra wa m1 m2 top
  obtain ⟨r, sw, pts, rg, rlo, rhi, re, fit⟩ := loc g m g1 g2 m1 m2 top
  have a0 : 1/2^13 ≤ real a := by
    have : 2^g ≤ m*2^13 := by
      calc 2^g ≤ 2^36 := Nat.pow_le_pow_right (by norm_num) g2
        _ = 2^23*2^13 := by norm_num
        _ ≤ m*2^13 := Nat.mul_le_mul_right _ m1
    have : ((2^g : ℕ) : ℝ) ≤ ((m*2^13 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [ra, div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (2:ℝ)^13 = 8192 by norm_num]
    exact this
  have sq : real a^2 ≤ 2^r.e*(1-1/2^24) := by
    have mm : m*m*16777216 ≤ 2^(r.e+2*g)*16777215 :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))) fit
    have q : ((m*m*16777216 : ℕ) : ℝ) ≤ ((2^(r.e+2*g)*16777215 : ℕ) : ℝ) := by exact_mod_cast mm
    have h2 : (2:ℝ)^(r.e+2*g) = 2^r.e*(2^g)^2 := by rw [pow_add, ← pow_mul, mul_comm g 2, pow_mul]
    push_cast at q
    rw [h2] at q
    rw [ra, div_pow, div_le_iff₀ (by positivity)]
    have p : (0:ℝ) < 2^r.e*(2^g)^2 := by positivity
    nlinarith
  have C := computed fa a0 re sq
  have hX : |-real a^2| ≤ 128 := by
    have : (2:ℝ)^r.e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) re
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  unfold ExpNegSq.main
  subst wa
  by_cases sk : m - r.lo ∈ r.skip
  · have p := ExpNegSq.Run.of_points pts sk (by omega)
    rw [show r.lo + (m - r.lo) = m by omega, rg] at p
    obtain ⟨c, cell, n, hk, ok⟩ := ExpNegSq.point_sound soft p
    refine C.of_point hX (base := 2^(160-2*g)) (g := 60) (s := -((m*m : ℕ) : ℤ)) ?_ cell hk ok
    have : -real (wordOf g (m : ℤ))^2 - (-((m*m : ℕ) : ℤ) : ℤ)*((2^(160-2*g)*2^(60-60) : ℕ) : ℝ)/2^160 = 0 := by
      rw [ra, show (2:ℝ)^160 = 2^(160-2*g)*(2^g*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
      push_cast; field_simp; ring
    rw [this, abs_zero]; positivity
  · have far := ExpNegSq.Run.far sw rlo rhi sk
    rw [rg] at far
    refine of_far C hX ?_ far
    unfold expo
    rw [ra, show (2:ℝ)^80 = 2^(80-2*g)*(2^g*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
    push_cast; field_simp

/-- `exp (-x^2)` for every finite `x`, given the runs. -/
theorem correct_of (loc : Cover) {x : BitVec 32} (fx : finite x) :
    Nearest (exp (-(real x)^2)) (as_if_exp_neg_sqf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have mt := AsIf.Atan.mag_toNat x
  have ma : real (AsIf.Atan.mag x) = |real x| := mag_real x
  have sq : (real x)^2 = (real (AsIf.Atan.mag x))^2 := by rw [ma, sq_abs]
  have P : (0:ℝ) < 2^149 := by positivity
  have av : |real x| = ((value F.n (x.toNat % 2^31) : ℕ) : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos P, ← (val_code x).1, ← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with a | a
  · rw [ExpNegSq.eq_one a]
    have v : value F.n (x.toNat % 2^31) < 2^136 := by
      have := value_strict a
      rwa [show value F.n 0x39000000 = 2^136 by decide +kernel] at this
    have v : ((value F.n (x.toNat % 2^31) : ℕ) : ℝ) < 2^136 := by exact_mod_cast v
    have b : |real x| < 1/2^13 := by
      rw [av, div_lt_iff₀ P]
      calc _ < (2:ℝ)^136 := v
        _ = _ := by norm_num
    have t : |-(real x)^2| ≤ 1/2^25 := by
      rw [abs_neg, ← sq_abs, abs_of_nonneg (by positivity)]
      have z := abs_nonneg (real x)
      nlinarith
    exact nearest_one (exp_tiny t).1 (exp_tiny t).2
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41233333 with b | b
  · rw [sq]
    rcases ExpNegSq.eq_main a b with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · rw [r]
      have ok := List.all_eq_true.mp ExpNegSq.hard_ok l hl
      rw [← e] at ok
      exact nearest_hard ok
    · rw [r]
      exact nearest_main loc (by rw [mt]; exact a) (by rw [mt]; exact b) (ExpNegSq.soft_mag n)
  · rw [ExpNegSq.eq_zero b f.le]
    apply nearest_zero
    have v : 10695475*2^129 ≤ value F.n (x.toNat % 2^31) := by
      have := value_le.mpr b
      rwa [show value F.n 0x41233333 = 10695475*2^129 by decide +kernel] at this
    have v : ((10695475*2^129 : ℕ) : ℝ) ≤ ((value F.n (x.toNat % 2^31) : ℕ) : ℝ) := by exact_mod_cast v
    have big : 10695475/2^20 ≤ |real x| := by
      rw [av, le_div_iff₀ P]
      calc (10695475/2^20 : ℝ)*2^149 = ((10695475*2^129 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := v
    have l := abs_le.mp ln2_near
    have n : 150*(ln2 + 1/2^99) ≤ (10695475/2^20)^2 := by unfold ln2; norm_num
    have s2 : (10695475/2^20 : ℝ)^2 ≤ (real x)^2 := by
      rw [← sq_abs (real x)]; exact pow_le_pow_left₀ (by positivity) big 2
    calc exp (-(real x)^2) ≤ exp (-(log 2*(150:ℕ))) := exp_le_exp.mpr (by push_cast; linarith [l.2])
      _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]

end AsIfReal.ExpNegSq

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane Real

/-- **`as_if_exp_neg_sqf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `e^(-x^2)`, ties to even, with gradual underflow. -/
theorem exp_neg_sqf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (exp (-(real x)^2)) (as_if_exp_neg_sqf_cr x) :=
  ExpNegSq.correct_of (fun _ _ g1 g2 m1 m2 top => AsIf.ExpNegSq.locate g1 g2 m1 m2 top) fx

/-- The remaining inputs: both infinities give `+0`, and a NaN gives a NaN. -/
theorem exp_neg_sqf_special : as_if_exp_neg_sqf_cr 0x7f800000#32 = 0#32 ∧
    as_if_exp_neg_sqf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_exp_neg_sqf_cr x).toNat % 2^31 := by
  refine ⟨AsIf.ExpNegSq.eq_zero (by decide) (by decide), AsIf.ExpNegSq.eq_zero (by decide) (by decide), fun x h => ?_⟩
  rw [AsIf.ExpNegSq.eq_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
