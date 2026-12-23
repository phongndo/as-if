import AsIfReal.Expm1
import AsIf.MathCore.LaplaceTable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
**The C function `as_if_laplace_cdff_cr` rounds the Laplace distribution function correctly for every binary32 input.**

The function is `e^x/2` below 0 and `1 - e^-x/2` above. Below 0 the sweeps of `expf` serve, down to the inputs whose
result is subnormal; these have a sweep of their own. Above 0 the sweeps are those of `2 - e^t` for `t = -x`.
-/

namespace AsIfReal.Laplace
open AsIf AsIf.Hyp AsIf.Laplace AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Exp (LN taylor wordOf gapOf inCell offset pairOk precise)
open AsIf.Exp2 (entry)
open AsIf.Atan (mag mag_toNat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! ### Half of an exponential -/

/-- `AsIfReal.sides_of_clear` for the midpoints of any binade `K`. -/
theorem sides_low {K c Y : ℤ} {e : ℕ} {X U : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (far : ∀ z : ℤ, z % 2 = 1 → entry (2*(c%32).toNat+1)*((76 + 21*2^e)*2^398) ≤
      ((entry (2*(c%32).toNat+1) : ℤ)*Poly.eval taylor Y - z*2^gapOf K).natAbs)
    (err : |U - fraction c X| ≤ (17 + 5*2^e)/2^48*fraction c X) (z : ℤ) (hz : z % 2 = 1) :
    SameSide U (fraction c X) (z*half K) z := by
  have Tn := taylor_near rfl hY
  have C := exp_close inside near (by norm_num)
  have both : |(Poly.eval taylor Y : ℝ)/2^448 - exp (X - (2*c+1)*(log 2/64))| ≤ 0.75/2^48 :=
    join_near Tn C (by norm_num)
  have F := fraction_near inside (by norm_num) both
  have far := far z hz
  have far : (entry (2*(c%32).toNat+1) : ℝ)*((76 + 21*2^e)*2^398) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)*(Poly.eval taylor Y : ℝ) - z*2^gapOf K| := by
    -- A name for the big power keeps the casts from evaluating it.
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2^398 := ⟨_, rfl⟩
    have cN : (N:ℝ) = 2^398 := by rw [hN, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hN] at far
    rw [← cN]
    have := (Nat.cast_le (α := ℝ)).mpr far
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  obtain ⟨-, l2, l3⟩ := lead_near c
  rw [half_eq]
  generalize (Poly.eval taylor Y : ℝ) = P at *
  generalize fraction c X = W at *
  have sep : (entry (2*(c%32).toNat+1) : ℝ)/2^100*((76 + 21*2^e)/2^50) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf K/2^548)| := by
    have S : (0:ℝ) < 2^548 := by positivity
    rw [show (entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf K/2^548) =
      ((entry (2*(c%32).toNat+1) : ℝ)*P - z*2^gapOf K)/2^548 by
        rw [pow_split (a := 100) (b := 448) (c := 548) rfl]; field_simp, abs_div, abs_of_pos S, le_div_iff₀ S]
    refine le_trans (le_of_eq ?_) far
    rw [show (2:ℝ)^548 = 2^100*(2^50*2^398) by rw [← pow_add, ← pow_add]]; field_simp
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  generalize P/2^448 = T at *
  generalize (z:ℝ)*((2:ℝ)^gapOf K/2^548) = m at *
  have e0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize (2:ℝ)^e = p at *
  have E0 : 0 < E := by linarith
  -- `W` is at most `1.012*E`.
  have W1 : W ≤ 1.012*E := by
    have t : T ≤ 1.0112 := by
      have := (abs_le.mp both).2
      have := (exp_inside inside).2
      have n : (0.75:ℝ)/2^48 ≤ 0.0001 := by norm_num
      linarith
    have := (abs_le.mp F).2
    have n : (1.1:ℝ)*(0.75/2^48) ≤ 0.0008 := by norm_num
    have a := mul_le_mul_of_nonneg_left t E0.le
    have b := mul_le_mul_of_nonneg_left n E0.le
    linarith
  have err : |U - W| ≤ E*((17.21 + 5.06*p)/2^48) := by
    refine err.trans ?_
    calc (17 + 5*p)/2^48*W ≤ (17 + 5*p)/2^48*(1.012*E) := by gcongr
      _ = E*((17*1.012 + 5*1.012*p)/2^48) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have room : E*((17.21 + 5.06*p)/2^48) + E*(1.1*(0.75/2^48)) < E*((76 + 21*p)/2^50) := by
    rw [← mul_add]
    apply mul_lt_mul_of_pos_left _ E0
    have : (17.21 + 5.06*p)/2^48 + 1.1*(0.75/2^48) = (72.14 + 20.24*p)/2^50 := by norm_num; ring
    rw [this]; gcongr <;> norm_num
  have err := abs_le.mp err
  have F := abs_le.mp F
  rcases le_total 0 (E*T - m) with pos | neg
  · rw [abs_of_nonneg pos] at sep
    left; constructor <;> linarith [err.1, F.1]
  · rw [abs_of_nonpos neg] at sep
    right; left; constructor <;> linarith [err.2, F.2]

/-- The core with its exponent lowered by 1, if the computed value and the exact one lie between the same midpoints. -/
theorem half_nearest {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) {c K : ℤ}
    (inside : Inside (X - (2*c+1)*(log 2/64))) (hK : K = c/32 - 1)
    (sides : ∀ z : ℤ, z % 2 = 1 →
      SameSide (realPair v*(2:ℝ)^(k.toInt - c/32)) (fraction c X) (z*half K) z) :
    Nearest (exp X/2) (asif_mc_scale_df_pow2 v (k - 1#32)) := by
  have t := tiny_error h.size
  have err := h.err
  have near := h.near c
  have range := fraction_range inside
  have lo := h.low
  have hi := h.high
  have small := h.small
  have pred : (k - 1#32).toInt = k.toInt - 1 := toInt_pred (by omega)
  generalize ((17:ℝ) + 5*2^e)/2^48 = q at *
  -- The pair itself lies between 1/4 and 4.
  have ends : 1/4 ≤ realPair v ∧ realPair v ≤ 4 := by
    generalize exp X*(2:ℝ)^(-k.toInt) = w at *
    have : q*w ≤ 1/2^38*2.02 := by gcongr
    have n : (1:ℝ)/2^38*2.02 ≤ 0.01 := by norm_num
    have := abs_le.mp err
    constructor <;> linarith [this.1, this.2]
  have S : ((val v.hi + val v.lo : ℤ) : ℝ) = realPair v*2^149 := by
    unfold realPair real; push_cast; field_simp
  have N := nearest_scaled (k := k - 1#32) h.pair
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val v.hi + val v.lo : ℤ) : ℝ) := by
        rw [S, show ((2^147 : ℤ) : ℝ) = 1/4*2^149 by norm_num]
        exact mul_le_mul_of_nonneg_right ends.1 (by positivity)
      exact_mod_cast this)
    (by
      have : ((val v.hi + val v.lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        rw [S, show ((2^151 : ℤ) : ℝ) = 4*2^149 by norm_num]
        exact mul_le_mul_of_nonneg_right ends.2 (by positivity)
      exact_mod_cast this) (by omega) (by omega)
  have e1 : realPair v*(2:ℝ)^(k - 1#32).toInt = 2^K*(realPair v*(2:ℝ)^(k.toInt - c/32)) := by
    rw [pred, hK, mul_left_comm, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have e2 : exp X/2 = 2^K*fraction c X := by
    rw [exp_split c X, hK, zpow_sub_one₀ (by norm_num)]; ring
  rw [show (⟨v.hi, v.lo⟩ : DF) = v from rfl, e1] at N
  rw [e2]
  generalize realPair v*(2:ℝ)^(k.toInt - c/32) = U at *
  generalize fraction c X = w at *
  have : q*w ≤ 1/2^38*3 := by gcongr <;> linarith [range.1, range.2]
  have n1 : (1:ℝ) - 1/2^26 ≤ 1 - 1/2^28 - 1/2^38*3 := by norm_num
  have n2 : (2:ℝ)*(1 + 1/2^27) + 1/2^38*3 ≤ 2*(1 + 1/2^26) := by norm_num
  have n3 : (0:ℝ) < 1/2^38*3 := by norm_num
  have a := abs_le.mp near
  exact nearest_of_sides N (by linarith [a.1, range.1]) (by linarith [a.2, range.2])
    (by linarith [range.1]) (by linarith [range.2]) sides

/-- Down to `-86.63` the results are normal: halving keeps the midpoints. -/
theorem normal_cell {X : ℝ} {c : ℤ} (inside : Inside (X - (2*c+1)*(log 2/64))) (lo : -86.633 ≤ X) : -125 ≤ c/32 := by
  have l := ln2_bounds
  by_contra n
  have h : (2*c+1 : ℤ) ≤ -8001 := by omega
  have h : (2*(c:ℝ)+1) ≤ -8001 := by exact_mod_cast h
  have m := mul_le_mul_of_nonneg_right h (show 0 ≤ log 2/64 by linarith [l.1])
  have a := (abs_le.mp inside).2
  have n1 : (1:ℝ)/2^29 ≤ 0.001 := by norm_num
  linarith [l.1]

/-! ### Reading the input -/

/-- The words between two bounds in units of `2^-149`. -/
theorem value_range {t : W} {a b : ℕ} (lo : a ≤ t.toNat % 2^31) (hi : t.toNat % 2^31 < b) :
    value F.n a ≤ (val t).natAbs ∧ (val t).natAbs < value F.n b := by
  have c := (val_code t).1
  rw [c]
  refine ⟨value_le.mpr lo, ?_⟩
  apply Nat.lt_of_not_le; intro n
  have := value_le.mp n
  omega

theorem point_real {t : W} {g : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val t = s*2^(149-g)) :
    |real t - s*(2^100*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
  have : real t - s*(2^100*2^(60-g) : ℕ)/2^160 = 0 := by
    rw [real_shape hg e, show (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
    push_cast; field_simp; ring
  rw [this, abs_zero]; positivity

theorem step_real {t : W} {g st : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val t = s*2^(149-g)) (hs : st = 2^(80-g)) :
    (st:ℝ)*s/2^80 = real t := by
  rw [real_shape hg e, hs, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
  push_cast; field_simp

theorem mix_low (X : ℝ) : mixAt lowMix X/((2:ℕ):ℝ) = exp X/2 := by
  unfold mixAt lowMix; push_cast; ring
theorem mix_high (X : ℝ) : mixAt highMix X = 2 - exp X := by
  unfold mixAt highMix; push_cast; ring

theorem core_at {t : W} (ft : finite t) {g : ℕ} {s : ℤ} (g1 : 17 ≤ g) (g2 : g ≤ 149) (s2 : s.natAbs < 2^24)
    (e : val t = s*2^(149-g)) :
    Computed (real t) (Exp.sizeOf g) (asif_exp_df_scaled ⟨t, 0#32⟩).1 (asif_exp_df_scaled ⟨t, 0#32⟩).2 := by
  refine computed ft (by unfold Exp.sizeOf; omega) ?_
  rw [e, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
  calc s.natAbs*2^(149-g) ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(24+(149-g)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold Exp.sizeOf; omega)

/-- The fields that a check of a single word uses. -/
theorem shaped_real {x : W} (h : shaped x = true) :
    real (fneg (mag x))*2^scaleAt x = signifAt x := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
  have a := of_decide_eq_true a
  have b := of_decide_eq_true b
  rw [real_shape b a]; field_simp

theorem xor_top {n : ℕ} (h : n < 2^31) : n ^^^ 2^31 = 2^31 + n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 31 with c | rfl | c
  · rw [Nat.testBit_two_pow_add_gt c, decide_eq_false (by omega), Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq, decide_eq_true rfl, Bool.xor_true]
  · have a : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) c
    rw [Nat.testBit_lt_two_pow (x := n) (by omega), Nat.testBit_lt_two_pow (x := 2^31+n) (by omega),
      decide_eq_false (by omega)]; rfl

theorem mirror_word {t : W} (s : 2^31 ≤ t.toNat) : fneg (mag t) = t := by
  apply BitVec.eq_of_toNat_eq
  change ((mag t) ^^^ 0x80000000#32).toNat = _
  have lt := t.isLt
  have m := mag_toNat t
  rw [BitVec.toNat_xor, show (0x80000000#32 : W).toNat = 2^31 by rfl,
    xor_top (by omega)]
  omega

/-! ### Negative inputs -/

theorem low_correct {t : W} (ft : finite t) (sg : 2^31 ≤ t.toNat) (lo : 0x33000000 ≤ t.toNat % 2^31)
    (hi : t.toNat % 2^31 < 0x42d40000) (soft : t ∉ hardWords) : Nearest (exp (real t)/2) (low t) := by
  obtain ⟨v1, v2⟩ := value_range lo hi
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at v1
  rw [show value F.n 0x42d40000 = 106*2^149 by decide +kernel] at v2
  have neg : val t < 0 := by
    rcases lt_or_ge (val t) 0 with h | h
    · exact h
    · exfalso
      have := (val_code t).2.2 (by omega)
      omega
  have hX : |real t| ≤ 128 := by
    have : |(val t : ℝ)| ≤ 128*2^149 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (by omega : (val t).natAbs ≤ 128*2^149)
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]; exact this
  by_cases special : t = 0xb3000000#32 ∨ t ∈ Exp.hardWords
  · obtain ⟨a, b⟩ := direct_sound (exp_direct special sg soft)
    have r := shaped_real a
    rw [mirror_word sg] at r
    rw [← mix_low]
    exact nearest_of_between (by norm_num) r hX b
  obtain ⟨edge, hard⟩ := not_or.mp special
  by_cases deep : t = 0xc2ce8ed0#32
  · have z : low t = 0#32 := by
      rw [deep]
      exact BitVec.eq_of_toNat_eq (Nat.beq_eq.mp (lowF_sound deep_zero))
    have r : real (0xc2ce8ed0#32 : W) = -(13536976/2^17) := by
      unfold real; rw [show val (0xc2ce8ed0#32 : W) = -13536976*2^132 by decide +kernel]; push_cast; norm_num
    rw [z, deep, r]
    apply nearest_zero
    have l := Real.log_two_lt_d9
    have e : exp (-(13536976/2^17)) ≤ 1/2^149 := by
      calc exp (-(13536976/2^17)) ≤ exp (-(log 2*(149:ℕ))) := exp_le_exp.mpr (by push_cast; norm_num at l ⊢; linarith)
        _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    calc exp (-(13536976/2^17))/2 ≤ 1/2^149/2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨g, s, g1, g2, s1, s2, e, w⟩ := Exp.word_shape ft v1 (by omega)
  have s0 : s < 0 := by
    apply Int.not_le.mp; intro h
    rw [e] at neg
    exact absurd (Int.mul_nonneg h (by positivity)) (Int.not_le.mpr neg)
  have mag' : (val t).natAbs = s.natAbs*2^(149-g) := by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have g17 : 17 ≤ g := by
    apply Nat.le_of_not_lt; intro lt
    have : g = 16 := by omega
    subst this
    omega
  have C := core_at ft g17 (by omega) s2 e
  have hs := real_shape (by omega) e
  unfold low
  by_cases tl : g = 17 ∧ s < -11355000
  · -- The result may be subnormal.
    obtain ⟨rfl, st⟩ := tl
    obtain ⟨ok, tg, tstep, trel, tlo, thi⟩ := tail_fit
    have b1 : tail.lo ≤ s := by rw [tlo]; omega
    have b2 : s < tail.hi := by rw [thi]; exact st
    by_cases sk : (s - tail.lo).toNat ∈ tail.skip
    · have p := of_pointRange tail_points sk b1 b2
      rw [tg] at p
      have b := point_low w (fun h => (List.mem_cons.mp h).elim deep soft) p
      rw [← mix_low]
      exact nearest_of_between (by norm_num) (word_real (by omega) e) hX b
    · obtain ⟨c, c1, c2, far⟩ := tail_clear ok tail_clears b1 b2 sk
      obtain ⟨inside, size, near⟩ := cell_at hX (step_real (by omega) e tstep) c1 c2
      rw [trel, show (2764:ℕ) = 76 + 21*2^(Exp.sizeOf 17) by decide +kernel] at far
      exact half_nearest C inside rfl (sides_low inside size near far (C.near c))
  · -- The midpoints are those of `e^x`.
    have lowX : -86.633 ≤ real t := by
      rw [hs, le_div_iff₀ (by positivity)]
      by_cases g' : g = 17
      · subst g'
        have : (-11355000:ℤ) ≤ s := by omega
        have : (-11355000:ℝ) ≤ s := by exact_mod_cast this
        have n : (-86.633:ℝ)*2^17 ≤ -11355000 := by norm_num
        linarith
      · have : (-2^24:ℤ) ≤ s := by omega
        have : (-2^24:ℝ) ≤ s := by exact_mod_cast this
        have n : (2:ℝ)^18 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    obtain ⟨r, ok, swept, points, rg, rs, rr, b1, b2, -⟩ := Exp.locate g1 g2 s1 s2 (by
        by_cases g' : g = 17
        · subst g'; omega
        · have : s.natAbs*2^(149-g) ≤ 2^24*2^131 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [← e]; omega) (by rw [← e]; omega)
      (fun h => edge (by rw [← w, h.1, h.2]; decide +kernel))
    have same {c : ℤ} (inside : Inside (real t - (2*c+1)*(log 2/64))) : half (c/32) = half (c/32 - 1) := by
      have := normal_cell inside lowX
      rw [half_normal (by omega), half_normal (by omega)]
    by_cases sk : (s - r.lo).toNat ∈ r.skip
    · have p := Exp.of_pointRange points sk (by omega)
      rw [show r.lo + ((s - r.lo).toNat : ℤ) = s by omega, rg] at p
      obtain ⟨c, cell, n, hk, pair⟩ := Exp.point_sound w hard p
      obtain ⟨inside, -, near⟩ := point_near hX (point_real (by omega) e) cell
      have sides := sides_of_point near pair
      rw [← hk, same inside] at sides
      exact half_nearest C inside rfl sides
    · obtain ⟨c, c1, c2, far⟩ := Exp.Run.clear ok swept b1 b2 sk
      obtain ⟨inside, size, near⟩ := cell_at hX (step_real (by omega) e rs) c1 c2
      rw [rr] at far
      have sides := sides_low inside size near far (C.near c)
      rw [same inside] at sides
      exact half_nearest C inside rfl sides

/-! ### Positive inputs -/

/-- A rounded sum of two words. -/
theorem sum_rounded {h l : W} (fh : finite h) (fl : finite l) (pos : 0 < real h + real l) :
    Nearest (real h + real l) (fadd h l) := by
  have e : real h + real l = ((val h + val l : ℤ) : ℝ)/2^149 := by unfold real; push_cast; ring
  have k : 0 < val h + val l := by
    rw [e] at pos
    by_contra n
    have : ((val h + val l : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp n
    linarith [div_nonpos_of_nonpos_of_nonneg this (show (0:ℝ) ≤ 2^149 by positivity)]
  have c := add_code fh fl (by omega)
  rw [ite_eq_right (by omega), Nat.add_zero] at c
  have N := nearest_code (y := fadd h l) (S := (val h + val l).natAbs) (p := 0) (q := 0)
    (by rw [c, Nat.pow_zero, Nat.mul_one])
  have a : (((val h + val l).natAbs : ℕ) : ℝ) = ((val h + val l : ℤ) : ℝ) := by
    have : (((val h + val l).natAbs : ℕ) : ℤ) = val h + val l := by omega
    rw [← Int.cast_natCast (R := ℝ), this]
  rw [a, pow_zero, div_one, mul_one] at N
  rw [e]; exact N

/-- **The computed `2 - e^X`**, twice the unrounded result. -/
theorem high_value {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) (x0 : X ≤ 0) (x1 : -20 ≤ X) :
    ∃ W : ℝ, Nearest (W/2^1) (fadd (rest v k).hi (rest v k).lo) ∧
      |W - (2 - exp X)| ≤ ((22.2 + 5*2^e)*exp X + 2.01)/2^48 := by
  have q0 : (0:ℝ) ≤ (17 + 5*2^e)/2^48 := by positivity
  have q1 := tiny_error h.size
  obtain ⟨pair, small, sz, err, low, high⟩ := h
  have l := ln2_bounds
  have E0 := exp_pos X
  have E1 : exp X ≤ 1 := exp_le_one_iff.mpr x0
  have k2 : k.toInt ≤ 0 := by
    by_contra n
    have a : (2:ℝ)^(-k.toInt) ≤ 1/2 :=
      (zpow_le_zpow_right₀ (n := -1) (by norm_num) (by omega)).trans (le_of_eq (by norm_num))
    have b : exp X*(2:ℝ)^(-k.toInt) ≤ 1*(1/2) := by gcongr
    linarith
  have k1 : -40 ≤ k.toInt := by
    by_contra n
    have a : (2:ℝ)^(41:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : (2:ℝ)^(41:ℤ) = exp (41*log 2) := by
      rw [show (41:ℝ)*log 2 = log 2*(41:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num), rpow_natCast]
      norm_cast
    have c := add_one_le_exp (X + 41*log 2)
    have d : exp X*(2:ℝ)^(41:ℤ) ≤ 2.02 := le_trans (by gcongr) high
    rw [b, ← exp_add] at d
    linarith [l.1]
  have Q0 : (0:ℝ) < 2^k.toInt := by positivity
  have R0 : (0:ℝ) < 2^(-k.toInt) := by positivity
  have QR : (2:ℝ)^(-k.toInt)*2^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have back : exp X*(2:ℝ)^(-k.toInt)*2^k.toInt = exp X := by rw [mul_assoc, QR, mul_one]
  have hl := pair_ratio pair
  have err' := abs_le.mp err
  have w3 : (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)) ≤ 0.0001 := by
    calc _ ≤ 1/2^38*2.02 := mul_le_mul q1 high (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  have whole : realPair v = real v.hi + real v.lo := rfl
  have H0 : 0 < real v.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hl
    have := abs_le.mp hl
    norm_num at this
    linarith [err'.1, this.2]
  rw [abs_of_pos H0] at hl
  have hl := abs_le.mp hl
  have w4 : (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)) ≤ 0.0001*(exp X*(2:ℝ)^(-k.toInt)) := by
    gcongr; exact q1.trans (by norm_num)
  have h2 : real v.hi ≤ 1.001*(exp X*(2:ℝ)^(-k.toInt)) := by
    norm_num at hl; linarith [err'.2, hl.1]
  have h3 : 0.999*(exp X*(2:ℝ)^(-k.toInt)) ≤ real v.hi := by
    norm_num at hl; linarith [err'.1, hl.2]
  have h4 : 2^k.toInt*real v.hi ≤ 1.001*exp X := by
    calc 2^k.toInt*real v.hi ≤ 2^k.toInt*(1.001*(exp X*(2:ℝ)^(-k.toInt))) := by gcongr
      _ = 1.001*(exp X*(2:ℝ)^(-k.toInt)*2^k.toInt) := by ring
      _ = _ := by rw [back]
  have h5 : 0.98*(2:ℝ)^k.toInt ≤ exp X := by
    calc 0.98*(2:ℝ)^k.toInt ≤ exp X*(2:ℝ)^(-k.toInt)*2^k.toInt := by gcongr
      _ = _ := back
  have rh : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ, Q = 1/2^(-k.toInt).toNat := ⟨_, rfl⟩
  have cQ : (Q:ℝ) = 2^k.toInt := by
    rw [hQ]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, one_div, inv_inv]
  have near := rest_near (Q := Q) pair k1 k2
    (by have : ((97/100 : ℚ) : ℝ) ≤ (Real32.rv v.hi : ℚ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
    (by have : ((Real32.rv v.hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
    (by rw [hQ]; field_simp)
    (by have : ((Q*Real32.rv v.hi : ℚ) : ℝ) ≤ ((11/10 : ℚ) : ℝ) := by push_cast; rw [rh, cQ]; linarith
        exact_mod_cast this)
  obtain ⟨f1, f2, near⟩ := near
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, real_rv, real_rv, cQ] at near
  generalize rest v k = t at *
  have main : |2*(real t.hi + real t.lo) - (2 - exp X)| ≤ ((22.2 + 5*2^e)*exp X + 2.01)/2^48 := by
    have split : 2*(real t.hi + real t.lo) - (2 - exp X) =
        (2*(real t.hi + real t.lo) - (2 - 2^k.toInt*(real v.hi + real v.lo))) -
          (realPair v - exp X*2^(-k.toInt))*2^k.toInt := by
      rw [whole]; linear_combination (-1:ℝ)*back
    rw [split]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ ((2:ℝ)^k.toInt), abs_of_pos Q0]
    calc _ ≤ (206*2^k.toInt + 303*(2^k.toInt*real v.hi) + 201)/100/2^48 +
          (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt))*2^k.toInt := by gcongr
      _ = (206*2^k.toInt + 303*(2^k.toInt*real v.hi) + 201)/100/2^48 + (17 + 5*2^e)/2^48*exp X := by
        rw [mul_assoc _ (exp X*_), back]
      _ = ((2.06*2^k.toInt + 3.03*(2^k.toInt*real v.hi) + 2.01) + (17 + 5*2^e)*exp X)/2^48 := by ring
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith
  refine ⟨2*(real t.hi + real t.lo), ?_, main⟩
  rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]
  refine sum_rounded f1 f2 ?_
  have m := (abs_le.mp main).1
  have b : ((22.2 + 5*2^e)*exp X + 2.01)/2^48 ≤ 0.1 := by
    have p : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) sz
    calc ((22.2 + 5*2^e)*exp X + 2.01)/2^48 ≤ ((22.2 + 5*2^7)*1 + 2.01)/2^48 := by gcongr
      _ ≤ _ := by norm_num
  linarith

set_option maxHeartbeats 2000000 in
theorem high_correct {t : W} (ft : finite t) (sg : 2^31 ≤ t.toNat) (lo : 0x33000000 ≤ t.toNat % 2^31)
    (hi : t.toNat % 2^31 < 0x41a00000) (soft : t ∉ mirrored) : Nearest (1 - exp (real t)/2) (high t) := by
  obtain ⟨v1, v2⟩ := value_range lo hi
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at v1
  rw [show value F.n 0x41a00000 = 20*2^149 by decide +kernel] at v2
  have neg : val t < 0 := by
    rcases lt_or_ge (val t) 0 with h | h
    · exact h
    · exfalso
      have := (val_code t).2.2 (by omega)
      omega
  obtain ⟨g, s, g1, g2, s1, s2, e, w⟩ := Exp.word_shape ft v1 (by omega)
  have s0 : s < 0 := by
    apply Int.not_le.mp; intro h
    rw [e] at neg
    exact absurd (Int.mul_nonneg h (by positivity)) (Int.not_le.mpr neg)
  have mag' : (val t).natAbs = s.natAbs*2^(149-g) := by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have g19 : 19 ≤ g := by
    apply Nat.le_of_not_lt; intro lt
    have : 2^23*2^131 ≤ s.natAbs*2^(149-g) := Nat.mul_le_mul s1 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have C := core_at ft (by omega) (by omega) s2 e
  have hX := word_real (by omega) e
  have x0 : real t ≤ 0 := by
    unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg.le) (by positivity)
  have x1 : -20 ≤ real t := by
    unfold real; rw [le_div_iff₀ (by positivity)]
    have : (-20*2^149 : ℤ) ≤ val t := by omega
    exact_mod_cast this
  have E0 := exp_pos (real t)
  have E1 : exp (real t) ≤ 1 := exp_le_one_iff.mpr x0
  have small : (2:ℝ)^(Exp.sizeOf g) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by unfold Exp.sizeOf; omega)
  obtain ⟨W, N, err⟩ := high_value C x0 x1
  have goal : 1 - exp (real t)/2 = mixAt highMix (real t)/2^1 := by rw [mix_high, pow_one]; ring
  rw [goal]
  unfold high
  have tiny2 : ((22.2 + 5*2^(Exp.sizeOf g))*exp (real t) + 2.01)/2^48 ≤ 2^(0:ℤ)/2^28 := by
    calc _ ≤ ((22.2 + 5*2^7)*1 + 2.01 : ℝ)/2^48 := by gcongr
      _ ≤ _ := by norm_num
  have r1 : 2^(0:ℤ)*(1 - 1/2^27) ≤ mixAt highMix (real t) := by rw [mix_high]; norm_num; linarith
  have r2 : mixAt highMix (real t) ≤ 2^(0:ℤ)*(2*(1 + 1/2^27) + 1/2^40) := by rw [mix_high]; norm_num; linarith
  have at20 : |real t| ≤ 20 := abs_le.mpr ⟨x1, by linarith⟩
  have ma : |((highMix.a : ℤ) : ℝ)| = 1 := by unfold highMix; norm_num
  have mb : |((highMix.b : ℤ) : ℝ)| = 0 := by unfold highMix; norm_num
  rw [← mix_high] at err
  by_cases patch : 26 ≤ g
  · obtain ⟨r, mem, rg, ok, rmix, rK, rd, rrel, b1, b2⟩ := find_patch (s := s) patch g2 (by omega) (by omega)
    obtain ⟨swept, points⟩ := all_patches r mem
    by_cases sk : (s - r.lo).toNat ∈ r.skip
    · have p := of_pointRange points sk b1 b2
      rw [rg, rmix] at p
      have z := nearest_of_between (den := 2) (by norm_num) hX (at20.trans (by norm_num)) (point_high w soft p)
      rw [Nat.cast_ofNat] at z
      rw [pow_one]; exact z
    · have quarter : |real t| ≤ 1/4 := by
        have h := (scale_bounds hX s1 s2.le).2
        refine h.trans ?_
        rw [div_le_iff₀ (by positivity)]
        calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      have e0 : Exp.sizeOf g = 0 := by unfold Exp.sizeOf; omega
      rw [e0] at err tiny2
      rw [← rmix] at err r1 r2 ma mb ⊢
      rw [← rK] at r1 r2 tiny2
      refine patch_nearest (j := 1) quarter (by rw [rg]; exact hX) ok (by omega) swept b1 b2 sk (by norm_num)
        (by omega) r1 r2 err ?_ tiny2 N
      rw [ma, mb, rrel, rd, pow_zero]
      have c : |real t|^3 ≤ (1/4)^3 := by gcongr
      calc _ ≤ (1+0)*((1/4:ℝ)^3/2^63) + ((22.2 + 5*2^0)*1 + 2.01)/2^48 := by gcongr; norm_num
        _ < _ := by norm_num
  · obtain ⟨r, mem, rg, ok, rmix, rK, rr1, rr2, b1, b2⟩ := find_span (s := s) g19 (by omega) (by omega) (by omega)
      (by rintro rfl; omega)
    obtain ⟨swept, points⟩ := all_spans r mem
    by_cases sk : (s - r.lo).toNat ∈ r.skip
    · have p := of_pointRange points sk b1 b2
      rw [rg, rmix] at p
      have z := nearest_of_between (den := 2) (by norm_num) hX (at20.trans (by norm_num)) (point_high w soft p)
      rw [Nat.cast_ofNat] at z
      rw [pow_one]; exact z
    · have cr1 : (r.r1:ℝ) = 94 + 21*2^(Exp.sizeOf g) := by rw [rr1]; push_cast; rfl
      have cr2 : (r.r2:ℝ) = 9 := by rw [rr2]; norm_num
      rw [← rmix] at err r1 r2 ma mb ⊢
      rw [← rK] at r1 r2 tiny2
      refine span_nearest (j := 1) (at20.trans (by norm_num)) ok swept b1 b2 sk
        (step_real (by omega) e (by unfold Span.step; rw [rg])) (by norm_num) (by omega) r1 r2 err ?_ tiny2 N
      rw [ma, mb, cr1, cr2]
      have p0 : (0:ℝ) ≤ 2^(Exp.sizeOf g) := by positivity
      generalize (2:ℝ)^(Exp.sizeOf g) = p at *
      have pe : 0 ≤ p*exp (real t) := mul_nonneg p0 E0.le
      rw [show 0.9/2^48*(1*exp (real t) + 0*exp (-real t)) + ((22.2 + 5*p)*exp (real t) + 2.01)/2^48 =
        (92.4*exp (real t) + 20*(p*exp (real t)) + 8.04)/2^50 by ring,
        show (0.988*(94 + 21*p)*exp (real t) + 9 : ℝ) = 92.872*exp (real t) + 20.748*(p*exp (real t)) + 9 by ring]
      gcongr ?_/2^50
      linarith

/-! ### The ends -/

/-- Values that round to 1/2. -/
theorem nearest_half {v : ℝ} (lo : 1/2 - 1/2^26 < v) (hi : v < 1/2 + 1/2^25) : Nearest v 0x3f000000#32 := by
  have c1 : cut 0x3effffff = 1/2 - 1/2^26 := by
    unfold cut
    rw [show mid 0x3effffff = 2^149-2^124 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have c2 : cut 0x3f000000 = 1/2 + 1/2^25 := by
    unfold cut
    rw [show mid 0x3f000000 = 2^149+2^125 by decide +kernel]
    norm_num
  exact nearest_between (by decide) (by decide) (by rw [← c1] at lo; exact lo)
    (by rw [← c2] at hi; exact hi)

/-- The distribution function. -/
noncomputable def cdf (x : ℝ) : ℝ := if x < 0 then exp x/2 else 1 - exp (-x)/2

/-- It is the integral of the density. -/
theorem cdf_integral (x : ℝ) : ∫ t in Set.Iic x, exp (-|t|)/2 = cdf x := by
  have left {y : ℝ} (hy : y ≤ 0) : ∫ t in Set.Iic y, exp (-|t|)/2 = exp y/2 := by
    rw [← integral_exp_Iic y, ← MeasureTheory.integral_div]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have : t ≤ 0 := le_trans ht hy
    simp only [abs_of_nonpos this, _root_.neg_neg]
  unfold cdf
  split
  · rename_i h; exact left h.le
  · rename_i h
    have h := not_lt.mp h
    have int0 : MeasureTheory.IntegrableOn (fun t : ℝ => exp (-|t|)/2) (Set.Iic 0) := by
      refine MeasureTheory.IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).div_const 2) (fun t ht => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (show t ≤ 0 from ht), _root_.neg_neg]
    have cont : Continuous fun t : ℝ => exp (-|t|)/2 := by fun_prop
    have int1 : MeasureTheory.IntegrableOn (fun t : ℝ => exp (-|t|)/2) (Set.Ioc 0 x) :=
      (cont.integrableOn_Icc (a := 0) (b := x)).mono_set Set.Ioc_subset_Icc_self
    rw [← Set.Iic_union_Ioc_eq_Iic h, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      int0 int1, left le_rfl, exp_zero, ← intervalIntegral.integral_of_le h]
    have d : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => -exp (-t)/2) (exp (-|t|)/2) t := by
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      rw [abs_of_nonneg ht.1]
      have := ((hasDerivAt_neg t).exp.neg.div_const 2)
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable _ _), neg_zero, exp_zero]
    ring

end AsIfReal.Laplace

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Laplace
open AsIf.Atan (mag mag_toNat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- **`as_if_laplace_cdff_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the result is
the binary32 number nearest to the distribution function, ties to even, with gradual underflow. -/
theorem laplace_cdff_correct {x : BitVec 32} (fx : finite x) :
    Nearest (if real x < 0 then exp (real x)/2 else 1 - exp (-real x)/2) (as_if_laplace_cdff_cr x) := by
  have f := AsIf.Exp.fields fx
  have lt := x.isLt
  have size : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), ← (val_code x).1, Nat.cast_natAbs, Int.cast_abs]
  have above {b : ℕ} (h : b ≤ x.toNat % 2^31) : (value F.n b : ℝ)/2^149 ≤ |real x| := by
    rw [size]; gcongr; exact value_le.mpr h
  by_cases s : x.toNat % 2^31 < 0x33000000
  · -- Near 0.
    rw [AsIf.Laplace.eq_tiny s]
    have b : |real x| ≤ 1/2^25 := by
      have v := value_le.mpr (show x.toNat % 2^31 ≤ 0x33000000 by omega)
      rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at v
      have v : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^124 := by exact_mod_cast v
      rw [size]
      calc _ ≤ (2:ℝ)^124/2^149 := by gcongr
        _ = _ := by norm_num
    split
    · have := exp_tiny b
      norm_num at this
      exact nearest_half (by norm_num; linarith [this.1]) (by norm_num; linarith [this.2])
    · rename_i n
      have p := exp_tiny (X := -real x) (by rwa [abs_neg])
      have u : exp (-real x) ≤ 1 := exp_le_one_iff.mpr (by linarith [not_lt.mp n])
      norm_num at p
      exact nearest_half (by norm_num; linarith) (by norm_num; linarith [p.1])
  have sgn : (real x < 0 ↔ 2^31 ≤ x.toNat) := by
    have a := (val_code x).1
    have b := value_le.mpr (show 0x33000000 ≤ x.toNat % 2^31 by omega)
    rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at b
    have P : (0:ℝ) < 2^149 := by positivity
    constructor
    · intro n
      have n : (val x : ℝ) < 0 := by
        unfold real at n
        by_contra m
        exact absurd (div_nonneg (not_lt.mp m) P.le) (not_le.mpr n)
      have n : val x < 0 := by exact_mod_cast n
      by_contra m
      have := (val_code x).2.1 (by omega)
      omega
    · intro n
      have c := (val_code x).2.2 (by omega)
      have c : val x < 0 := by omega
      unfold real
      exact div_neg_of_neg_of_pos (by exact_mod_cast c) P
  have magn : (mag x).toNat = x.toNat % 2^31 := mag_toNat x
  -- The argument of the core.
  obtain ⟨t, ht⟩ : ∃ t : W, t = fneg (mag x) := ⟨_, rfl⟩
  have tn : t.toNat = 2^31 + x.toNat % 2^31 := by
    rw [ht]
    change ((mag x) ^^^ 0x80000000#32).toNat = _
    rw [BitVec.toNat_xor, show (0x80000000#32 : W).toNat = 2^31 by rfl,
      xor_top (by omega), magn]
  have tf : finite t := by unfold finite; rw [F_sign, F_inf]; omega
  have rt : real t = -|real x| := by
    have a := (val_code t).2.2 (by omega)
    have c := (val_code t).1
    rw [show t.toNat % 2^31 = x.toNat % 2^31 by omega, ← (val_code x).1] at c
    have c : val t = -((val x).natAbs : ℤ) := by omega
    unfold real
    rw [c, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
    push_cast; ring
  by_cases neg : 2^31 ≤ x.toNat
  · have n := sgn.mpr neg
    rw [ite_eq_left n]
    rw [abs_of_neg n, _root_.neg_neg] at rt
    by_cases far : 0x42d40000 ≤ x.toNat % 2^31
    · rw [AsIf.Laplace.eq_small neg far f]
      apply nearest_zero
      have b := above far
      rw [show value F.n 0x42d40000 = 106*2^149 by decide +kernel, abs_of_neg n] at b
      have b : (106:ℝ) ≤ -real x := le_trans (le_of_eq (by norm_num)) b
      have l := ln2_bounds
      have e : exp (real x) ≤ 1/2^149 := by
        calc exp (real x) ≤ exp (-(log 2*(149:ℕ))) := exp_le_exp.mpr (by push_cast; linarith [l.2])
          _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
      calc exp (real x)/2 ≤ 1/2^149/2 := by gcongr
        _ = _ := by norm_num
    · rcases AsIf.Laplace.eq_next (x := x) (by omega) f (by omega) (by omega) with ⟨l, hl, e, y⟩ | ⟨soft, y⟩
      · rw [y]
        have r := List.all_eq_true.mp AsIf.Laplace.rows_ok l hl
        unfold AsIf.Laplace.rowOk at r
        rw [← e, AsIf.Laplace.neg_eq, decide_eq_true neg, cond_t] at r
        obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp r
        have sh := shaped_real a
        rw [← ht, rt] at sh
        rw [← mix_low]
        refine Expm1.nearest_of_between (by norm_num) sh ?_ b
        have v := (value_range (t := x) (a := 0) (b := 0x42d40000) (by omega) (by omega)).2
        rw [show value F.n 0x42d40000 = 106*2^149 by decide +kernel] at v
        rw [size, ← (val_code x).1, div_le_iff₀ (by positivity)]
        exact_mod_cast (by omega : (val x).natAbs ≤ 128*2^149)
      · rw [y]
        unfold AsIf.Laplace.next
        rw [AsIf.Laplace.neg_eq, decide_eq_true neg, cond_t, ← ht, ← rt]
        have e : t = x := by rw [ht]; exact mirror_word neg
        exact low_correct tf (by omega) (by omega) (by omega) (by rw [e]; exact soft)
  · have n : ¬ real x < 0 := fun h => neg (sgn.mp h)
    rw [ite_eq_right n]
    rw [abs_of_nonneg (not_lt.mp n)] at rt
    by_cases far : 0x41a00000 ≤ x.toNat % 2^31
    · rw [AsIf.Laplace.eq_large (by omega) (by omega) (by omega)]
      have b := above far
      rw [show value F.n 0x41a00000 = 20*2^149 by decide +kernel, abs_of_nonneg (not_lt.mp n)] at b
      have b : (20:ℝ) ≤ real x := le_trans (le_of_eq (by norm_num)) b
      have l := ln2_bounds
      have e : exp (-real x) ≤ 1/2^28 := by
        calc exp (-real x) ≤ exp (-(log 2*(28:ℕ))) := exp_le_exp.mpr (by push_cast; linarith [l.2])
          _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
      have p := exp_pos (-real x)
      norm_num at e
      exact nearest_one (by norm_num; linarith) (by norm_num; linarith)
    · rcases AsIf.Laplace.eq_next (x := x) (by omega) f (by omega) (by omega) with ⟨l, hl, e, y⟩ | ⟨soft, y⟩
      · rw [y]
        have r := List.all_eq_true.mp AsIf.Laplace.rows_ok l hl
        unfold AsIf.Laplace.rowOk at r
        rw [← e, AsIf.Laplace.neg_eq, decide_eq_false neg, cond_f] at r
        obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp r
        have sh := shaped_real a
        rw [← ht, rt] at sh
        have goal : 1 - exp (-real x)/2 = Expm1.mixAt AsIf.Laplace.highMix (-real x)/((2:ℕ):ℝ) := by
          rw [mix_high]; push_cast; ring
        rw [goal]
        refine Expm1.nearest_of_between (by norm_num) sh ?_ b
        have v := (value_range (t := x) (a := 0) (b := 0x41a00000) (by omega) (by omega)).2
        rw [show value F.n 0x41a00000 = 20*2^149 by decide +kernel] at v
        rw [abs_neg, size, ← (val_code x).1, div_le_iff₀ (by positivity)]
        exact_mod_cast (by omega : (val x).natAbs ≤ 128*2^149)
      · rw [y]
        unfold AsIf.Laplace.next
        rw [AsIf.Laplace.neg_eq, decide_eq_false neg, cond_f, ← ht, ← rt]
        refine high_correct tf (by omega) (by omega) (by omega) fun m => ?_
        obtain ⟨w, hw, e⟩ := List.mem_map.mp m
        have : w = mag x := by rw [← AsIf.Laplace.neg_neg w, e, ht, AsIf.Laplace.neg_neg]
        have : w = x := by rw [this]; exact BitVec.eq_of_toNat_eq (by omega)
        exact soft (this ▸ hw)

/-- **The other inputs.** The limits at the infinities are 1 and 0, and a NaN gives the default NaN. -/
theorem laplace_cdff_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_laplace_cdff_cr x = if x.toNat = 0x7f800000 then 0x3f800000#32 else
      if x.toNat = 0xff800000 then 0#32 else 0x7fc00000#32 := by
  have lt := x.isLt
  by_cases e : x.toNat % 2^31 = 0x7f800000
  · rw [AsIf.Laplace.eq_infinity e, AsIf.Laplace.neg_eq]
    rcases Nat.lt_or_ge x.toNat (2^31) with s | s
    · rw [ite_eq_left (by omega), decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_true s]; rfl
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), AsIf.Laplace.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal
