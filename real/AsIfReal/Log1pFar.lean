import AsIfReal.Log1pWalk
import AsIfReal.Sigmoid1

/-! The error of `log1pf` beyond 1/8: the pair `1 + x` is exact, and its logarithm is close. -/

namespace AsIfReal.Log1p
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Log AsIfReal.Softsign
open AsIf.Log2p1 (inMain huge pairOf pair_facts one_word huge_iff)
open AsIf.Asinh (lowOf exponent mantissa cellIndex log_parts fields)
open AsIfReal.Asinh (log_real split_code high_real)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem one_real : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := by
  refine ⟨one_word.1, ?_⟩
  unfold real; rw [one_word.2]; norm_num

/-! ### The low word 1 of `1 + x` for large `x` -/

/-- The low word of a pair, divided by the power of two of the high word. -/
def lowAt (e l : W) : W :=
  cond (BitVec.slt 100#32 e) (fmul (fmul l ((127#32 - 100#32) <<< 23)) ((127#32 - (e - 100#32)) <<< 23))
    (cond (BitVec.slt e (-100#32)) (fmul (fmul l ((127#32 + 100#32) <<< 23)) ((127#32 - (e + 100#32)) <<< 23))
      (fmul l ((127#32 - e) <<< 23)))

theorem lows : ∀ i < 28, lowAt (BitVec.ofNat 32 (i+99)) 0x3f800000#32 = lowAt (BitVec.ofNat 32 (i+39)) 0x21800000#32 := by decide +kernel

/-- `asif_log_df` works on the fields: `(h, 1)` is `(h*2^-60, 2^-60)` with 60 more in the exponent. -/
theorem shift_log {h h' : W} {e m : ℕ} (code : h.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : 99 ≤ e) (e2 : e ≤ 126)
    (code' : h'.toNat = (e-60+127)*2^23 + m) :
    asif_log_df ⟨h, 0x3f800000#32⟩ 0#32 = asif_log_df ⟨h', 0x21800000#32⟩ (BitVec.ofNat 32 60) := by
  obtain ⟨a1, a2, a3⟩ := fields code m23
  obtain ⟨b1, b2, b3⟩ := fields code' m23
  have l (y : DF) : lowOf y = lowAt (exponent y.hi) y.lo := rfl
  have s : BitVec.ofNat 32 e + 0#32 = BitVec.ofNat 32 (e-60) + BitVec.ofNat 32 60 := by
    rw [BitVec.add_zero, ← BitVec.ofNat_add]; congr 1; omega
  have t := lows (e-99) (by omega)
  rw [show e-99+99 = e by omega, show e-99+39 = e-60 by omega] at t
  rw [log_parts, log_parts, l, l]
  dsimp only
  rw [a1, a2, a3, b1, b2, b3, s, t]

/-! ### The pair -/

theorem high_part {y : DF} (o : Ok y) (d : 0 < dv y) : (1 - 1/2^23)*dv y ≤ real y.hi ∧ real y.hi ≤ (1 + 1/2^23)*dv y := by
  have p := (Rsqrt1p.ok_parts o).2.2
  rw [abs_of_pos d] at p
  have p := abs_le.mp p
  have e : dv y = real y.hi + real y.lo := rfl
  constructor <;> linarith [p.1, p.2]

theorem pow_gap {a b : ℤ} (h : (2:ℝ)^a < 2*2^b) : a ≤ b := by
  rw [← zpow_one_add₀ (by norm_num)] at h
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h
  omega

/-- What the proof uses of the logarithm `r` of `Y`: the error in units of `2^-49` depends on the binade of `Y`. -/
def Close (r : DF) (Y : ℝ) : Prop := Ok r ∧ ∃ ε : ℝ, |dv r - log Y| ≤ ε ∧ ε ≤ 1996/2^49 ∧
  ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → ε ≤ (15*e.natAbs + 76)/2^49

theorem close_of {r : DF} {Y b : ℝ} (o : Ok r) (near : |dv r - log Y| ≤ b/2^49) (b1 : b ≤ 1996)
    (h : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → b ≤ 15*e.natAbs + 76) : Close r Y :=
  ⟨o, _, near, by gcongr, fun e lo hi => by have := h e lo hi; gcongr⟩

/-- The logarithm of a pair from 1 on. -/
theorem close_high {y : DF} (o : Ok y) (d : 9/8 ≤ dv y) (top : dv y ≤ 2^100) : Close (asif_log_df y 0#32) (dv y) := by
  obtain ⟨p1, p2⟩ := high_part o (by linarith)
  obtain ⟨e, m, code, m23, e127, e0, v⟩ := split_code o.hi (by norm_num at *; linarith)
  have e100 : e ≤ 100 := by
    have : (2:ℝ)^(e:ℤ) < 2*2^(100:ℤ) := by rw [zpow_natCast]; norm_num at *; linarith
    have := pow_gap this
    omega
  have L : 1/2^8 ≤ log (dv y) := by
    have a := one_sub_inv_le_log_of_pos (show 0 < dv y by linarith)
    have : (dv y)⁻¹ ≤ 8/9 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    norm_num at *; linarith
  have r := log_real (k := 0) o code m23 (.inl e100) (by omega) (fun z => by
    have z : e = 0 := by omega
    subst z
    by_contra c
    have c : (m:ℝ) ≤ 2^16 := by exact_mod_cast (not_le.mp c).le
    rw [v, pow_zero, mul_one] at p1
    have : (m:ℝ)/2^23 ≤ 2^16/2^23 := by gcongr
    norm_num at *; linarith) (by rw [Nat.cast_zero, zero_mul, add_zero]; exact L)
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, Nat.cast_zero, zero_mul, add_zero, add_zero] at r
  refine close_of r.1 r.2 ?_ fun z lo hi => ?_
  · have : (e:ℝ) ≤ 100 := by exact_mod_cast e100
    linarith
  · have a : (2:ℝ)^(e:ℤ) < 2*2^(z+2) := by rw [zpow_natCast]; norm_num at *; linarith
    have := pow_gap a
    have : (e:ℝ) ≤ z.natAbs + 2 := by exact_mod_cast (show e ≤ z.natAbs + 2 by omega)
    linarith

/-- The logarithm of a pair below 1. -/
theorem close_low {y : DF} (o : Ok y) (d : 1/2^24 ≤ dv y) (top : dv y ≤ 7/8) : Close (asif_log_df y 0#32) (dv y) := by
  have d0 : 0 < dv y := lt_of_lt_of_le (by positivity) d
  obtain ⟨p1, p2⟩ := high_part o d0
  obtain ⟨n, m, n1, n26, m23, code⟩ := low_code (h := y.hi) (N := 26) le_rfl (by norm_num at *; linarith) (by norm_num at *; linarith)
  have v := high_low n26 code m23
  have m0 : (0:ℝ) ≤ m/2^23 := by positivity
  have L : 1/2^7 ≤ |log (dv y)| := by
    have a := log_le_sub_one_of_pos d0
    rw [abs_of_neg (by linarith)]
    norm_num at *; linarith
  obtain ⟨near, ok⟩ := log_low_real o n1 n26 code m23 (fun z => by
    subst z
    by_contra c
    have c : (8192000:ℝ) ≤ m := by exact_mod_cast not_lt.mp c
    have : (8192000:ℝ)/2^23 ≤ m/2^23 := by gcongr
    norm_num at *; linarith)
  refine close_of (ok L) near ?_ fun z lo hi => ?_
  · have : (n:ℝ) ≤ 26 := by exact_mod_cast n26
    linarith
  · have m1 : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast m23
    have P : (0:ℝ) < 2^(-(n:ℤ)) := by positivity
    have v' : real y.hi = (1 + (m:ℝ)/2^23)*2^(-(n:ℤ)) := by rw [v, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have a : (2:ℝ)^z < 2*2^(1-(n:ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]
      have h2 : real y.hi ≤ 2*2^(-(n:ℤ)) := by rw [v']; gcongr; linarith
      have p3 : dv y ≤ 1.001*real y.hi := by norm_num at p1 ⊢; linarith
      linarith [lo, p3, h2, P]
    have := pow_gap a
    have : (n:ℝ) ≤ z.natAbs + 1 := by exact_mod_cast (show n ≤ z.natAbs + 1 by omega)
    linarith

/-! ### The branch beyond 1/8 -/

theorem main_sign {x : W} (hx : inMain x) : (1/8 < real x ∧ x.toNat < 2^31) ∨ (real x < -(1/8) ∧ -1 + 1/2^24 ≤ real x ∧ 2^31 ≤ x.toNat) := by
  obtain ⟨r1, r2, -⟩ := main_range hx
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨-, c2, c3⟩ := val_code x
  unfold real
  rcases lt_or_ge x.toNat (2^31) with h | h
  · left
    refine ⟨?_, h⟩
    have a : ((2^146 : ℤ) : ℝ) < (val x : ℝ) := Int.cast_lt.mpr (by have := c2 h; omega)
    rw [lt_div_iff₀ T]; push_cast at a; norm_num at *; linarith
  · right
    have a : (val x : ℝ) < ((-2^146 : ℤ) : ℝ) := Int.cast_lt.mpr (by have := c3 h; omega)
    have b : ((-2^149 + 2^125 : ℤ) : ℝ) ≤ (val x : ℝ) := Int.cast_le.mpr r2
    push_cast at a b
    refine ⟨?_, ?_, h⟩
    · rw [div_lt_iff₀ T]; norm_num at *; linarith
    · rw [le_div_iff₀ T]; norm_num at *; linarith

/-- For `2^99 ≤ x < 2^127` the pair `1 + x` is `(x, 1)`. -/
theorem pair_large {x : W} (fx : finite x) (lo : 2^99 ≤ real x) (hi : val x ≤ 2^276 - 2^252) :
    asif_df_2sum 0x3f800000#32 x = ⟨x, 0x3f800000#32⟩ := by
  obtain ⟨f1, v1⟩ := one_word
  have T : (0:ℝ) < 2^149 := by positivity
  have big : 2^248 ≤ val x := by
    have : ((2^248 : ℤ) : ℝ) ≤ (val x : ℝ) := by
      unfold real at lo
      rw [le_div_iff₀ T] at lo
      push_cast; norm_num at *; linarith
    exact Int.cast_le.mp this
  obtain ⟨p1, p2, p3, -⟩ := pair_facts fx (by omega) hi
  have h : (asif_df_2sum 0x3f800000#32 x).hi = x := by
    rw [p1, ← v1, Int.add_comm, ← Logf.sum_word fx f1 (by rw [v1]; omega)]
    exact Coshm1.absorb fx f1 (by rw [v1]; omega)
  have l : (asif_df_2sum 0x3f800000#32 x).lo = 0x3f800000#32 := by
    refine word_eq p2 f1 ?_ ?_ <;> rw [h] at p3 <;> omega
  calc asif_df_2sum 0x3f800000#32 x = ⟨(asif_df_2sum 0x3f800000#32 x).hi, (asif_df_2sum 0x3f800000#32 x).lo⟩ := rfl
    _ = _ := by rw [h, l]

theorem close_large {x : W} (fx : finite x) (lo : 2^99 ≤ real x) (hi : real x < 2^127) :
    Close (asif_log_df ⟨x, 0x3f800000#32⟩ 0#32) (1 + real x) := by
  obtain ⟨e, m, code, m23, e127, e0, v⟩ := split_code fx (by norm_num at *; linarith)
  have m0 : (0:ℝ) ≤ m/2^23 := by positivity
  have m1 : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast m23
  have E : (0:ℝ) < 2^e := by positivity
  have e1 : 99 ≤ e := by
    have a : (2:ℝ)^(99:ℤ) < 2*2^(e:ℤ) := by
      rw [zpow_natCast]
      have h2 : real x < 2*2^e := by rw [v]; gcongr; linarith
      refine lt_of_le_of_lt ?_ h2
      norm_num at lo ⊢; exact lo
    have := pow_gap a; omega
  have e2 : e ≤ 126 := by
    have a : (2:ℝ)^(e:ℤ) < 2*2^(126:ℤ) := by rw [zpow_natCast]; norm_num at *; linarith
    have := pow_gap a; omega
  obtain ⟨h', hh⟩ : ∃ h', h' = BitVec.ofNat 32 ((e-60+127)*2^23 + m) := ⟨_, rfl⟩
  have code' : h'.toNat = (e-60+127)*2^23 + m := by rw [hh]; exact toNat_small (by omega)
  rw [shift_log code m23 e1 e2 code']
  have fl : finite 0x21800000#32 := by unfold finite; decide
  have rl : real 0x21800000#32 = 1/2^60 := by rw [Sigmoid1.real_const (q := 1/2^60) (by decide +kernel)]; norm_num
  have rh : real h' = real x/2^60 := by
    rw [(high_real code' m23 (by omega)).2, v, mul_div_assoc]
    congr 1
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have fh : finite h' := by unfold finite; rw [F_sign, F_inf]; omega
  have D : dv (⟨h', 0x21800000#32⟩ : DF) = (1 + real x)/2^60 := by
    show real h' + real 0x21800000#32 = _
    rw [rh, rl]; ring
  have X0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have o : Ok (⟨h', 0x21800000#32⟩ : DF) := ⟨fh, fl, by
    show |real 0x21800000#32| ≤ 1/2^24*|real h'|
    rw [rh, rl, abs_of_pos (by positivity), abs_of_pos (by positivity)]; norm_num at *; linarith⟩
  have eq : log (dv (⟨h', 0x21800000#32⟩ : DF)) + ((60:ℕ):ℝ)*log 2 = log (1 + real x) := by
    rw [D, log_div (by positivity) (by positivity), log_pow]; ring
  have L : 1/2^8 ≤ log (1 + real x) := by
    have a := one_sub_inv_le_log_of_pos (show 0 < 1 + real x by linarith)
    have : (1 + real x)⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at *; linarith
    norm_num at *; linarith
  have r := log_real (k := 60) o code' m23 (.inl (by omega)) (by omega) (fun z => by omega) (by rw [eq]; exact L)
  rw [eq] at r
  have c : ((e-60 : ℕ) : ℝ) + ((60:ℕ):ℝ) = e := by rw [← Nat.cast_add]; congr 1; omega
  rw [c] at r
  refine close_of r.1 r.2 ?_ fun z lo hi => ?_
  · have : (e:ℝ) ≤ 126 := by exact_mod_cast e2
    linarith
  · have a : (2:ℝ)^(e:ℤ) < 2*2^(z+2) := by
      have : (0:ℝ) < 2^(z+2) := by positivity
      rw [zpow_natCast]; linarith
    have := pow_gap a
    have : (e:ℝ) ≤ z.natAbs + 2 := by exact_mod_cast (show e ≤ z.natAbs + 2 by omega)
    linarith

/-- From `2^127` on the pair is `(x, 0)`. -/
theorem close_huge {x : W} (fx : finite x) (lo : 2^127 ≤ real x) : Close (asif_log_df ⟨x, 0x00000000#32⟩ 0#32) (1 + real x) := by
  obtain ⟨e, m, code, m23, e127, e0, v⟩ := split_code fx (by norm_num at *; linarith)
  have X0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have fz : finite 0x00000000#32 := by unfold finite; decide
  have rz : real 0x00000000#32 = 0 := by rw [Sigmoid1.real_const (q := 0) (by decide +kernel)]; norm_num
  have D : dv (⟨x, 0x00000000#32⟩ : DF) = real x := by show real x + real 0x00000000#32 = _; rw [rz, add_zero]
  have o : Ok (⟨x, 0x00000000#32⟩ : DF) := ⟨fx, fz, by
    show |real 0x00000000#32| ≤ 1/2^24*|real x|
    rw [rz, abs_zero]; positivity⟩
  have inv : (real x)⁻¹ ≤ 1/2^64 := by rw [inv_le_comm₀ X0 (by positivity)]; norm_num at *; linarith
  have L : 1/2^8 ≤ log (real x) := by
    have a := one_sub_inv_le_log_of_pos X0
    norm_num at *; linarith
  have r := log_real (k := 0) o code m23 (.inr ⟨rfl, e127⟩) (by omega) (fun z => by
    exfalso
    have z : e = 0 := by omega
    subst z
    have m1 : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast m23
    norm_num at *; linarith) (by rw [Nat.cast_zero, zero_mul, add_zero, D]; exact L)
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, Nat.cast_zero, zero_mul, add_zero, add_zero, D] at r
  -- The missing 1.
  have a1 : log (real x) ≤ log (1 + real x) := log_le_log X0 (by linarith)
  have a2 : log (1 + real x) ≤ log (real x) + 1/2^64 := by
    have : 1 + real x = real x*(1 + (real x)⁻¹) := by field_simp; ring
    have p : 0 < 1 + (real x)⁻¹ := by positivity
    rw [this, log_mul X0.ne' p.ne']
    have := log_le_sub_one_of_pos p
    linarith
  have near : |dv (asif_log_df ⟨x, 0x00000000#32⟩ 0#32) - log (1 + real x)| ≤ (15*(e:ℝ) + 47)/2^49 := by
    have := abs_le.mp r.2
    rw [show (15*(e:ℝ) + 47)/2^49 = (15*((e:ℝ)+2) + 16)/2^49 + 1/2^49 by ring, abs_le]
    norm_num at *
    constructor <;> linarith [this.1, this.2]
  have e' : (e:ℝ) ≤ 127 := by exact_mod_cast e127
  refine close_of r.1 near (by linarith) fun z _ hi => ?_
  have a : (2:ℝ)^(126:ℤ) < 2*2^z := by
    rw [zpow_add₀ (by norm_num)] at hi
    norm_num at *; linarith
  have := pow_gap a
  have : (126:ℝ) ≤ z.natAbs := by exact_mod_cast (show 126 ≤ z.natAbs by omega)
  linarith

/-- **The logarithm of `1 + x`** beyond 1/8. -/
theorem far_real {x : W} (hx : inMain x) : Close (asif_log_df (pairOf x) 0#32) (1 + real x) := by
  have fx := main_finite hx
  have T : (0:ℝ) < 2^149 := by positivity
  rcases main_sign hx with ⟨lo, pos⟩ | ⟨hi, lo, neg⟩
  · by_cases c : 0x7f000000 ≤ x.toNat
    · have g : huge x = true := by rw [huge_iff, decide_eq_true_eq]; omega
      rw [show pairOf x = ⟨x, 0x00000000#32⟩ by unfold pairOf; rw [g]; rfl]
      refine close_huge fx ?_
      rw [Invsoftplus.real_value pos, le_div_iff₀ T]
      have := (Nat.cast_le (α := ℝ)).mpr (value_le.mpr c)
      rw [show value F.n 0x7f000000 = 2^276 by decide +kernel] at this
      push_cast at this; norm_num at *; linarith
    · have g : huge x = false := by rw [huge_iff, decide_eq_false_iff_not]; omega
      rw [show pairOf x = asif_df_2sum 0x3f800000#32 x by unfold pairOf; rw [g]; rfl]
      have v := value_le.mpr (show x.toNat ≤ 0x7effffff by omega)
      rw [show value F.n 0x7effffff = 2^276 - 2^252 by decide +kernel] at v
      have top : real x < 2^127 := by
        rw [Invsoftplus.real_value pos, div_lt_iff₀ T]
        have : ((value F.n x.toNat : ℕ) : ℝ) < ((2^276 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        push_cast at this; norm_num at *; linarith
      by_cases s : real x < 2^99
      · have p := two_real one_real.1 fx (by
          rw [one_real.2, abs_one, abs_of_pos (by linarith)]; norm_num at *; linarith)
        rw [one_real.2] at p
        rw [← p.2]
        exact close_high p.1 (by rw [p.2]; linarith) (by rw [p.2]; norm_num at *; linarith)
      · rw [pair_large fx (not_lt.mp s) (by
          have := val_code x
          rw [Nat.mod_eq_of_lt pos] at this
          have := this.2.1 pos
          omega)]
        exact close_large fx (not_lt.mp s) top
  · have g : huge x = false := by rw [huge_iff, decide_eq_false_iff_not]; unfold inMain at hx; omega
    rw [show pairOf x = asif_df_2sum 0x3f800000#32 x by unfold pairOf; rw [g]; rfl]
    have p := two_real one_real.1 fx (by
      rw [one_real.2, abs_one, abs_of_neg (by linarith)]; norm_num at *; linarith)
    rw [one_real.2] at p
    rw [← p.2]
    exact close_low p.1 (by rw [p.2]; linarith) (by rw [p.2]; linarith)

end AsIfReal.Log1p
