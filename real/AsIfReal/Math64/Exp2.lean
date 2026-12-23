import AsIfReal.Math64.Convert
import AsIfReal.Math64.ExpStep
import AsIf.Math64.Source.Exp2

/-!
**`as_if_exp2_cr` rounds `2^x` correctly for every binary64 `x`**: `exp2_correct` for the finite
ones and `exp2_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Exp2
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open ExpCore (near_trans add_near size_near size_add size_mul mul_op add_op fma_op range const)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- `x = n/128 + r` without an error. -/
theorem reduce {x : W64} (fx : finite x) (h : |real64 x| ≤ 1075) :
    let k := drint (dmul x 0x4060000000000000#64)
    let r := dsub x (dmul k 0x3f80000000000000#64)
    ∃ n : ℤ, (d2i32 k).toInt = n ∧ |n| ≤ 140000 ∧ finite r ∧ real64 r = real64 x - n/128 ∧
      |real64 r| ≤ 1/2^8 := by
  intro k r
  have c1 : real64 0x4060000000000000#64 = 2^(7:ℤ) := by
    have := (real64_power (w := 0x4060000000000000#64) (b := 1030) (by decide) (by norm_num)
      (by norm_num)).2
    rw [this]; norm_num
  have c2 : real64 0x3f80000000000000#64 = 2^(-7:ℤ) := by
    have := (real64_power (w := 0x3f80000000000000#64) (b := 1016) (by decide) (by norm_num)
      (by norm_num)).2
    rw [this]; norm_num
  have big {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1023 :=
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h' := abs_le.mp h
  obtain ⟨fp, hp⟩ := dmul_pow fx (b := 0x4060000000000000#64) (by unfold finite; decide) c1
    (big (by rw [abs_le]; constructor <;> norm_num <;> linarith)) (.inr (by norm_num))
  obtain ⟨n, fk, hk, near, -⟩ := drint_spec fp
  rw [hp] at near
  have near := abs_le.mp near
  norm_num at near
  have n1 : |(n:ℝ)| ≤ 137601 := by rw [abs_le]; constructor <;> linarith
  have n2 : |n| ≤ 137601 := by
    rw [← Int.cast_abs] at n1; exact_mod_cast n1
  have n3 := abs_le.mp n2
  -- The multiple of 1/128 is a word.
  obtain ⟨fm, hm⟩ := (dmul_rounded fk (b := 0x3f80000000000000#64)
    (by unfold finite; decide)).exact_of (m := n) (e := -7) (by rw [hk, c2]) (by omega)
    (by norm_num) (big (by
      rw [hk, c2, abs_mul, abs_of_pos (show (0:ℝ) < 2^(-7:ℤ) by positivity)]
      calc |(n:ℝ)| * 2^(-7:ℤ) ≤ 137601 * 2^(-7:ℤ) := by gcongr
        _ ≤ _ := by norm_num))
  rw [hk, c2, show (n:ℝ) * 2^(-7:ℤ) = n/128 by norm_num; ring] at hm
  have near' : |real64 x - (n:ℝ)/128| ≤ 1/2^8 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  obtain ⟨fr, hr⟩ := ExpStep.difference fx fm (B := n*2^54) (by rw [hm]; push_cast; ring) (by
    by_cases z : n = 0
    · right; rw [hm, z]; simp
    · left
      have : (1:ℝ) ≤ |(n:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs z
      have a := abs_sub_abs_le_abs_sub ((n:ℝ)/128) (real64 x)
      rw [abs_sub_comm ((n:ℝ)/128), abs_div, abs_of_pos (show (0:ℝ) < 128 by norm_num)] at a
      norm_num at near' ⊢
      linarith) (by rw [hm]; exact near')
  rw [hm] at hr
  exact ⟨n, d2i32_int hk (by omega) (by omega), by omega, fr, hr, by rw [hr]; exact near'⟩

/-- `r * log 2` in two words. -/
theorem scale {r : W64} (fr : finite r) (h : |real64 r| ≤ 1/2^8) :
    let rh := dmul r 0x3fe62e42fefa39ef#64
    let rl := dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh)) (dmul r 0x3c7abc9e3b39803f#64)
    finite rh ∧ finite rl ∧ |real64 rh| ≤ 0.00271 ∧ |real64 rl| ≤ 1/2^61 ∧
      |real64 rh + real64 rl - real64 r * log 2| ≤ 1/2^78 := by
  intro rh rl
  have fH : finite 0x3fe62e42fefa39ef#64 := by unfold finite; decide
  have fL : finite 0x3c7abc9e3b39803f#64 := by unfold finite; decide
  have cH : real64 0x3fe62e42fefa39ef#64 = 0x162e42fefa39ef/2^53 := by
    rw [const (m := 0x162e42fefa39ef) (k := 1021) (n := 53) (by decide +kernel) (by norm_num)]
    norm_num
  have cL : real64 0x3c7abc9e3b39803f#64 = 0x1abc9e3b39803f/2^108 := by
    rw [const (m := 0x1abc9e3b39803f) (k := 966) (n := 108) (by decide +kernel) (by norm_num)]
    norm_num
  have sum : |real64 0x3fe62e42fefa39ef#64 + real64 0x3c7abc9e3b39803f#64 - log 2| ≤ 1/2^105 := by
    have := ExpTable.ln2_near
    rw [abs_sub_comm] at this
    have c : |real64 0x3fe62e42fefa39ef#64 + real64 0x3c7abc9e3b39803f#64 -
        (ExpTable.ln2:ℝ)/2^120| ≤ 1/2^106 := by
      rw [cH, cL]; unfold ExpTable.ln2; norm_num [abs_le]
    exact (near_trans c this).trans (by norm_num)
  have mH : |real64 0x3fe62e42fefa39ef#64| ≤ 0.6932 := by rw [cH]; norm_num [abs_le]
  have mL : |real64 0x3c7abc9e3b39803f#64| ≤ 2.4/10^17 := by rw [cL]; norm_num [abs_le]
  have erh : rh = dmul r 0x3fe62e42fefa39ef#64 := rfl
  have erl : rl = dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh))
    (dmul r 0x3c7abc9e3b39803f#64) := rfl
  clear_value rl rh
  clear cH cL
  generalize 0x3fe62e42fefa39ef#64 = H at *
  generalize 0x3c7abc9e3b39803f#64 = L at *
  obtain ⟨f1, e1⟩ := mul_op fr fH (size_mul h mH) (by norm_num)
  rw [← erh] at f1 e1
  have e1 := e1.trans (c := 3.007/10^19) (by norm_num)
  have fn := finite_dneg.mpr f1
  have e2' : |real64 r * real64 H + real64 (dneg rh)| ≤ 3.007/10^19 := by
    rw [real64_dneg, ← sub_eq_add_neg, abs_sub_comm]; exact e1
  obtain ⟨f2, e2⟩ := fma_op fr fH fn e2' (by norm_num)
  obtain ⟨f3, e3⟩ := mul_op fr fL (size_mul h mL) (by norm_num)
  have a := add_near e2 e3
  have m := size_near a (size_add e2' (size_mul h mL))
  obtain ⟨f4, e4⟩ := add_op f2 f3 m (by norm_num)
  rw [← erl] at f4 e4
  have b := near_trans e4 a
  refine ⟨f1, f4, (size_near e1 (size_mul h mH)).trans (by norm_num),
    (size_near b (size_add e2' (size_mul h mL))).trans (by norm_num), ?_⟩
  have s := size_mul h sum
  rw [real64_dneg] at b
  rw [show real64 rl - (real64 r * real64 H + -real64 rh + real64 r * real64 L) =
    real64 rh + real64 rl - real64 r * (real64 H + real64 L) by ring] at b
  rw [mul_sub] at s
  exact (near_trans b s).trans (by norm_num)

/-- `2^x` is not a midpoint for `x > -1075`. -/
theorem ne_cut {x : W64} (fx : finite x) (lo : -1075 < real64 x) (hi : real64 x < 1024) (j : ℕ) :
    (2:ℝ)^(real64 x) ≠ cut .binary64 j := by
  obtain ⟨m, e, hx, -, -, -, -⟩ := mantissa fx
  by_cases i : ∃ z : ℤ, real64 x = z
  · obtain ⟨z, hz⟩ := i
    rw [hz] at lo hi ⊢
    rw [rpow_intCast]
    have lo : -1075 < z := by exact_mod_cast lo
    have hi : z < 1024 := by exact_mod_cast hi
    exact ExpStep.pow_ne_cut (by omega) (by omega) j
  · obtain ⟨c, hc⟩ := ExpStep.cut_dyadic j
    rw [hc, hx]
    exact two_rpow_ne_dyadic _ _ fun z hz => i ⟨z, by rw [hx, hz]⟩

theorem power_two (x : W64) :
    PowerRound.power x 0x200000000000000#64 1#32 = (2:ℝ)^(real64 x) := by
  have n : (0x200000000000000#64 : W64) ≠ 0#64 := by decide
  rw [PowerRound.power, lnBase, ite_eq_right n, scaled_two, rpow_def_of_pos (by norm_num), mul_comm]

private theorem c1024 : real64 0x4090000000000000#64 = 1024 := by
  rw [const (m := 1024) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]; norm_num

/-- The largest argument below 1024. -/
theorem below {x : W64} (hi : real64 x < 1024) : real64 x ≤ 1024 - 1/2^43 := by
  have := (ExpStep.border (x := x) (c := 0x408fffffffffffff#64) (d := 0x4090000000000000#64)
    (by decide) (by decide)).1 (by rw [c1024]; exact hi)
  rw [const (c := 0x408fffffffffffff#64) (m := 0x1fffffffffffff) (k := 1031) (n := 43)
    (by decide +kernel) (by norm_num)] at this
  norm_num at this ⊢
  exact this

/-- The path without an early result. -/
theorem main {x : W64} (fx : finite x) (lo : -1075 < real64 x) (hi : real64 x < 1024) :
    ∃ n y, Nearest64 ((2:ℝ)^(real64 x)) y ∧ ∀ fuel ≥ n,
      (let k : W64 := drint (dmul x 0x4060000000000000#64)
       let n : W := d2i32 k
       let r : W64 := dsub x (dmul k 0x3f80000000000000#64)
       let rh : W64 := dmul r 0x3fe62e42fefa39ef#64
       let rl : W64 := dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh)) (dmul r 0x3c7abc9e3b39803f#64)
       let p : Sdd := asif_m64_exp_core rh rl (n &&& 127#32)
       asif_m64_power_round fuel p (n.sshiftRight 7) x 0x200000000000000#64 1#32) = some y := by
  extract_lets k w r rh rl p
  obtain ⟨n, hw, n1, fr, hr, r1⟩ := reduce fx (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨g1, g2, h1, h2, h3⟩ := scale fr r1
  obtain ⟨j1, j2, j3⟩ := ExpStep.split_word hw
  have n1 := abs_le.mp n1
  have c : PowerRound.Close p (w.sshiftRight 7) (PowerRound.power x 0x200000000000000#64 1#32) := by
    refine ExpStep.close g1 g2 h1 h2 j3 h3 ?_
    rw [power_two, j2, ← rpow_intCast, ← rpow_sub (by norm_num), mul_comm (real64 _) (log 2),
      ← rpow_def_of_pos (by norm_num), ← rpow_add (by norm_num), hr]
    congr 1
    have a : (((w &&& 127#32).toNat : ℤ) : ℝ) = ((n % 128 : ℤ) : ℝ) := by rw [j1]
    have b : (n:ℝ) = 128 * ((n/128 : ℤ) : ℝ) + ((n%128 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 128).symm
    rw [Int.cast_natCast] at a
    rw [a, b]
    ring
  have top : (2:ℝ)^(real64 x) ≤ 2^1024 * (1 - 1/2^50) := by
    have x1 := below hi
    have l2 := ExpTable.ln2_bounds.1
    have := ExpStep.exp_below (s := log 2 * real64 x) (t := log 2 * 1024) (by
      have := mul_le_mul_of_nonneg_left x1 (show 0 ≤ log 2 by norm_num at l2; linarith)
      norm_num at this l2 ⊢
      linarith)
    rw [rpow_def_of_pos (by norm_num)]
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← rpow_def_of_pos (by norm_num)]
    norm_cast
  have two := power_two x
  obtain ⟨N, y, hy, all⟩ := PowerRound.round_spec c (by rw [j2]; omega) (by rw [j2]; omega)
    (by rw [two]; exact top) (by rw [abs_lt]; constructor <;> norm_num <;> linarith)
    (.inr mantissa_one) (fun j => by rw [two]; exact ne_cut fx lo hi j)
  rw [two] at hy
  exact ⟨N, y, hy, all⟩

private theorem c1075 : real64 (dneg 0x4090cc0000000000#64) = -1075 := by
  rw [real64_dneg, const (m := 1075) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

/-- **`as_if_exp2_cr` returns the rounding of `2^x`** for every finite `x`, for every large enough
number of steps. Overflow gives infinity. -/
theorem _root_.AsIfReal.Math64.exp2_correct {x : W64} (fx : finite x) :
    ∃ n y, Nearest64 ((2:ℝ)^(real64 x)) y ∧ ∀ fuel ≥ n, as_if_exp2_cr fuel x = some y := by
  have f1 : finite (dneg 0x4090cc0000000000#64) := by unfold finite; decide
  have f2 : finite 0x4090000000000000#64 := by unfold finite; decide
  have lo := dlt_iff f1 fx
  have hi := dlt_iff fx f2
  rw [c1075] at lo
  rw [c1024] at hi
  have p := dlt_iff finite_zero fx
  have m := dlt_iff fx finite_zero
  rw [real64_zero] at p m
  unfold as_if_exp2_cr
  by_cases h1 : -1075 < real64 x
  · by_cases h2 : real64 x < 1024
    · rw [lo.mpr h1, hi.mpr h2]
      exact main fx h1 h2
    · have h2 := not_lt.mp h2
      rw [lo.mpr h1, Bool.eq_false_iff.mpr (mt hi.mp (not_lt.mpr h2)), p.mpr (by linarith)]
      refine ⟨0, _, ExpStep.nearest_inf ?_, fun _ _ => rfl⟩
      calc (2:ℝ)^1024 = (2:ℝ)^(1024:ℝ) := by norm_cast
        _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) h2
  · have h1 := not_lt.mp h1
    rw [Bool.eq_false_iff.mpr (mt lo.mp (not_lt.mpr h1)), m.mpr (by linarith),
      Bool.eq_false_iff.mpr (mt p.mp (not_lt.mpr (by linarith)))]
    refine ⟨0, _, ExpStep.nearest_zero ?_, fun _ _ => rfl⟩
    calc (2:ℝ)^(real64 x) ≤ (2:ℝ)^((-1075:ℤ):ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h1)
      _ = _ := rpow_intCast _ _

/-- `2^∞ = ∞`, `2^(-∞) = 0`, and a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.exp2_special (fuel : ℕ) :
    as_if_exp2_cr fuel 0x7ff0000000000000#64 = some 0x7ff0000000000000#64 ∧
    as_if_exp2_cr fuel 0xfff0000000000000#64 = some 0x0000000000000000#64 ∧
    ∀ x, isNaN x → as_if_exp2_cr fuel x = some 0x7ff8000000000000#64 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · unfold as_if_exp2_cr
    rw [show dlt 0x7ff0000000000000#64 0x4090000000000000#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0x7ff0000000000000#64 = true by decide +kernel, Bool.and_false]
    rfl
  · unfold as_if_exp2_cr
    rw [show dlt (dneg 0x4090cc0000000000#64) 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0xfff0000000000000#64 0x0000000000000000#64 = true by decide +kernel, Bool.false_and]
    rfl
  · unfold as_if_exp2_cr
    have l (b : W64) : dlt b x = false ∧ dlt x b = false :=
      ⟨(compare_nan (.inr h)).1, (compare_nan (.inl h)).1⟩
    rw [(l _).1, (l 0x0000000000000000#64).1, (l 0x0000000000000000#64).2, Bool.false_and,
      show dadd x x = _ from (nan_result (.inl h) 0#64).1]
    rfl

end AsIfReal.Math64.Exp2
