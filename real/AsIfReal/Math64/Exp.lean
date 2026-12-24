import AsIfReal.Math64.Convert
import AsIfReal.Math64.ExpStep
import AsIf.Math64.Source.Exp

/-!
**`as_if_exp_cr` rounds `e^x` correctly for every binary64 `x`**: `exp_correct` for the finite ones
and `exp_special` for the infinities and NaNs.
-/

namespace AsIfReal.Math64.Exp
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open ExpCore (near_trans size_near size_add size_mul mul_op const)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem big {v : ℝ} (h : |v| ≤ 2^20) : |v| ≤ 2^1020 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem up : (2:ℝ)^1020 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- `log 2 / 128` as a number of 36 bits and a word. -/
theorem parts : real64 0x3f762e42fefa0000#64 = 47632711549/2^43 ∧
    real64 (dneg 0x3d0cf79abc9e3b3a#64) = -(0x1cf79abc9e3b3a/2^99) ∧
    |47632711549/2^43 + 0x1cf79abc9e3b3a/2^99 - log 2/128| ≤ 1/2^99 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [const (m := 0x162e42fefa0000) (k := 1014) (n := 60) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [real64_dneg, const (m := 0x1cf79abc9e3b3a) (k := 975) (n := 99) (by decide +kernel)
      (by norm_num)]
    norm_num
  · have h := abs_le.mp ExpTable.ln2_near
    unfold ExpTable.ln2 at h
    norm_num at h
    rw [abs_le]
    constructor <;> norm_num <;> linarith [h.1, h.2]

/-- The integer next to `x * 128 / log 2`, and what it leaves of `x`. -/
theorem index {x : W64} (fx : finite x) (h : |real64 x| ≤ 746) :
    let k := drint (dmul x 0x40671547652b82fe#64)
    ∃ n : ℤ, finite k ∧ real64 k = n ∧ |n| ≤ 137800 ∧ |real64 x - n*(log 2/128)| ≤ 0.0027079 ∧
      (n ≠ 0 → 1/2^9 ≤ |real64 x|) := by
  intro k
  have cc : real64 0x40671547652b82fe#64 = 0x171547652b82fe/2^45 := by
    rw [const (m := 0x171547652b82fe) (k := 1029) (n := 45) (by decide +kernel) (by norm_num)]
    norm_num
  have mc : |real64 0x40671547652b82fe#64| ≤ 184.67 := by rw [cc]; norm_num [abs_le]
  have size := size_mul h mc
  obtain ⟨fp, hp⟩ := dmul_spec fx (b := 0x40671547652b82fe#64) (by unfold finite; decide)
    ((big (size.trans (by norm_num))).trans up)
  have hp := hp.trans (add_le_add (div_le_div_of_nonneg_right size (by positivity)) ExpCore.small)
  obtain ⟨n, fk, hk, near, -⟩ := drint_spec fp
  rw [abs_sub_comm] at near
  have near := near_trans near hp
  rw [cc] at near
  have h' := abs_le.mp h
  have near := abs_le.mp near
  norm_num at near
  have n1 : |(n:ℝ)| ≤ 137800 := by rw [abs_le]; constructor <;> linarith
  refine ⟨n, fk, hk, by rw [← Int.cast_abs] at n1; exact_mod_cast n1, ?_, fun nz => ?_⟩
  · -- `x - n*l = (x*c - n)*l + x*(1 - c*l)`
    have l := ExpTable.ln2_near
    have c : |(0x171547652b82fe/2^45 : ℝ)*(log 2/128) - 1| ≤ 1/2^53 := by
      have l := abs_le.mp l
      unfold ExpTable.ln2 at l
      norm_num at l
      rw [abs_le]
      constructor <;> norm_num <;> linarith [l.1, l.2]
    have b := ExpTable.ln2_bounds
    have l0 : |log 2/128| ≤ 0.005415625 := by
      rw [abs_of_nonneg (by norm_num at b; linarith [b.1])]; norm_num at b ⊢; linarith [b.2]
    have q : |real64 x*(0x171547652b82fe/2^45) - n| ≤ 0.5000001 := by
      rw [abs_le]; constructor <;> norm_num <;> linarith
    have e := (abs_sub _ _).trans (add_le_add (size_mul q l0) (size_mul h c))
    rw [show (real64 x*(0x171547652b82fe/2^45) - n)*(log 2/128) -
      real64 x*((0x171547652b82fe/2^45 : ℝ)*(log 2/128) - 1) = real64 x - n*(log 2/128) by
        ring] at e
    exact e.trans (by norm_num)
  · by_contra s
    have s := abs_lt.mp (not_le.mp s)
    have o : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs nz
    norm_num at s
    have : |(n:ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith

/-- The sum of both parts. The second one is small, but the first one may be smaller. -/
theorem pair {a t : W64} {T : ℝ} (fa : finite a) (ft : finite t) (ha : |real64 a| ≤ 0.00270791)
    (ht : |real64 t - T| ≤ 2/10^25) (hT : |T| ≤ 1.78/10^9) :
    let r := asif_m64_fast_two_sum a t
    finite r.hi ∧ finite r.lo ∧ |real64 r.hi| ≤ 0.00271 ∧ |real64 r.lo| ≤ 1/2^61 ∧
      |real64 r.hi + real64 r.lo - (real64 a + T)| ≤ 1/2^79 := by
  intro r
  have st : |real64 t| ≤ 1.79/10^9 := (size_near ht hT).trans (by norm_num)
  obtain ⟨⟨f1, f2⟩, h1, h2⟩ := fast_two_sum_any fa ft (big (ha.trans (by norm_num)))
    (big (st.trans (by norm_num)))
  obtain ⟨-, d1⟩ := ExpCore.add_op fa ft (size_add ha st) (by norm_num)
  change finite r.hi at f1
  change finite r.lo at f2
  change r.hi = _ at h1
  change |real64 r.hi + real64 r.lo - (real64 a + real64 t)| ≤ _ at h2
  rw [← h1] at d1
  clear_value r
  have h2 : |real64 r.hi + real64 r.lo - (real64 a + real64 t)| ≤ 4/10^25 := by
    refine h2.trans ?_
    norm_num at st ⊢
    linarith
  have e : |(real64 a + real64 t) - (real64 a + T)| ≤ 2/10^25 := by
    rw [add_sub_add_left_eq_sub]; exact ht
  have l := (abs_sub _ _).trans (add_le_add h2 d1)
  rw [show real64 r.hi + real64 r.lo - (real64 a + real64 t) -
    (real64 r.hi - (real64 a + real64 t)) = real64 r.lo by ring] at l
  exact ⟨f1, f2, (size_near d1 (size_add ha st)).trans (by norm_num), l.trans (by norm_num),
    (near_trans h2 e).trans (by norm_num)⟩

/-- `x - n*47632711549/2^43` without an error. -/
theorem head {x : W64} (fx : finite x) (h : |real64 x| ≤ 746) :
    let k := drint (dmul x 0x40671547652b82fe#64)
    let a := dsub x (dmul k 0x3f762e42fefa0000#64)
    ∃ n : ℤ, finite k ∧ real64 k = n ∧ |n| ≤ 137800 ∧ finite a ∧
      real64 a = real64 x - n*(47632711549/2^43) ∧ |real64 a| ≤ 0.00270791 ∧
      |n * -(0x1cf79abc9e3b3a/2^99 : ℝ)| ≤ 1.7731/10^9 ∧
      |real64 x - n*(47632711549/2^43) + n * -(0x1cf79abc9e3b3a/2^99) -
        (real64 x - n*(log 2/128))| ≤ 137800 * (1/2^99) := by
  intro k a
  obtain ⟨n, fk, hk, n1, near, far⟩ := index fx h
  obtain ⟨p1, p2, p3⟩ := parts
  have n2 := abs_le.mp n1
  have n3 : |(n:ℝ)| ≤ 137800 := by rw [← Int.cast_abs]; exact_mod_cast n1
  -- The first product is exact.
  have m1 : |(n:ℝ)*(47632711549/2^43)| ≤ 137800*0.0054153 :=
    size_mul n3 (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨fm, hm⟩ := (dmul_rounded fk (b := 0x3f762e42fefa0000#64)
    (by unfold finite; decide)).exact_of (m := n*47632711549) (e := -43)
    (by rw [hk, p1]; push_cast; norm_num; ring)
    (by rw [abs_mul]; norm_num; omega) (by norm_num)
    (by rw [hk, p1]; exact (big (m1.trans (by norm_num))).trans up)
  rw [hk, p1] at hm
  have m2 := size_mul n3 p3
  have m3 : |(n:ℝ) * -(0x1cf79abc9e3b3a/2^99)| ≤ 1.7731/10^9 :=
    (size_mul n3 (N := 1.2867/10^14) (by rw [abs_neg, abs_of_pos] <;> norm_num)).trans (by norm_num)
  have near' : |real64 x - n*(47632711549/2^43)| ≤ 0.00270791 := by
    have a := abs_le.mp near
    have b := abs_le.mp m2
    have c := abs_le.mp m3
    norm_num at a b c
    rw [abs_le]
    constructor <;> norm_num <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨fa, ha⟩ := ExpStep.difference fx fm (B := n*47632711549*2^18)
    (by rw [hm]; push_cast; norm_num; ring) (by
      by_cases z : n = 0
      · right; rw [hm, z]; simp
      · exact .inl (far z)) (by rw [hm]; exact near'.trans (by norm_num))
  have ha := ha.trans (by rw [hm])
  refine ⟨n, fk, hk, n1, fa, ha, by rwa [ha], m3, ?_⟩
  rw [abs_sub_comm, show real64 x - n*(log 2/128) - (real64 x - n*(47632711549/2^43) +
    n * -(0x1cf79abc9e3b3a/2^99)) =
    n*(47632711549/2^43 + 0x1cf79abc9e3b3a/2^99 - log 2/128) by ring]
  exact m2

/-- `x = n*log 2/128 + r` with `r` in two words. -/
theorem reduce {x : W64} (fx : finite x) (h : |real64 x| ≤ 746) :
    let k := drint (dmul x 0x40671547652b82fe#64)
    let r := asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64))
      (dmul k (dneg 0x3d0cf79abc9e3b3a#64))
    ∃ n : ℤ, (d2i32 k).toInt = n ∧ |n| ≤ 137800 ∧ finite r.hi ∧ finite r.lo ∧
      |real64 r.hi| ≤ 0.00271 ∧ |real64 r.lo| ≤ 1/2^61 ∧
      |real64 r.hi + real64 r.lo - (real64 x - n*(log 2/128))| ≤ 1/2^78 := by
  intro k r
  obtain ⟨n, fk, hk, n1, fa, ha, near', m3, m2⟩ := head fx h
  have p2 := parts.2.1
  have n2 := abs_le.mp n1
  obtain ⟨ft, ht⟩ := mul_op fk (b := dneg 0x3d0cf79abc9e3b3a#64) (M := 1.7731/10^9)
    (by unfold finite; decide) (by rw [hk, p2]; exact m3) (by norm_num)
  rw [hk, p2] at ht
  obtain ⟨f1, f2, h1, h2, h3⟩ := pair fa ft near' (ht.trans (by norm_num)) (m3.trans (by norm_num))
  refine ⟨n, d2i32_int hk (by omega) (by omega), n1, f1, f2, h1, h2, ?_⟩
  rw [ha] at h3
  exact (near_trans h3 m2).trans (by norm_num)

private theorem top_words : real64 0x40862e42fefa39ef#64 = 0x162e42fefa39ef/2^43 ∧
    real64 0x40862e42fefa39f0#64 = 0x162e42fefa39f0/2^43 := by
  constructor
  · rw [const (m := 0x162e42fefa39ef) (k := 1031) (n := 43) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x162e42fefa39f0) (k := 1031) (n := 43) (by decide +kernel) (by norm_num)]
    norm_num

/-- `1024*log 2` is between two words that follow each other. -/
theorem top_bounds : (0x162e42fefa39ef/2^43 : ℝ) ≤ 1024 * log 2 - 1/2^46 ∧
    1024 * log 2 ≤ (0x162e42fefa39f0/2^43 : ℝ) := by
  have h := abs_le.mp ExpTable.ln2_near
  unfold ExpTable.ln2 at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem exp_top : exp (1024 * log 2) = 2^1024 := by
  rw [mul_comm, ← rpow_def_of_pos (by norm_num)]; norm_cast

theorem power_exp (x : W64) : PowerRound.power x 0#64 0#32 = exp (real64 x) := by
  rw [PowerRound.power, lnBase, ite_eq_left rfl, mul_one]

/-- `e^x` is not a midpoint. -/
theorem ne_cut {x : W64} (fx : finite x) (j : ℕ) : exp (real64 x) ≠ cut .binary64 j := by
  obtain ⟨m, e, hx, -, -, -, -⟩ := mantissa fx
  by_cases z : m = 0
  · have := ExpStep.pow_ne_cut (e := 0) (by norm_num) (by norm_num) j
    rw [hx, z, Int.cast_zero, zero_mul, exp_zero]
    exact this
  · obtain ⟨c, hc⟩ := ExpStep.cut_dyadic j
    rw [hc, hx]
    exact exp_ne_dyadic _ _ z

/-- The path without an early result. -/
theorem main {x : W64} (fx : finite x) (lo : -746 < real64 x)
    (hi : real64 x ≤ 0x162e42fefa39ef/2^43) :
    ∃ n y, Nearest64 (exp (real64 x)) y ∧ ∀ fuel ≥ n,
      (let k : W64 := drint (dmul x 0x40671547652b82fe#64)
       let n : W := d2i32 k
       let r : Sdd := asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64))
         (dmul k (dneg 0x3d0cf79abc9e3b3a#64))
       let p : Sdd := asif_m64_exp_core r.hi r.lo (n &&& 127#32)
       asif_m64_power_round fuel p (n.sshiftRight 7) x 0#64 0#32) = some y := by
  extract_lets k w r p
  have size : |real64 x| ≤ 746 := by
    norm_num at hi; rw [abs_le]; constructor <;> linarith
  obtain ⟨n, hw, n1, g1, g2, h1, h2, h3⟩ := reduce fx size
  obtain ⟨j1, j2, j3⟩ := ExpStep.split_word hw
  have n1 := abs_le.mp n1
  have c : PowerRound.Close p (w.sshiftRight 7) (PowerRound.power x 0#64 0#32) := by
    refine ExpStep.close g1 g2 h1 h2 j3 h3 ?_
    have two (t : ℝ) : (2:ℝ)^t = exp (log 2 * t) := rpow_def_of_pos (by norm_num) t
    rw [power_exp, j2, ← rpow_intCast, two, two, ← exp_sub, ← exp_add]
    congr 1
    have a : (((w &&& 127#32).toNat : ℤ) : ℝ) = ((n % 128 : ℤ) : ℝ) := by rw [j1]
    have b : (n:ℝ) = 128 * ((n/128 : ℤ) : ℝ) + ((n%128 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 128).symm
    rw [Int.cast_natCast] at a
    rw [a, b]
    ring
  have top : exp (real64 x) ≤ 2^1024 * (1 - 1/2^50) := by
    rw [← exp_top]
    exact ExpStep.exp_below (hi.trans top_bounds.1)
  have e := power_exp x
  obtain ⟨N, y, hy, all⟩ := PowerRound.round_spec c (by rw [j2]; omega) (by rw [j2]; omega)
    (by rw [e]; exact top) (size.trans_lt (by norm_num)) (.inl rfl)
    (fun j => by rw [e]; exact ne_cut fx j)
  rw [e] at hy
  exact ⟨N, y, hy, all⟩

private theorem c746 : real64 (dneg 0x4087500000000000#64) = -746 := by
  rw [real64_dneg, const (m := 746) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

/-- **`as_if_exp_cr` returns the rounding of `e^x`** for every finite `x`, for every large enough
number of steps. Overflow gives infinity. -/
theorem _root_.AsIfReal.Math64.exp_correct {x : W64} (fx : finite x) :
    ∃ n y, Nearest64 (exp (real64 x)) y ∧ ∀ fuel ≥ n, as_if_exp_cr fuel x = some y := by
  have f1 : finite (dneg 0x4087500000000000#64) := by unfold finite; decide
  have f2 : finite 0x40862e42fefa39ef#64 := by unfold finite; decide
  have lo := dlt_iff f1 fx
  have hi := dle_iff fx f2
  rw [c746] at lo
  have p := dlt_iff finite_zero fx
  have m := dlt_iff fx finite_zero
  rw [real64_zero] at p m
  obtain ⟨t1, t2⟩ := top_words
  unfold as_if_exp_cr
  by_cases h1 : -746 < real64 x
  · by_cases h2 : real64 x ≤ real64 0x40862e42fefa39ef#64
    · rw [lo.mpr h1, hi.mpr h2]
      exact main fx h1 (by rw [← t1]; exact h2)
    · have h3 := (ExpStep.border (x := x) (c := 0x40862e42fefa39ef#64)
        (d := 0x40862e42fefa39f0#64) (by decide) (by decide)).2 (not_le.mp h2)
      rw [t2] at h3
      rw [lo.mpr h1, Bool.eq_false_iff.mpr (mt hi.mp h2), p.mpr (by norm_num at h3; linarith)]
      refine ⟨0, _, ExpStep.nearest_inf ?_, fun _ _ => rfl⟩
      rw [← exp_top]
      exact exp_le_exp.mpr (top_bounds.2.trans h3)
  · have h1 := not_lt.mp h1
    rw [Bool.eq_false_iff.mpr (mt lo.mp (not_lt.mpr h1)), m.mpr (by linarith),
      Bool.eq_false_iff.mpr (mt p.mp (not_lt.mpr (by linarith)))]
    refine ⟨0, _, ExpStep.nearest_zero ?_, fun _ _ => rfl⟩
    rw [← rpow_intCast, rpow_def_of_pos (by norm_num)]
    refine exp_le_exp.mpr ?_
    have := ExpTable.ln2_bounds.2
    push_cast
    norm_num at this
    linarith

/-- `e^∞ = ∞`, `e^(-∞) = 0`, and a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.exp_special (fuel : ℕ) :
    as_if_exp_cr fuel 0x7ff0000000000000#64 = some 0x7ff0000000000000#64 ∧
    as_if_exp_cr fuel 0xfff0000000000000#64 = some 0x0000000000000000#64 ∧
    ∀ x, isNaN x → as_if_exp_cr fuel x = some 0x7ff8000000000000#64 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · unfold as_if_exp_cr
    rw [show dle 0x7ff0000000000000#64 0x40862e42fefa39ef#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0x7ff0000000000000#64 = true by decide +kernel, Bool.and_false]
    rfl
  · unfold as_if_exp_cr
    rw [show dlt (dneg 0x4087500000000000#64) 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0x0000000000000000#64 0xfff0000000000000#64 = false by decide +kernel,
      show dlt 0xfff0000000000000#64 0x0000000000000000#64 = true by decide +kernel, Bool.false_and]
    rfl
  · unfold as_if_exp_cr
    have l (b : W64) : dlt b x = false ∧ dlt x b = false :=
      ⟨(compare_nan (.inr h)).1, (compare_nan (.inl h)).1⟩
    rw [(l _).1, (l 0x0000000000000000#64).1, (l 0x0000000000000000#64).2, Bool.false_and,
      show dadd x x = _ from (nan_result (.inl h) 0#64).1]
    rfl

end AsIfReal.Math64.Exp
