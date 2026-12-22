import AsIfReal.Nearest
import AsIf.MathCore.Exp2Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
**The C function `as_if_exp2f_cr` rounds `2^x` correctly for every binary32 input.**

The kernel sweeps in `AsIf.MathCore.Exp2Cells` and `AsIf.MathCore.Exp2Binades*` compare the
result with a rational polynomial. This module bounds the distance between that polynomial and
the real function.
-/

namespace AsIfReal
open AsIf AsIf.Exp2 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-! The table of `2^(j/64)`. -/

theorem entry_roots : ((List.range 64).all fun j =>
    decide ((entry j - 1)^64 ≤ 2^(j+6400)) && decide (2^(j+6400) ≤ (entry j + 1)^64) &&
      decide (0 < entry j)) = true := by decide +kernel

theorem entry_near {j : ℕ} (h : j < 64) :
    |(2:ℝ)^((j:ℝ)/64) - (entry j : ℝ)/2^100| ≤ 1/2^100 := by
  have := List.all_eq_true.mp entry_roots j (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨lo, hi⟩, pos⟩ := this
  have root : ((2:ℝ)^((j:ℝ)/64))^64 = 2^j := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have a0 : (0:ℝ) ≤ 2^((j:ℝ)/64) := by positivity
  have lo : (((entry j - 1 : ℕ) : ℝ)/2^100)^64 ≤ ((2:ℝ)^((j:ℝ)/64))^64 := by
    rw [root, div_pow, div_le_iff₀ (by positivity), ← pow_mul, ← pow_add]
    exact_mod_cast lo
  have hi : ((2:ℝ)^((j:ℝ)/64))^64 ≤ (((entry j + 1 : ℕ) : ℝ)/2^100)^64 := by
    rw [root, div_pow, le_div_iff₀ (by positivity), ← pow_mul, ← pow_add]
    exact_mod_cast hi
  have lo := le_of_pow_le_pow_left₀ (by norm_num) a0 lo
  have hi := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hi
  rw [Nat.cast_sub pos] at lo
  push_cast at lo hi
  rw [sub_div] at lo
  rw [add_div] at hi
  rw [abs_le]
  constructor <;> linarith

/-! The series of `2^r`. -/

/-- `ln 2` to 100 bits. -/
noncomputable def ln2 : ℝ := 878668439483319573618263538048/2^100

theorem ln2_near : |log 2 - ln2| ≤ 1/2^99 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 104
  have half : log (1 - 1/2) = -log 2 := by
    rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv]
  have sum : |(∑ i ∈ Finset.range 104, (1/2:ℚ)^(i+1)/(i+1)) -
      878668439483319573618263538048/2^100| ≤ 1/2^100 := by decide +kernel
  have sum : |(∑ i ∈ Finset.range 104, (1/2:ℝ)^(i+1)/(i+1)) - ln2| ≤ 1/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
    exact this
  rw [half, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h
  have e : ((1:ℝ)/2)^(104+1)/(1-1/2) ≤ 1/2^100 := by norm_num
  generalize ∑ i ∈ Finset.range 104, (1/2:ℝ)^(i+1)/(i+1) = s at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2]

/-- The polynomial over the real numbers. -/
noncomputable def poly : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => (c:ℝ)/2^100 + x*poly l x

theorem poly_cast (l : List ℕ) (x : ℚ) : ((series l x : ℚ) : ℝ) = poly l x := by
  induction l with
  | nil => simp [series, poly]
  | cons c l ih => simp only [series, poly]; push_cast; rw [ih]

theorem poly_near {r : ℝ} (h : |r| ≤ 1/2^7) : |(2:ℝ)^r - poly coeffs r| ≤ 1/2^84 := by
  have l0 : 0 < ln2 := by unfold ln2; norm_num
  have l1 : ln2 ≤ 7/10 := by unfold ln2; norm_num
  have size : |ln2*r| ≤ 7/1280 := by
    rw [abs_mul, abs_of_pos l0]
    calc ln2*|r| ≤ 7/10*(1/2^7) := by gcongr
      _ ≤ _ := by norm_num
  -- Replace `log 2` by its approximation.
  have first : |(2:ℝ)^r - exp (ln2*r)| ≤ 1/2^90 := by
    have e : (2:ℝ)^r = exp (ln2*r)*exp ((log 2 - ln2)*r) := by
      rw [rpow_def_of_pos (by norm_num), ← exp_add]; congr 1; ring
    have small : |(log 2 - ln2)*r| ≤ 1/2^99 := by
      rw [abs_mul]
      calc |log 2 - ln2| * |r| ≤ 1/2^99*1 := by
            gcongr
            · exact ln2_near
            · exact h.trans (by norm_num)
        _ = _ := by ring
    have d := abs_exp_sub_one_le (small.trans (by norm_num))
    have top : exp (ln2*r) ≤ 3 := by
      have a := add_one_le_exp (-(ln2*r))
      have b : exp (ln2*r)*exp (-(ln2*r)) = 1 := by rw [← exp_add]; simp
      have u := (le_abs_self _).trans size
      nlinarith [exp_pos (ln2*r)]
    rw [e, show exp (ln2*r)*exp ((log 2 - ln2)*r) - exp (ln2*r) =
      exp (ln2*r)*(exp ((log 2 - ln2)*r) - 1) by ring, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (ln2*r)*|exp ((log 2 - ln2)*r) - 1| ≤ 3*(2*(1/2^99)) := by
          gcongr
          exact d.trans (by linarith)
      _ ≤ _ := by norm_num
  -- The Taylor series.
  have second := exp_bound (size.trans (by norm_num)) (show 0 < 9 by norm_num)
  have tail : |ln2*r|^9*((Nat.succ 9 : ℕ)/((Nat.factorial 9 : ℕ)*(9:ℕ)) : ℝ) ≤ 1/2^85 := by
    calc _ ≤ (7/1280:ℝ)^9*((Nat.succ 9 : ℕ)/((Nat.factorial 9 : ℕ)*(9:ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  -- The coefficients.
  have pow (i : ℕ) : |r^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^98) : |c*r^i - d*r^i| ≤ 1/2^98 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |r^i| ≤ 1/2^98*1 := by gcongr; exact pow i
      _ = 1/2^98 := by ring
  have t2 := term 2 (c := ln2^2/2) (d := 304523275737434945356972821977/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t3 := term 3 (c := ln2^3/6) (d := 70359816664093944221728970202/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t4 := term 4 (c := ln2^4/24) (d := 12192427136357843501221134698/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t5 := term 5 (c := ln2^5/120) (d := 1690229298749801415833541225/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t6 := term 6 (c := ln2^6/720) (d := 195262945488039724103259212/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t7 := term 7 (c := ln2^7/5040) (d := 19335137161837861274167526/2^100)
    (by unfold ln2; norm_num [abs_le])
  have t8 := term 8 (c := ln2^8/40320) (d := 1675261976183467065016294/2^100)
    (by unfold ln2; norm_num [abs_le])
  have expand : poly coeffs r = 1 + ln2*r + 304523275737434945356972821977/2^100*r^2 +
      70359816664093944221728970202/2^100*r^3 + 12192427136357843501221134698/2^100*r^4 +
      1690229298749801415833541225/2^100*r^5 + 195262945488039724103259212/2^100*r^6 +
      19335137161837861274167526/2^100*r^7 + 1675261976183467065016294/2^100*r^8 := by
    simp only [coeffs, poly, ln2]; push_cast; ring
  have taylor : ∑ m ∈ Finset.range 9, (ln2*r)^m/(m.factorial : ℝ) = 1 + ln2*r + ln2^2/2*r^2 +
      ln2^3/6*r^3 + ln2^4/24*r^4 + ln2^5/120*r^5 + ln2^6/720*r^6 + ln2^7/5040*r^7 +
      ln2^8/40320*r^8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [taylor] at second
  have second := second.trans tail
  rw [expand]
  have small : (1:ℝ)/2^90 + 1/2^85 + 7*(1/2^98) ≤ 1/2^84 := by norm_num
  rw [abs_le] at *
  constructor <;> linarith [first.1, first.2, second.1, second.2, t2.1, t2.2, t3.1, t3.2, t4.1,
    t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2]

/-! The main branch. -/

theorem nearest_of_selected {x y : BitVec 32} (h : Selected x y) : Nearest ((2:ℝ)^(real x)) y := by
  obtain ⟨n, neg, g, m, hg, hm, ex, right⟩ := h
  have j64 : (n%64).toNat < 64 := by omega
  have nj : n = 64*(n/64) + ((n%64).toNat : ℤ) := by omega
  have pq : ((n/64).toNat : ℤ) - (-(n/64)).toNat = n/64 := by omega
  generalize (n%64).toNat = j at *
  generalize (n/64).toNat = p at *
  generalize (-(n/64)).toNat = q at *
  generalize n/64 = K at *
  set r : ℚ := (signed neg m : ℚ)/2^g with hr
  have line := eval_line j neg g m (x := r) (by rw [hr]; field_simp)
  -- The size of the reduced argument.
  have small : |(r:ℝ)| ≤ 1/2^7 := by
    have s : |((signed neg m : ℤ) : ℝ)| = m := by
      unfold signed; cases neg <;> simp
    have : (128:ℝ)*m ≤ 2^g := by exact_mod_cast hm
    rw [hr]; push_cast
    rw [abs_div, s, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have split : real x = K + (j:ℝ)/64 + r := by
    have two : (2:ℝ)^149 = 2^(149-g)*2^g := by rw [← pow_add, Nat.sub_add_cancel hg]
    have s : ((signed neg (m*2^(149-g)) : ℤ) : ℝ) = (signed neg m : ℤ)*2^(149-g) := by
      unfold signed; cases neg <;> simp
    have whole : ((64*K+j : ℤ) : ℝ)*2^143/2^149 = K + (j:ℝ)/64 := by
      push_cast
      rw [show (2:ℝ)^149 = 64*2^143 by norm_num]
      field_simp
    have part : ((signed neg m : ℤ) : ℝ)*2^(149-g)/2^149 = (r:ℝ) := by
      rw [two, hr]
      push_cast
      field_simp
    unfold real
    rw [ex, nj, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, s, add_div, whole, part]
  refine nearest_of_right right ?_
  have near : |(2:ℝ)^((j:ℝ)/64)*2^(r:ℝ) - (entry j : ℝ)/2^100*poly coeffs r| ≤ 1/2^80 := by
    have a := entry_near j64
    have b := poly_near small
    have e : (entry j : ℝ)/2^100 ≤ 2 := by
      have := (entry_size j64).2.2
      have : (129:ℝ)*entry j ≤ 256*2^100 := by exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]; linarith
    have e0 : (0:ℝ) ≤ (entry j : ℝ)/2^100 := by positivity
    have f : (2:ℝ)^(r:ℝ) ≤ 2 := by
      calc (2:ℝ)^(r:ℝ) ≤ 2^(1:ℝ) := by
            apply rpow_le_rpow_of_exponent_le (by norm_num)
            exact (le_abs_self _).trans (small.trans (by norm_num))
        _ = 2 := by norm_num
    have f0 : (0:ℝ) < 2^(r:ℝ) := by positivity
    generalize (2:ℝ)^((j:ℝ)/64) = A at *
    generalize (2:ℝ)^(r:ℝ) = B at *
    generalize (entry j : ℝ)/2^100 = E at *
    generalize poly coeffs r = S at *
    calc |A*B - E*S| = |(A-E)*B + E*(B-S)| := by congr 1; ring
      _ ≤ |A-E| * B + E * |B-S| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos f0, abs_of_nonneg e0]
      _ ≤ 1/2^100*2 + 2*(1/2^84) := by gcongr
      _ ≤ 1/2^80 := by norm_num
  have value : (2:ℝ)^(real x)*2^q = 2^((j:ℝ)/64)*2^(r:ℝ)*2^p := by
    have k : (K:ℝ) = p - q := by exact_mod_cast pq.symm
    rw [split, k, rpow_add (by norm_num), rpow_add (by norm_num), rpow_sub (by norm_num),
      rpow_natCast, rpow_natCast]
    field_simp
  have P : ((Poly.eval (AsIf.Exp2.line j neg g) m : ℤ) : ℝ) =
      2^(200+8*g)*((entry j : ℝ)/2^100*poly coeffs r) := by
    rw [← poly_cast]
    have := congrArg (Rat.cast (K := ℝ)) line
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat] at this
    exact this
  rw [value, P]
  generalize (2:ℝ)^((j:ℝ)/64)*2^(r:ℝ) = V at *
  generalize (entry j : ℝ)/2^100*poly coeffs r = S at *
  rw [show V*2^p*2^(200+8*g) - 2^(200+8*g)*S*2^p = (V-S)*(2^(200+8*g)*2^p) by ring, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^(200+8*g)*2^p by positivity)]
  calc |V-S| * (2^(200+8*g)*2^p) ≤ 1/2^80*(2^(200+8*g)*2^p) := by gcongr
    _ = 2^(120+8*g)*2^p := by
      rw [show 200+8*g = 80+(120+8*g) by omega, pow_add 2 80]; field_simp

/-! The other branches. -/

theorem nearest_integer {x : BitVec 32} (fx : finite x) {K : ℤ} (e : val x = K*2^149)
    (lo : -150 < K) (hi : K < 128) (ne : K ≠ 0) :
    Nearest ((2:ℝ)^(real x)) (as_if_exp2f_cr x) := by
  obtain ⟨c, hc, hy, vc⟩ := integer fx e lo hi ne
  refine nearest_exact (by omega) ?_
  have k : real x = ((149+K).toNat : ℝ) - (149:ℕ) := by
    have : ((149+K).toNat : ℤ) = 149+K := by omega
    have : ((149+K).toNat : ℝ) = 149+K := by exact_mod_cast this
    unfold real
    rw [e, this]; push_cast; field_simp; ring
  rw [hy, vc, k, rpow_sub (by norm_num), rpow_natCast, rpow_natCast]
  push_cast; rfl

theorem nearest_tiny {x : BitVec 32} (h : (val x).natAbs < 2^124) :
    Nearest ((2:ℝ)^(real x)) 0x3f800000#32 := by
  have size : |real x| < 1/2^25 := by
    have : |(val x : ℝ)| < 2^124 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_lt_div_iff₀ (by positivity)
      (by positivity)]
    calc |(val x : ℝ)| * 2^25 < 2^124*2^25 := by gcongr
      _ = _ := by norm_num
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have l1 : log 2 < 1 := by
    have := (abs_le.mp ln2_near).2
    have : ln2 + 1/2^99 < 1 := by unfold ln2; norm_num
    linarith
  have t : |log 2*real x| < 1/2^25 := by
    rw [abs_mul, abs_of_pos l0]
    calc log 2*|real x| ≤ 1*|real x| := by gcongr
      _ < _ := by rwa [one_mul]
  rw [abs_lt] at t
  have lo : 1 - 1/2^25 < (2:ℝ)^(real x) := by
    rw [rpow_def_of_pos (by norm_num)]
    linarith [add_one_le_exp (log 2*real x)]
  have hi : (2:ℝ)^(real x) < 1 + 1/2^24 := by
    rw [rpow_def_of_pos (by norm_num)]
    have a := add_one_le_exp (-(log 2*real x))
    have b : exp (log 2*real x)*exp (-(log 2*real x)) = 1 := by rw [← exp_add]; simp
    have p := exp_pos (log 2*real x)
    have : exp (log 2*real x)*(1-1/2^25) < 1 := by
      rw [← b]; gcongr; linarith
    have q : (1:ℝ) < (1+1/2^24)*(1-1/2^25) := by norm_num
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ 1-1/2^25 by norm_num)
    linarith
  have c1 : cut 0x3f7fffff = 1 - 1/2^25 := by
    unfold cut
    rw [show mid 0x3f7fffff = 2^150-2^125 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have c2 : cut 0x3f800000 = 1 + 1/2^24 := by
    unfold cut
    rw [show mid 0x3f800000 = 2^150+2^126 by decide +kernel]
    norm_num
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  refine ⟨by decide, fun i _ => ?_⟩
  rw [show (0x3f800000#32 : BitVec 32).toNat = 0x3f800000 from rfl]
  constructor
  · intro lt
    have := mono (show i ≤ 0x3f7fffff by omega)
    left; linarith
  · intro n
    by_contra ge
    have := mono (show 0x3f800000 ≤ i by omega)
    rcases n with n | n
    · linarith
    · linarith [n.1]

theorem nearest_large {x : BitVec 32} (h : 128*2^149 ≤ val x) :
    Nearest ((2:ℝ)^(real x)) 0x7f800000#32 := by
  have r : 128 ≤ real x := by
    have : (128:ℝ)*2^149 ≤ val x := by exact_mod_cast h
    unfold real
    rwa [le_div_iff₀ (by positivity)]
  have v : (2:ℝ)^128 ≤ 2^(real x) := by
    calc (2:ℝ)^128 = 2^((128:ℕ):ℝ) := (rpow_natCast _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast r)
  refine ⟨by decide, fun i hi => ⟨fun _ => .inl (lt_of_lt_of_le ?_ v), fun _ => hi⟩⟩
  have : mid i ≤ 2^278 - 1 := (mid_mono (show i ≤ 0x7f7fffff by omega)).trans (by decide +kernel)
  have : (mid i : ℝ) < 2^278 := by exact_mod_cast (by omega : mid i < 2^278)
  unfold cut
  rw [div_lt_iff₀ (by positivity)]
  rwa [← pow_add]

theorem nearest_small {x : BitVec 32} (h : val x ≤ -150*2^149) :
    Nearest ((2:ℝ)^(real x)) 0#32 := by
  have r : real x ≤ -150 := by
    have : (val x : ℝ) ≤ -150*2^149 := by exact_mod_cast h
    unfold real
    rwa [div_le_iff₀ (by positivity)]
  have v : (2:ℝ)^(real x) ≤ 1/2^150 := by
    calc (2:ℝ)^(real x) ≤ 2^(-(150:ℕ):ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact r)
      _ = _ := by rw [rpow_neg (by norm_num), rpow_natCast, one_div]
  have low : cut 0 = 1/2^150 := by
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  have step {i : ℕ} (h : 1 ≤ i) : cut 0 < cut i := by
    have : 2 ≤ mid i := (show 2 ≤ mid 1 by decide +kernel).trans (mid_mono h)
    have : (2:ℝ) ≤ mid i := by exact_mod_cast this
    rw [low]; unfold cut
    gcongr
    linarith
  refine ⟨by decide, fun i _ => ⟨fun n => by simp at n, ?_⟩⟩
  rintro (n | ⟨n, odd⟩)
  · rcases Nat.eq_zero_or_pos i with z | z
    · subst z; linarith
    · linarith [step z]
  · linarith [step (show 1 ≤ i by omega)]

/-- **`as_if_exp2f_cr` is correctly rounded.** For every finite input, normal or subnormal, the
result is the binary32 number nearest to the real number `2^x`, ties to even, with gradual
underflow and with overflow to infinity. -/
theorem exp2f_correct {x : BitVec 32} (fx : finite x) :
    Nearest ((2:ℝ)^(real x)) (as_if_exp2f_cr x) := by
  by_cases tiny : (val x).natAbs < 2^124
  · rw [of_tiny fx tiny]; exact nearest_tiny tiny
  by_cases large : 128*2^149 ≤ val x
  · rw [of_large fx large]; exact nearest_large large
  by_cases small : val x ≤ -150*2^149
  · rw [of_small fx small]; exact nearest_small small
  by_cases frac : val x % 2^149 = 0
  · exact nearest_integer fx (K := val x / 2^149) (by omega) (by omega) (by omega) (by omega)
  · exact nearest_of_selected (selected fx (by omega) (by omega) (by omega) frac)

/-- The remaining inputs: `exp2f(+inf) = +inf`, `exp2f(-inf) = +0`, and a NaN gives a NaN. -/
theorem exp2f_special : as_if_exp2f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_exp2f_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_exp2f_cr x).toNat % 2^31 := by
  refine ⟨of_infinity.1, of_infinity.2, fun x h => ?_⟩
  rw [of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
