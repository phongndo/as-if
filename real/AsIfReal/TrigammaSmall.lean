import AsIfReal.TrigammaRight
import AsIfReal.Atanpi
import AsIf.MathCore.Scale
import AsIf.MathCore.TrigammaLowRight
import AsIf.MathCore.TrigammaLowLeft
import AsIf.MathCore.TrigammaSweep1
import AsIf.MathCore.TrigammaSweep2
import AsIf.MathCore.TrigammaHard

/-!
`trigammaf` below `2^-22` in magnitude: `1/s^2`, for the largest three exponents plus `ζ(2)*2^(2k)`, with one rounding
after the scaling.
-/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trigamma Real
open AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Rsqrt1p (ok_parts)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The scaling -/

/-- `Asin.df_add_real` for the normal form: the high word is the rounded sum. -/
theorem df_add_pair {r s : DF} {L : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (s1 : finite s.hi)
    (s2 : finite s.lo) (hl : |real r.lo| + |real s.lo| ≤ L)
    (small : L ≤ 1/2^12 * |real r.hi + real s.hi|) (big : |real r.hi| + |real s.hi| ≤ 2^90) :
    ∃ x, Alg.Pair x (asif_df_add r s) := by
  obtain ⟨H, hH⟩ : ∃ H, H = |real r.hi + real s.hi| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := hH ▸ abs_nonneg _
  have t1 := abs_add_le (real r.hi) (real s.hi)
  have t2 := abs_add_le (real r.lo) (real s.lo)
  have l0 := abs_nonneg (real r.lo)
  have l1 := abs_nonneg (real s.lo)
  obtain ⟨o1, e1⟩ := two_real r1 s1 (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real r2 s2 (by norm_num [-abs_nonneg] at *; linarith)
  unfold asif_df_add
  dsimp only
  have p1 := ok_parts o1
  have p2 := ok_parts o2
  have q1 := o1.small
  have q2 := o2.small
  rw [e1, ← hH] at p1
  rw [e2] at p2
  rw [← hH] at small t1
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  have Hb : H ≤ 2^90 := by linarith
  have Sl : |real S.lo| ≤ 1/2^24*(1+1/2^23)*H := by norm_num [-abs_nonneg] at *; linarith
  have Th : |real T.hi| ≤ (1+1/2^23)*L := by norm_num [-abs_nonneg] at *; linarith
  have Tl : |real T.lo| ≤ 1/2^23*L := by norm_num [-abs_nonneg] at *; linarith
  have L0 : 0 ≤ L := by linarith
  clear p2 q1 q2 t1 t2 l0 l1 big hl
  have t4 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Lb : |real U| ≤ (1+1/2^21)*(1/2^24*H + L) := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real U)
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith)
  have p3 := ok_parts o3
  rw [e3] at p3
  generalize asif_df_fast2sum S.hi U = V at *
  have Vh1 : (1-1/2^11)*H ≤ |real V.hi| := by
    have t6 := abs_add_le (real S.hi + real U) (-real U)
    rw [abs_neg, add_neg_cancel_right] at t6
    norm_num [-abs_nonneg] at *; linarith
  have Vh2 : |real V.hi| ≤ (1+1/2^11)*H := by norm_num [-abs_nonneg] at *; linarith
  have Vl : |real V.lo| ≤ 1/2^24*(1+1/2^11)*H := by
    have := o3.small
    norm_num [-abs_nonneg] at *; linarith
  clear p3 t5 t4 n1
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nb : |real N| ≤ (1+1/2^10-1/2^20)*(1/2^24*H) + 1/2^22*L := by
    norm_num [-abs_nonneg] at *; linarith
  have t8 := abs_add_le (real V.hi) (real N)
  exact ⟨_, fast_pair o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)⟩

/-- **The scaling rounds once.** -/
theorem nearest_scaled {r : DF} {k : W} {p : ℕ} (o : Ok r) (n : ∃ x, Alg.Pair x r) (lo : 1/8 ≤ dv r) (hi : dv r ≤ 8)
    (hk : k.toInt = p) (hp : p ≤ 200) : Nearest (dv r*2^p) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨x, P⟩ := n
  have sm := o.small
  have h0 : 1/16 ≤ real r.hi ∧ real r.hi ≤ 16 := by
    have d : dv r = real r.hi + real r.lo := rfl
    have l := abs_le.mp sm
    rcases le_or_gt 0 (real r.hi) with c | c
    · rw [abs_of_nonneg c] at l; norm_num at *; constructor <;> linarith
    · rw [abs_of_neg c] at l; norm_num at *; constructor <;> linarith
  have H0 : 0 < val r.hi := by
    have := h0.1
    unfold real at this
    rw [le_div_iff₀ (by positivity)] at this
    have : (0:ℝ) < val r.hi := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  have dx : dv r = (x:ℝ)/2^149 := (ok_of_pair P).2
  have x0 : 0 < x := by
    have : (0:ℝ) < (x:ℝ)/2^149 := by rw [← dx]; linarith
    have := (div_pos_iff_of_pos_right (by positivity)).mp this
    exact_mod_cast this
  have norm := Atanpi.normal_of_pair P x0 H0
  -- The exponent field of the high word.
  have pos : r.hi.toNat < 2^31 := by
    by_contra c
    have := val_signed r.hi
    rw [ite_eq_left (by omega)] at this
    omega
  have v : real r.hi = (value F.n r.hi.toNat : ℝ)/2^149 := by
    unfold real; rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt pos, Int.cast_natCast]
  have e1 : 50*2^23 ≤ r.hi.toNat := by
    by_contra c
    have : value F.n r.hi.toNat ≤ value F.n (50*2^23) := value_le.mpr (by omega)
    rw [show value F.n (50*2^23) = 2^72 by decide +kernel] at this
    have : (value F.n r.hi.toNat : ℝ) ≤ 2^72 := by exact_mod_cast this
    have := h0.1
    rw [v, le_div_iff₀ (by positivity)] at this
    norm_num at *; linarith
  have e2 : r.hi.toNat < 254*2^23 := by
    by_contra c
    have : value F.n (254*2^23) ≤ value F.n r.hi.toNat := value_le.mpr (by omega)
    rw [show value F.n (254*2^23) = 2^276 by decide +kernel] at this
    have : (2:ℝ)^276 ≤ value F.n r.hi.toNat := by exact_mod_cast this
    have := h0.2
    rw [v, div_le_iff₀ (by positivity)] at this
    norm_num at *; linarith
  have s := scale_spec (p := p) (q := 0) o.hi o.lo norm (by omega) (by omega) (by rw [hk]; simp) (by omega) (by omega)
  rw [show r.hi.toNat/2^31 = 0 by omega, Nat.zero_mul, Nat.zero_add, P.sum, pow_zero] at s
  have n := nearest_round (by norm_num) _ s
  convert n using 1
  rw [dx]
  have : ((x.natAbs : ℕ) : ℝ) = x := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg x0.le]
  push_cast [this]
  ring

/-! ### The input -/

/-- What the fields of a small input say. -/
structure Small (x : W) (s : ℝ) (p : ℕ) : Prop where
  s0 : 1 ≤ s
  s1 : s < 2
  size : |real x| = s/2^p
  sigFin : finite (sig x)
  sigReal : real (sig x) = s
  sigVal : ∃ n : ℤ, val (sig x) = n*2^126
  p1 : 23 ≤ p
  ex : (expo x).toNat = 2^32 - p
  shift : ((-2#32) * expo x).toInt = (2*p : ℕ)
  field : x.toNat % 2^31 / 2^23 = 127 - p

theorem small_of {x : W} (lo : 0x1f800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x34800000) :
    ∃ s p, Small x s p ∧ 23 ≤ p ∧ p ≤ 64 := by
  obtain ⟨X, hX⟩ : ∃ X, X = x.toNat % 2^31 := ⟨_, rfl⟩
  have mx : (mag x).toNat = X := by unfold mag; rw [mag_eq, hX]
  have f0 : 63 ≤ X/2^23 := by omega
  have f1 : X/2^23 ≤ 104 := by omega
  have code : value F.n X = (2^23 + X%2^23)*2^(X/2^23-1) := value_fields (by omega)
  have ex : (expo x).toNat = 2^32 - (127 - X/2^23) := by
    unfold expo
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, mx, show (127#32 : W).toNat = 127 from rfl]
    omega
  have sg : (sig x).toNat = 127*2^23 + X%2^23 := by
    unfold sig
    rw [BitVec.toNat_or, BitVec.toNat_and, mx, show ((127#32 : W) <<< 23).toNat = 2^23*127 from rfl,
      show (0x7fffff#32 : W).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  have sv : val (sig x) = ((2^23 + X%2^23 : ℕ) : ℤ)*2^126 := by
    rw [val_signed, ite_eq_right (by omega), sg, show (127*2^23 + X%2^23) % 2^31 = 127*2^23 + X%2^23 by omega,
      value_fields (by omega), show (127*2^23 + X%2^23) % 2^23 = X%2^23 by omega,
      show (127*2^23 + X%2^23)/2^23 - 1 = 126 by omega]
    push_cast; ring
  have lowm : (2:ℝ)^23 ≤ ((2^23 + X%2^23 : ℕ) : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ ((X%2^23 : ℕ) : ℝ) by positivity]
  have him : ((2^23 + X%2^23 : ℕ) : ℝ) < 2^24 := by exact_mod_cast (show 2^23 + X%2^23 < 2^24 by omega)
  refine ⟨((2^23 + X%2^23 : ℕ) : ℝ)/2^23, 127 - X/2^23, ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, ex, ?_, by omega⟩, by omega, by omega⟩
  · rw [one_le_div (by positivity)]; exact lowm
  · rw [div_lt_iff₀ (by positivity)]; norm_num at *; linarith
  · unfold real
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int, (val_code x).1, ← hX, code, div_div,
      div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add, ← pow_add]
    congr 2; omega
  · unfold finite; rw [sg, F_sign, F_inf]; omega
  · unfold real
    rw [sv, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [mul_assoc]; congr 1; norm_num
  · exact ⟨_, sv⟩
  · have t : ((-2#32) * expo x).toNat = 2*(127 - X/2^23) := by
      rw [BitVec.toNat_mul, ex, show (-2#32 : W).toNat = 2^32-2 from rfl]
      obtain ⟨d, hd⟩ : ∃ d, d = 127 - X/2^23 := ⟨_, rfl⟩
      rw [← hd]
      have d1 : d ≤ 64 := by omega
      have : (2^32-2)*(2^32-d) = 2*d + 2^32*(2^32-2-d) := by
        zify [show d ≤ 2^32 by omega, show 2 ≤ 2^32 by omega, show d ≤ 2^32-2 by omega]; ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), t]

/-! ### The value -/

theorem not_int {x : ℝ} (h : |x| < 1) (h0 : x ≠ 0) (m : ℕ) : x ≠ -m := by
  intro e
  rcases Nat.eq_zero_or_pos m with z | z
  · rw [z] at e; simp at e; exact h0 e
  · have : (1:ℝ) ≤ m := by exact_mod_cast z
    rw [e, abs_neg, abs_of_nonneg (by linarith)] at h; linarith

theorem trigamma_zero {x : ℝ} (h : |x| < 1) (h0 : x ≠ 0) : trigamma x = 1/x^2 + trigamma (1+x) := by
  rcases lt_or_gt_of_ne h0 with n | p
  · exact trigamma_low (by linarith [(abs_lt.mp h).1]) n
  · rw [trigamma_add_one p, add_comm x 1]

/-- The rest of the series next to 1, by a comparison of the terms. -/
theorem near_one {x d : ℝ} (hx : |x| ≤ d) (hd : d ≤ 1/2^22) : |trigamma (1+x) - π^2/6| ≤ 8*d := by
  have hx := abs_le.mp hx
  have d0 : 0 ≤ d := by linarith
  have a1 : 0 < 1 - d := by norm_num at *; linarith
  have z := trigamma_one
  have z2 : π^2/6 ≤ 2 := by have := pi_lt_d2; have := pi_pos; nlinarith
  have up : trigamma (1+x) ≤ π^2/6*(1/(1-d)^2) := by
    refine (trigamma_anti a1 (by linarith)).trans ?_
    rw [← z, trigamma_sum a1, trigamma_sum one_pos, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) (squares a1) ((squares one_pos).mul_right _)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [one_div_mul_one_div, ← mul_pow]
    exact one_div_le_one_div_of_le (pow_pos (mul_pos (by linarith) a1) 2)
      (pow_le_pow_left₀ (mul_nonneg (by linarith) a1.le) (by nlinarith) 2)
  have lo : π^2/6*(1/(1+d)^2) ≤ trigamma (1+x) := by
    refine le_trans ?_ (trigamma_anti (y := 1+d) (by linarith) (by linarith))
    rw [← z, trigamma_sum one_pos, trigamma_sum (by linarith : (0:ℝ) < 1+d), ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) ((squares one_pos).mul_right _) (squares (by linarith))
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [one_div_mul_one_div, ← mul_pow]
    exact one_div_le_one_div_of_le (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by nlinarith) 2)
  have u2 : 1/(1-d)^2 ≤ 1 + 4*d := by
    rw [div_le_iff₀ (by positivity)]; norm_num at *; nlinarith [mul_nonneg d0 d0, mul_nonneg (mul_nonneg d0 d0) d0]
  have l2 : 1 - 4*d ≤ 1/(1+d)^2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg d0 d0, mul_nonneg (mul_nonneg d0 d0) d0]
  have p6 : 0 ≤ π^2/6 := by positivity
  have := mul_le_mul_of_nonneg_left u2 p6
  have := mul_le_mul_of_nonneg_left l2 p6
  have := mul_le_mul_of_nonneg_right z2 d0
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The pair -/

theorem round_scaled (n : ℕ) : round F (2^149) (2^149*n) = round F 1 n := by
  have p : 0 < 2^149 := by decide
  apply Nat.le_antisymm
  · exact round_mono F p (by decide) (by omega)
  · exact round_mono F (by decide) p (by omega)

/-- A product that is a multiple of the last place is exact. -/
theorem prod_pair {a b : W} {x : ℤ} (fa : finite a) (fb : finite b) (fp : finite (fmul a b))
    (e : val a * val b = 2^149*x) : Alg.Pair x (asif_df_2prod a b) := by
  have sc : Product.scale F = 2^149 := by decide
  have sc' : ((Product.scale F : ℕ) : ℤ) = 2^149 := by rw [sc]; norm_num
  have r := product_result fa fb fp
  have ex := r.exact.mpr ⟨x, by rw [e, sc']⟩
  have n : (val a * val b).natAbs = 2^149 * x.natAbs := by rw [e, Int.natAbs_mul]; rfl
  have rd : round F (Product.scale F) (val a * val b).natAbs = round F 1 x.natAbs := by rw [n, sc, round_scaled]
  refine ⟨fp, r.low, ?_, ?_⟩
  · rw [e, sc'] at ex
    exact (mul_left_cancel₀ (by norm_num) ex).symm
  · obtain ⟨fin, mag, pos, neg⟩ := r.product
    rw [rd] at fin mag
    refine ⟨fin, mag, fun h => pos ?_, fun h => neg ?_⟩
    · rw [e]; exact mul_nonneg (by norm_num) h
    · rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

/-- `1/s^2`. -/
theorem square_near {x : W} {s : ℝ} {p : ℕ} (h : Small x s p) :
    Is (square x) (1/s^2) (705/100/2^48*(1/s^2)) ∧ ∃ y, Alg.Pair y (square x) := by
  have fs := h.sigFin
  have rs := h.sigReal
  have s0 := h.s0
  have s1 := h.s1
  obtain ⟨n, hn⟩ := h.sigVal
  have q0 : 1 ≤ s*s := by nlinarith
  have q1 : s*s ≤ 4 := by nlinarith
  have as : |s*s| = s*s := abs_of_pos (by linarith)
  have fp : finite (fmul (sig x) (sig x)) := (mul_real fs fs (by rw [rs, as]; norm_num; linarith)).1
  have P := prod_pair (x := n*n*2^103) fs fs fp (by rw [hn]; ring)
  obtain ⟨ok, v⟩ := ok_of_pair P
  have rv : dv (asif_df_2prod (sig x) (sig x)) = s*s := by
    rw [v, ← rs]
    unfold real
    rw [hn]
    push_cast
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have I : Is (asif_df_2prod (sig x) (sig x)) (s*s) 0 := ⟨ok, by rw [rv, _root_.sub_self, abs_zero]⟩
  have one : Is ⟨0x3f800000#32, 0#32⟩ 1 0 := by
    have := is_word Hypot1.real_one.1
    rwa [Hypot1.real_one.2] at this
  have D := one.div I (by positivity) (by positivity) (by linarith) (by norm_num) (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) (E := 705/100/2^48*(1/s^2)) (by
      rw [zero_div, zero_mul, add_zero, zero_mul, zero_add, abs_one, mul_one, pow_two, mul_one_div])
  have hd := I.high (by positivity)
  rw [as] at hd
  have hd := abs_le.mp hd
  unfold square
  refine ⟨by rw [pow_two] at D ⊢; exact D, ?_⟩
  exact (df_div_low one.1 ok (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by dsimp only; rw [Hypot1.real_one.2]; norm_num) (by dsimp only; rw [Hypot1.real_one.2]; norm_num)).2.1

/-- The stored `ζ(2)`. Its low word is about `9.8e-10` too large, so the pair is good to `2^-29` only. -/
theorem zeta_word : Is ⟨0x3fd28d33#32, 0x322582c3#32⟩ (π^2/6) (1/2^29) := by
  have a : val 0x3fd28d33#32 = 13798707*2^126 := by decide +kernel
  have b : val 0x322582c3#32 = 10846915*2^99 := by decide +kernel
  have r1 : real 0x3fd28d33#32 = 13798707/2^23 := by unfold real; rw [a]; push_cast; norm_num
  have r2 : real 0x322582c3#32 = 10846915/2^50 := by unfold real; rw [b]; push_cast; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_⟩
  · dsimp only; rw [r1, r2, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · unfold dv; dsimp only; rw [r1, r2]
    have n := abs_le.mp pi_near
    have q : (314159265358979323846264338/10^26:ℚ) ≤ piQ - 1/2^100 ∧
        piQ + 1/2^100 ≤ 314159265358979323846264339/10^26 := by
      decide +kernel
    have q1 := (Rat.cast_le (K := ℝ)).mpr q.1
    have q2 := (Rat.cast_le (K := ℝ)).mpr q.2
    push_cast at q1 q2
    have p1 : (314159265358979323846264338/10^26:ℝ) ≤ π := by linarith [n.1]
    have p2 : π ≤ 314159265358979323846264339/10^26 := by linarith [n.2]
    have s1 : (314159265358979323846264338/10^26:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) p1 2
    have s2 : π^2 ≤ (314159265358979323846264339/10^26:ℝ)^2 := pow_le_pow_left₀ pi_pos.le p2 2
    rw [abs_le]
    constructor <;> norm_num at * <;> linarith

/-- `ζ(2)*2^(-2p)` for the largest three exponents. -/
theorem zeta_near {x : W} {s : ℝ} {p : ℕ} (h : Small x s p) (p1 : p ≤ 25) :
    Is (zeta x) (π^2/6*(1/2^(2*p))) (1/2^28*(1/2^(2*p))) := by
  have f := h.field
  have code : ((((2#32 * expo x) + 127#32) <<< 23 : W)).toNat = (127 - 2*p)*2^23 := by
    have e := h.ex
    have p0 := h.p1
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, e, show (2#32 : W).toNat = 2 from rfl,
      show (127#32 : W).toNat = 127 from rfl, Nat.shiftLeft_eq]
    omega
  unfold zeta
  generalize (((2#32 * expo x) + 127#32) <<< 23 : W) = c at *
  have p0 := h.p1
  have fc : finite c := by unfold finite; rw [code, F_sign, F_inf]; omega
  have rc : real c = 1/2^(2*p) := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), code, show (127-2*p)*2^23 % 2^31 = (127-2*p)*2^23 by omega,
      value_fields (by omega), show (127-2*p)*2^23 % 2^23 = 0 by omega, show (127-2*p)*2^23/2^23 - 1 = 126 - 2*p by omega,
      div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [one_mul, mul_assoc, ← pow_add, show (8388608:ℝ) = 2^23 by norm_num, ← pow_add]
    congr 1; omega
  have z0 : (3:ℝ)/2 ≤ π^2/6 := by have := pi_gt_three; nlinarith
  have z1 : π^2/6 ≤ 2 := by have := pi_lt_d2; have := pi_pos; nlinarith
  have az : |π^2/6| = π^2/6 := abs_of_pos (by linarith)
  have c0 : (1:ℝ)/2^50 ≤ 1/2^(2*p) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have c1 : (1:ℝ)/2^(2*p) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  have ac : |(1:ℝ)/2^(2*p)| = 1/2^(2*p) := abs_of_pos (by positivity)
  have M := zeta_word.mulf fc (E := 1/2^28*(1/2^(2*p))) (by rw [az]; norm_num at *; linarith)
    (by rw [az, rc, ac]; generalize (1:ℝ)/2^(2*p) = C at *; norm_num at *; nlinarith)
    (by rw [az, rc, ac]; generalize (1:ℝ)/2^(2*p) = C at *; norm_num at *; nlinarith)
    (by
      rw [az, rc, ac]; generalize (1:ℝ)/2^(2*p) = C at *
      have : π^2/6*C ≤ 2*C := by gcongr
      norm_num at *; linarith)
  rwa [rc] at M

/-- The scaled result: the pair is within 7.6, or 10.2, units of `2^-48` of `trigamma x * 2^(-2p)`. -/
theorem small_near {x : W} {s : ℝ} {p : ℕ} (h : Small x s p) :
    Is (small x) (trigamma (real x)*(1/2^(2*p))) ((if p ≤ 25 then 102/10 else 76/10)/2^48*(trigamma (real x)*(1/2^(2*p)))) ∧
      (∃ y, Alg.Pair y (small x)) ∧ 1/4 ≤ trigamma (real x)*(1/2^(2*p)) ∧ trigamma (real x)*(1/2^(2*p)) ≤ 2 := by
  have s0 := h.s0
  have s1 := h.s1
  have p0 := h.p1
  have P0 : (0:ℝ) < 2^p := by positivity
  have x1 : |real x| < 1/2^22 := by
    rw [h.size, div_lt_div_iff₀ P0 (by positivity)]
    have : (2:ℝ)^23 ≤ 2^p := pow_le_pow_right₀ one_le_two p0
    norm_num at *; linarith
  have x0 : real x ≠ 0 := by rw [← abs_pos, h.size]; positivity
  have sq : (real x)^2 = s^2/2^(2*p) := by rw [← sq_abs, h.size, div_pow, ← pow_mul, mul_comm p 2]
  have tri : trigamma (real x)*(1/2^(2*p)) = 1/s^2 + trigamma (1+real x)*(1/2^(2*p)) := by
    rw [trigamma_zero (x1.trans (by norm_num)) x0, sq, add_mul]
    congr 1
    field_simp
  have near := abs_le.mp (near_one x1.le (le_refl _))
  have z0 : (3:ℝ)/2 ≤ π^2/6 := by have := pi_gt_three; nlinarith
  have z1 : π^2/6 ≤ 2 := by have := pi_lt_d2; have := pi_pos; nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = trigamma (1+real x) := ⟨_, rfl⟩
  rw [← hT] at near tri
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1/s^2 := ⟨_, rfl⟩
  have Y0 : 1/4 ≤ Y := by rw [hY, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have Y1 : Y ≤ 1 := by rw [hY, div_le_one (by positivity)]; nlinarith
  have g0 : (0:ℝ) < 1/2^(2*p) := by positivity
  have g1 : (1:ℝ)/2^(2*p) ≤ 1/2^46 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  obtain ⟨S, ⟨y, hy⟩⟩ := square_near h
  have zn := fun q => zeta_near h q
  rw [← hY] at S
  rw [tri, ← hY]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1/2^(2*p) := ⟨_, rfl⟩
  rw [← hG] at g0 g1 zn ⊢
  have T0 : 1 ≤ T := by norm_num at *; linarith
  have T1 : T ≤ 3 := by norm_num at *; linarith
  have a0 : 0 ≤ T*G := by positivity
  have a1 : T*G ≤ 3/2^46 := by
    calc T*G ≤ 3*(1/2^46) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, by linarith, by norm_num at *; linarith⟩
  · by_cases c : p ≤ 25
    · rw [ite_eq_left c]
      have Z := zn c
      have e : small x = asif_df_add (square x) (zeta x) := by
        unfold small
        rw [show BitVec.ule 0x33000000#32 (mag x) = true from ?_, Bool.cond_true]
        rw [BitVec.ule, decide_eq_true_eq]
        have := h.field; unfold mag; rw [mag_eq, show (0x33000000#32 : W).toNat = 102*2^23 from rfl]; omega
      rw [e]
      have zp : 0 < π^2/6*G := by positivity
      have zq : π^2/6*G ≤ 2/2^46 := by
        calc π^2/6*G ≤ 2*(1/2^46) := by gcongr
          _ = _ := by ring
      have dT : |π^2/6*G - T*G| ≤ 8/2^22*G := by
        rw [← sub_mul, abs_mul, abs_of_pos g0]; gcongr
        rw [abs_le]; constructor <;> linarith [near.1, near.2]
      have ds : 8/2^22*G ≤ 1/2^65 := by
        calc 8/2^22*G ≤ 8/2^22*(1/2^46) := by gcongr
          _ = _ := by norm_num
      have aY : |Y| = Y := abs_of_pos (by linarith)
      have aZ : |π^2/6*G| = π^2/6*G := abs_of_pos zp
      have aS : |Y + π^2/6*G| = Y + π^2/6*G := abs_of_pos (by linarith)
      have B : 1/2^28*G ≤ π^2/6*G/2^20 := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) g0.le
      have B' : 1/2^28*G ≤ 1/2^74 := by
        calc 1/2^28*G ≤ 1/2^28*(1/2^46) := by gcongr
          _ = _ := by norm_num
      have A := S.add Z (E := 1015/100/2^48*Y) (by rw [aY]; norm_num at *; linarith) (by rw [aZ]; exact B)
        (by rw [aY, aZ, aS]; norm_num at *; linarith) (by rw [aY, aZ]; norm_num at *; linarith)
        (by rw [aY, aZ, aS]; norm_num at *; linarith)
      refine ⟨A.1, ?_⟩
      have t := abs_add_le (dv (asif_df_add (square x) (zeta x)) - (Y + π^2/6*G)) (π^2/6*G - T*G)
      rw [show dv (asif_df_add (square x) (zeta x)) - (Y + π^2/6*G) + (π^2/6*G - T*G) =
        dv (asif_df_add (square x) (zeta x)) - (Y + T*G) by ring] at t
      have := A.2
      norm_num [-abs_nonneg] at *; linarith
    · rw [ite_eq_right c]
      have e : small x = square x := by
        unfold small
        rw [show BitVec.ule 0x33000000#32 (mag x) = false from ?_, Bool.cond_false]
        rw [BitVec.ule, decide_eq_false_iff_not]
        have := h.field; unfold mag; rw [mag_eq, show (0x33000000#32 : W).toNat = 102*2^23 from rfl]; omega
      have g2 : G ≤ 1/2^52 := by
        rw [hG]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      have a2 : T*G ≤ 2/2^52 := by
        have : T ≤ 2 := by
          have : π^2/6 ≤ 17/10 := by have := pi_lt_d2; have := pi_pos; nlinarith
          norm_num at *; linarith
        calc T*G ≤ 2*(1/2^52) := by gcongr
          _ = _ := by ring
      rw [e]
      refine ⟨S.1, ?_⟩
      have t := abs_add_le (dv (square x) - Y) (-(T*G))
      rw [abs_neg, abs_of_nonneg a0, show dv (square x) - Y + -(T*G) = dv (square x) - (Y + T*G) by ring] at t
      have := S.2
      norm_num [-abs_nonneg] at *; linarith
  · by_cases c : p ≤ 25
    · have Z := zn c
      have e : small x = asif_df_add (square x) (zeta x) := by
        unfold small
        rw [show BitVec.ule 0x33000000#32 (mag x) = true from ?_, Bool.cond_true]
        rw [BitVec.ule, decide_eq_true_eq]
        have := h.field; unfold mag; rw [mag_eq, show (0x33000000#32 : W).toNat = 102*2^23 from rfl]; omega
      rw [e]
      have zp : 0 < π^2/6*G := by positivity
      have zq : π^2/6*G ≤ 2/2^46 := by
        calc π^2/6*G ≤ 2*(1/2^46) := by gcongr
          _ = _ := by ring
      have aY : |Y| = Y := abs_of_pos (by linarith)
      have aZ : |π^2/6*G| = π^2/6*G := abs_of_pos zp
      have B : 1/2^28*G ≤ π^2/6*G/2^20 := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) g0.le
      have H1 := abs_le.mp (S.high (by rw [aY]; norm_num at *; linarith))
      have H2 := abs_le.mp (Z.high (by rw [aZ]; exact B))
      rw [aY] at H1
      rw [aZ] at H2
      have l1 := S.1.small
      have l2 := Z.1.small
      have h1 : 0 < real (square x).hi := by norm_num at *; linarith
      have h2 : 0 < real (zeta x).hi := by norm_num at *; linarith
      rw [abs_of_pos h1] at l1
      rw [abs_of_pos h2] at l2
      exact df_add_pair (L := 1/2^22) S.1.hi S.1.lo Z.1.hi Z.1.lo (by norm_num [-abs_nonneg] at *; linarith)
        (by rw [abs_of_pos (by linarith)]; norm_num at *; linarith)
        (by rw [abs_of_pos h1, abs_of_pos h2]; norm_num at *; linarith)
    · have e : small x = square x := by
        unfold small
        rw [show BitVec.ule 0x33000000#32 (mag x) = false from ?_, Bool.cond_false]
        rw [BitVec.ule, decide_eq_false_iff_not]
        have := h.field; unfold mag; rw [mag_eq, show (0x33000000#32 : W).toNat = 102*2^23 from rfl]; omega
      rw [e]; exact ⟨y, hy⟩

/-- **The branch below `2^-22`, away from the midpoints.** -/
theorem small_correct {x : W} {ε : ℝ} (lo : 0x1f800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x34800000)
    (c : Clear ε (trigamma (real x))) (e0 : (if 0x33000000 ≤ x.toNat % 2^31 then 102/10 else 76/10)/2^48 ≤ ε) (e1 : ε ≤ 1/2^30) :
    Nearest (trigamma (real x)) (asif_mc_scale_df_pow2 (small x) ((-2#32) * expo x)) := by
  obtain ⟨s, p, h, -, p2⟩ := small_of lo hi
  obtain ⟨I, n, y0, y1⟩ := small_near h
  have f := h.field
  have same : (if 0x33000000 ≤ x.toNat % 2^31 then (102/10:ℝ) else 76/10) = if p ≤ 25 then 102/10 else 76/10 := by
    by_cases q : p ≤ 25
    · rw [ite_eq_left q, ite_eq_left (by omega)]
    · rw [ite_eq_right q, ite_eq_right (by omega)]
  rw [same] at e0
  obtain ⟨y, hy⟩ : ∃ y, y = trigamma (real x)*(1/2^(2*p)) := ⟨_, rfl⟩
  rw [← hy] at I y0 y1
  have back : trigamma (real x) = y*2^(2*p) := by rw [hy]; field_simp
  rw [back] at c ⊢
  have near := I.2.trans (mul_le_mul_of_nonneg_right e0 (by linarith))
  have b : ε*y ≤ 1/2^30*2 := by gcongr
  have nn := abs_le.mp near
  have N := nearest_scaled (r := small x) (p := 2*p) I.1 n (by norm_num at *; linarith) (by norm_num at *; linarith) h.shift
    (by omega)
  have Q0 : (0:ℝ) < 2^(2*p) := by positivity
  have Q1 : (1:ℝ) ≤ 2^(2*p) := one_le_pow₀ one_le_two
  refine nearest_same N fun i => lt_of_le_of_lt ?_ (c.cut e1 (by
    calc (1:ℝ)/2^126 ≤ 1/4*1 := by norm_num
      _ ≤ y*2^(2*p) := by gcongr) i)
  rw [← sub_mul, abs_mul, abs_of_pos Q0, ← mul_assoc]
  gcongr

/-! ### All small inputs -/

theorem Clear.near {ε ε' y y' : ℝ} (c : Clear ε y) (h : ε'*y' + |y' - y| ≤ ε*y) : Clear ε' y' := by
  intro z j a b o
  have := c z j a b o
  have t := abs_add_le (y' - z*2^j) (y - y')
  rw [show y' - z*2^j + (y - y') = y - z*2^j by ring, abs_sub_comm y y'] at t
  linarith

/-- The significand of an input decides, up to a power of two, below `2^-25`. -/
theorem low_clear {neg : Bool} {b i : ℕ} (hb : b < 39) (hi : i < 2^23) (c : Clear (12/2^48) (trigamma (input p38 i))) :
    Clear (76/10/2^48) (trigamma (input (low neg b) i)) := by
  -- The significand `s`, and the inputs as `±s/2^p`.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (2^23+i : ℕ)/2^23 := ⟨_, rfl⟩
  have s0 : 1 ≤ s := by rw [hs, one_le_div (by positivity)]; push_cast; linarith [show (0:ℝ) ≤ i from Nat.cast_nonneg i]
  have s1 : s < 2 := by
    rw [hs, div_lt_iff₀ (by positivity)]
    calc ((2^23+i : ℕ) : ℝ) < (2^24 : ℕ) := by exact_mod_cast (show 2^23+i < 2^24 by omega)
      _ = _ := by norm_num
  have form (u : Binade) (hu : u.b ≤ 64) : |input u i| = s/2^(64-u.b) ∧ input u i ≠ 0 := by
    have S1 : u.s = 1 := by unfold Binade.s; rw [Nat.sub_eq_zero_of_le hu, pow_zero]
    have a : |input u i| = s/2^(64-u.b) := by
      unfold input
      rw [S1, abs_mul, show |(if u.neg then (-1:ℝ) else 1)| = 1 by split <;> simp, one_mul, abs_of_nonneg (by positivity), hs]
      unfold Binade.N
      push_cast
      rw [mul_one, pow_add, div_div]
    exact ⟨a, by rw [← abs_pos, a]; positivity⟩
  have value {u : Binade} {p : ℕ} (hu : u.b ≤ 38) (hp : p = 64 - u.b) :
      1/s^2 ≤ trigamma (input u i)*(1/2^(2*p)) ∧ trigamma (input u i)*(1/2^(2*p)) ≤ 1/s^2 + 2/2^52 := by
    obtain ⟨a, n⟩ := form u (by omega)
    rw [← hp] at a
    have p0 : 26 ≤ p := by omega
    have big : (2:ℝ)^26 ≤ 2^p := pow_le_pow_right₀ one_le_two p0
    have x1 : |input u i| ≤ 1/2^25 := by
      rw [a, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith
    have near := abs_le.mp (near_one x1 (by norm_num))
    have z0 : (3:ℝ)/2 ≤ π^2/6 := by have := pi_gt_three; nlinarith
    have z1 : π^2/6 ≤ 17/10 := by have := pi_lt_d2; have := pi_pos; nlinarith
    have sq : (input u i)^2 = s^2/2^(2*p) := by rw [← sq_abs, a, div_pow, ← pow_mul, mul_comm p 2]
    rw [trigamma_zero (x1.trans_lt (by norm_num)) n, sq, add_mul]
    generalize trigamma (1+input u i) = T at *
    have T0 : 0 ≤ T := by norm_num at *; linarith
    have T1 : T ≤ 2 := by norm_num at *; linarith
    have g : (1:ℝ)/2^(2*p) ≤ 1/2^52 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    rw [show 1/(s^2/2^(2*p))*(1/2^(2*p)) = 1/s^2 by field_simp]
    refine ⟨by linarith [show 0 ≤ T*(1/2^(2*p)) by positivity], ?_⟩
    have : T*(1/2^(2*p)) ≤ 2*(1/2^52) := by gcongr
    linarith
  obtain ⟨p, hp⟩ : ∃ p, p = 64 - b := ⟨_, rfl⟩
  obtain ⟨a0, a1⟩ := value (u := p38) (p := 26) (by decide) (by decide)
  obtain ⟨b0, b1⟩ := value (u := low neg b) (p := p) (show b ≤ 38 by omega) hp
  have c := c.scale (-((2*26 : ℕ) : ℤ))
  rw [zpow_neg, zpow_natCast, ← one_div] at c
  have Y0 : 1/4 ≤ 1/s^2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have d := Clear.near (ε := 12/2^48) (y := trigamma (input p38 i)*(1/2^(2*26))) (ε' := 76/10/2^48)
      (y' := trigamma (input (low neg b) i)*(1/2^(2*p))) c (by
    have : |trigamma (input (low neg b) i)*(1/2^(2*p)) - trigamma (input p38 i)*(1/2^(2*26))| ≤ 2/2^52 := by
      rw [abs_le]; constructor <;> linarith
    norm_num [-abs_nonneg] at *; linarith)
  have d := d.scale ((2*p : ℕ) : ℤ)
  rwa [zpow_natCast, mul_assoc, one_div_mul_cancel (by positivity), mul_one] at d

/-- An input of the table is a listed input. -/
theorem hard_listed {x : W} (hi : x.toNat % 2^31 < 0x34800000) (h : x ∈ hardWords) :
    x.toNat % 2^23 ∈ tinySkip (x.toNat % 2^31 / 2^23 - 63) := by
  have := List.all_eq_true.mp hard_tiny x h
  rw [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with c | c
  · rw [Nat.blt_eq.mpr hi] at c; cases c
  · exact c

theorem tiny_40 {i : ℕ} (h : i ∈ tinySkip 40) : i ∈ p40.skip ∧ i ∈ n40.skip := by
  unfold tinySkip at h
  rw [ite_eq_right (by decide), ite_eq_left rfl, List.mem_filter, List.contains_iff_mem] at h
  exact h

/-- **Inputs below `2^-22` in magnitude.** -/
theorem tiny_correct {x : W} (lo : 0x1f800000 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x34800000) :
    Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
  obtain ⟨b, hb⟩ : ∃ b, b = x.toNat % 2^31 / 2^23 - 63 := ⟨_, rfl⟩
  obtain ⟨i, hi'⟩ : ∃ i, i = x.toNat % 2^23 := ⟨_, rfl⟩
  obtain ⟨neg, hn⟩ : ∃ neg, neg = decide (2^31 ≤ x.toNat) := ⟨_, rfl⟩
  have i0 : i < 2^23 := by omega
  have b1 : b < 42 := by omega
  have xb := x.isLt
  have word (u : Binade) (h1 : u.neg = neg) (h2 : u.b = b) : u.word i = x := by
    apply BitVec.eq_of_toNat_eq
    unfold Binade.word
    rw [BitVec.toNat_ofNat, h1, h2, hn]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true]; omega
    · rw [decide_eq_false s, Bool.cond_false]; omega
  have val (u : Binade) (h1 : u.neg = neg) (h2 : u.b = b) : real x = input u i := by
    have := (input_word (u := u) (by omega) i0).2
    rwa [word u h1 h2] at this
  -- An input that the kernel checked.
  have listed (u : Binade) (h1 : u.neg = neg) (h2 : u.b = b) (P : u.points tinyF = true) (m : i ∈ u.skip) :
      Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
    rw [val u h1 h2]
    have := List.all_eq_true.mp P i m
    exact point_sound this fun f H => by rw [word u h1 h2] at H; exact tinyF_sound hi H
  -- An input that the sweeps cover.
  have regular : Regular x := ⟨lo, by omega, fun _ => by omega⟩
  have hl (h : x ∈ hardWords) : i ∈ tinySkip b := by rw [hi', hb]; exact hard_listed hi h
  have free {ε : ℝ} (soft : x ∉ hardWords) (c : Clear ε (trigamma (real x)))
      (e0 : (if 0x33000000 ≤ x.toNat % 2^31 then 102/10 else 76/10)/2^48 ≤ ε) (e1 : ε ≤ 1/2^30) :
      Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
    rw [next_eq regular soft, next_small hi]
    exact small_correct lo.le hi c e0 e1
  by_cases large : 39 ≤ b
  · have big : 0x33000000 ≤ x.toNat % 2^31 := by omega
    have own (u : Binade) (h1 : u.neg = neg) (h2 : u.b = b) (h3 : u.shape.l = 17) (h4 : u.shape.eps = 45056)
        (S : u.part 0 8 = true ∧ u.part 8 8 = true ∧ u.part 16 8 = true ∧ u.part 24 8 = true ∧
          u.part 32 8 = true ∧ u.part 40 8 = true ∧ u.part 48 8 = true ∧ u.part 56 8 = true)
        (P : u.points tinyF = true) (h5 : ∀ i ∈ tinySkip b, i ∈ u.skip) : Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
      by_cases m : i ∈ u.skip
      · exact listed u h1 h2 P m
      · have c := whole_sound h3 S i0 m
        rw [← val u h1 h2, h4] at c
        exact free (fun h => m (h5 i (hl h))) c (by rw [ite_eq_left big]; norm_num) (by norm_num)
    rcases (show b = 39 ∨ b = 40 ∨ b = 41 by omega) with e | e | e <;> cases neg
    · exact own p39 rfl e.symm rfl rfl p39_clear p39_points (fun i h => by rw [e] at h; simp [tinySkip] at h)
    · exact own n39 rfl e.symm rfl rfl n39_clear n39_points (fun i h => by rw [e] at h; simp [tinySkip] at h)
    · exact own p40 rfl e.symm rfl rfl p40_clear p40_points (fun i h => (tiny_40 (e ▸ h)).1)
    · exact own n40 rfl e.symm rfl rfl n40_clear n40_points (fun i h => (tiny_40 (e ▸ h)).2)
    · exact own p41 rfl e.symm rfl rfl p41_clear p41_points (fun i h => by rw [e] at h; simp [tinySkip] at h)
    · exact own n41 rfl e.symm rfl rfl n41_clear n41_points (fun i h => by rw [e] at h; simp [tinySkip] at h)
  · have b2 : b < 39 := by omega
    by_cases m : i ∈ p38.skip
    · refine listed (low neg b) rfl rfl ?_ m
      cases neg
      · exact low_right b2
      · exact low_left b2
    · have c := whole_sound rfl p38_clear i0 m
      have e : ((p38.shape.eps : ℕ) : ℝ)/2^60 = 12/2^48 := by
        rw [show p38.shape.eps = 49152 from rfl]; norm_num
      rw [e] at c
      have d := low_clear (neg := neg) b2 i0 c
      rw [← val (low neg b) rfl rfl] at d
      exact free (fun h => m (by have := hl h; rwa [tinySkip, ite_eq_left b2] at this)) d (by rw [ite_eq_right (by omega)]) (by norm_num)

end AsIfReal.Trigamma
