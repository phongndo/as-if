import AsIfReal.BesselYPrime
import AsIfReal.BesselYTop
import AsIfReal.BesselIScaledNear
import AsIfReal.AtOver
import AsIfReal.BesselJCode
import AsIfReal.Exp
import AsIf.MathCore.Y1Main

/-!
`y1f` below `2^-26`, where the code returns `-(2/π)/x`. The exact function is larger by at most `6/2^52` after multiplication by `x`.
A midpoint near the quotient is a product of a 24-bit and a 25-bit number near a multiple of `2/π`, and `BesselYPrime` lists them.
-/

namespace AsIfReal.BesselY
open Real AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselY Softsign AsIfReal.Erf
open AsIfReal.BesselJ
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The function -/

theorem T1_size {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/2^52) : -(7/10) ≤ T 1 (eulerMascheroniConstant - log 2) (-(z/4)) ∧
    T 1 (eulerMascheroniConstant - log 2) (-(z/4)) ≤ -(1/2) := by
  have g1 := Real.one_half_lt_eulerMascheroniConstant
  have g2 := Real.eulerMascheroniConstant_lt_two_thirds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨l, hl⟩ : ∃ l, l = eulerMascheroniConstant - log 2 := ⟨_, rfl⟩
  have b1 : -(194/1000) ≤ l := by rw [hl]; norm_num at *; linarith
  have b2 : l ≤ -(2/100) := by rw [hl]; norm_num at *; linarith
  rw [← hl]
  have w1 : |(-(z/4))| ≤ 1/2^54 := by rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num at z1 ⊢; linarith
  obtain ⟨-, tl⟩ := T_tail (n := 1) (I := 1) (l := l) (A := 2) (by norm_num) (by rw [abs_of_nonpos (by linarith)]; push_cast; linarith) w1 (by norm_num)
  have wz : wt 1 0 = 1/2 := by unfold wt; rw [H_succ, H_zero]; norm_num
  rw [Finset.sum_range_one, wz] at tl
  have tl' : |T 1 l (-(z/4)) - (l - 1/2)| ≤ 1/2^50 := by
    refine (le_of_eq ?_).trans (tl.trans ?_)
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
  generalize T 1 l (-(z/4)) = t at *
  rw [abs_le] at tl'
  have h1 := tl'.1
  have h2 := tl'.2
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- `x*Y_1 x` below `2^-26`. -/
theorem Y1_tiny {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2^26) : 2/π ≤ x*-besselY 1 x ∧ x*-besselY 1 x ≤ 2/π + 6/2^52 := by
  have s0 : 0 ≤ x^2 := sq_nonneg x
  have sq : x^2 ≤ 1/2^52 := by
    calc x^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨t1, t2⟩ := T1_size s0 sq
  obtain ⟨r0, r1⟩ := ratio_size
  -- the cylinder function
  have f := BesselI.F_near 1 1 (z := -(x^2/4)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num at sq ⊢; linarith)
  have f' : |BesselI.F 1 (-(x^2/4)) - 1| ≤ 1/2^50 := by
    refine (le_of_eq ?_).trans (f.trans ?_)
    · norm_num [Nat.factorial]
    · rw [abs_neg, abs_of_nonneg (by positivity), pow_one, show ((Nat.factorial 1 : ℕ) : ℝ)*((Nat.factorial (1+1) : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]
      norm_num at sq ⊢; linarith
  -- the logarithm
  have L0 : log x ≤ 0 := Real.log_nonpos x0.le (x1.trans (by norm_num))
  have q0 : 0 ≤ x^2*(-log x) := mul_nonneg s0 (by linarith)
  have q1 : x^2*(-log x) ≤ 18022/1000/2^52 := by
    have y := Real.log_le_sub_one_of_pos (show 0 < 1/2^26/x by positivity)
    rw [Real.log_div (by positivity) x0.ne', one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at y
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have k := mul_le_mul_of_nonneg_left (show -log x ≤ (26*log 2 - 1) + (2^26)⁻¹/x by linarith) s0
    have e : x^2*((26*log 2 - 1) + (2^26)⁻¹/x) = x^2*(26*log 2 - 1) + x*(2^26)⁻¹ := by field_simp
    have k2 : x^2*(26*log 2 - 1) ≤ 1/2^52*(26*(6931471808/10000000000) - 1) :=
      mul_le_mul sq (by norm_num at l2 ⊢; linarith) (by norm_num at l1 ⊢; linarith) (by positivity)
    have k3 : x*(2^26)⁻¹ ≤ 1/2^26*(2^26)⁻¹ := by gcongr
    rw [e] at k
    refine k.trans ((add_le_add k2 k3).trans (by norm_num))
  have e : x*-besselY 1 x = 2/π + 2/π*(x^2*(-log x))*BesselI.F 1 (-(x^2/4))/2 +
      x^2*(2/π*-T 1 (eulerMascheroniConstant - log 2) (-(x^2/4)))/2 := by
    rw [Y_split le_rfl x0, besselJ_eq, show Nat.beq 1 0 = false from rfl, Bool.cond_false, R]
    generalize T 1 (eulerMascheroniConstant - log 2) (-(x^2/4)) = t
    generalize BesselI.F 1 (-(x^2/4)) = F
    generalize log x = L
    generalize 2/π = c
    field_simp; ring
  rw [e]
  generalize T 1 (eulerMascheroniConstant - log 2) (-(x^2/4)) = t at *
  generalize BesselI.F 1 (-(x^2/4)) = F at *
  generalize x^2*(-log x) = q at *
  generalize x^2 = s at *
  generalize 2/π = c at *
  rw [abs_le] at f'
  have F0 : 0 ≤ F := by have := f'.1; norm_num at this ⊢; linarith
  have F1 : F ≤ 1 + 1/2^50 := by linarith [f'.2]
  have a1 : c*q ≤ 6367/10000*(18022/1000/2^52) := mul_le_mul r1 q1 q0 (by norm_num)
  have a2 : c*q*F ≤ 6367/10000*(18022/1000/2^52)*(1+1/2^50) := mul_le_mul a1 F1 F0 (by positivity)
  have a3 : c*-t ≤ 6367/10000*(7/10) := mul_le_mul r1 (by linarith) (by linarith) (by norm_num)
  have a4 : s*(c*-t) ≤ 1/2^52*(6367/10000*(7/10)) := mul_le_mul sq a3 (mul_nonneg r0.le (by linarith)) (by positivity)
  have b1 : 0 ≤ c*q*F := mul_nonneg (mul_nonneg r0.le q0) F0
  have b2 : 0 ≤ s*(c*-t) := mul_nonneg s0 (mul_nonneg r0.le (by linarith))
  constructor
  · linarith
  · have : 6367/10000*(18022/1000/2^52)*(1+1/2^50)/2 + 1/2^52*(6367/10000*(7/10))/2 ≤ (6:ℝ)/2^52 := by norm_num
    linarith

theorem ratio_place : 179192535600708 + 8/100 ≤ 2/π*2^48 ∧ 2/π*2^48 ≤ 179192535600708 + 9/100 := by
  have h1 : (179192535600708 + 81/1000 : ℚ) ≤ (ratioN:ℚ)/2^140*2^48 := by decide +kernel
  have h2 : (ratioN:ℚ)/2^140*2^48 ≤ (179192535600708 + 84/1000 : ℚ) := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h2
  have g := ratio_fine
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at h1 h2
  generalize (ratioN:ℝ)/2^140 = r at *
  generalize 2/π = c at *
  rw [abs_le] at g
  have g1 := g.1
  have g2 := g.2
  norm_num at g1 g2 h1 h2 ⊢
  constructor <;> linarith

/-! ### The midpoints -/

/-- A midpoint of normal numbers is an odd number of 25 bits times a power of two. -/
theorem cut_fields {i : ℕ} (lo : 2^23 ≤ i) : cut i = ((2*(2^23+i%2^23)+1 : ℕ) : ℝ)*(2:ℝ)^(((i/2^23 : ℕ) : ℤ) - 151) := by
  have m := value_fields lo
  have s : value AsIf.EFT.Lane.F.n (i+1) = (2^23+i%2^23+1)*2^(i/2^23-1) := by
    by_cases c : (i+1)%2^23 = 0
    · rw [value_fields (by omega), c, show (i+1)/2^23-1 = (i/2^23-1)+1 by omega, pow_succ 2 (i/2^23-1),
        show 2^23+i%2^23+1 = 2*2^23 by omega]
      ring
    · rw [value_fields (by omega), show (i+1)/2^23 = i/2^23 by omega, show (i+1)%2^23 = i%2^23+1 by omega]
      rfl
  unfold cut mid
  rw [m, s, show ((i/2^23 : ℕ) : ℤ) - 151 = ((i/2^23-1 : ℕ) : ℤ) - (150:ℕ) by omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  generalize i/2^23-1 = E
  push_cast
  ring

theorem cut_small {i : ℕ} (h : i < 2^23) : cut i ≤ 1/2^126 := by
  unfold cut mid
  rw [value_low (by omega), value_low (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((i + (i+1) : ℕ) : ℝ) ≤ 2^24 := by exact_mod_cast (by omega : i + (i+1) ≤ 2^24)
  calc ((i + (i+1) : ℕ) : ℝ)*2^126 ≤ 2^24*2^126 := by gcongr
    _ = _ := by norm_num

/-- Two numbers on the same side of every midpoint have the same rounding. -/
theorem nearest_same {v w : ℝ} {y : BitVec 32} (h : ∀ i < 0x7f800000, (cut i < v ∧ cut i < w) ∨ (v < cut i ∧ w < cut i)) (N : Nearest v y) :
    Nearest w y := by
  refine ⟨N.1, fun i hi => ?_⟩
  rw [N.2 i hi]
  rcases h i hi with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · exact ⟨fun n => absurd (n.elim (·.le) (·.1.le)) (not_le.mpr a), fun n => absurd (n.elim (·.le) (·.1.le)) (not_le.mpr b)⟩

/-- The side of `U` for the numbers near `2/π*2^48` and `2/π*2^49` that have the factor `m`. -/
def Side (U : ℝ) (m : ℕ) : Prop := ∀ N ∈ numbers, N%m = 0 → N/m%2 = 1 →
  (N < 2^48 → N ≤ 179192535600708 → (N:ℝ) < U) ∧ (N < 2^48 → 179192535600709 ≤ N → U < (N:ℝ)) ∧
  (2^48 ≤ N → N ≤ 358385071201416 → (N:ℝ)/2 < U) ∧ (2^48 ≤ N → 358385071201417 ≤ N → U < (N:ℝ)/2)

/-- A midpoint, times the input, is on the same side of the computed quotient `U` and of the exact number `V`. -/
theorem apart {m k : ℕ} {h : ℤ} {C U V : ℝ} (c1 : 179192535600708 + 8/100 ≤ C) (c2 : C ≤ 179192535600708 + 9/100) (odd : k%2 = 1)
    (k1 : 2^24 ≤ k) (k2 : k < 2^25) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (u1 : C - 457/100 ≤ U) (u2 : U ≤ C + 457/100) (v1 : C ≤ V) (v2 : V ≤ C + 3/8)
    (side : m ∈ special → Side U m) : ((m:ℝ)*k*2^h < U ∧ (m:ℝ)*k*2^h < V) ∨ (U < (m:ℝ)*k*2^h ∧ V < (m:ℝ)*k*2^h) := by
  obtain ⟨N, hN⟩ : ∃ N, N = m*k := ⟨_, rfl⟩
  have n1 : 2^47 ≤ N := by
    rw [hN]
    calc 2^47 = 2^23*2^24 := by norm_num
      _ ≤ _ := Nat.mul_le_mul m1 k1
  have n2 : N ≤ 2^49 := by
    rw [hN]
    calc m*k ≤ 2^24*2^25 := Nat.mul_le_mul m2.le k2.le
      _ = _ := by norm_num
  have nr : (m:ℝ)*k = N := by rw [hN]; push_cast; ring
  have a1 : (2:ℝ)^47 ≤ N := by exact_mod_cast n1
  have a2 : (N:ℝ) ≤ 2^49 := by exact_mod_cast n2
  have n0 : N%m = 0 := by rw [hN]; exact Nat.mul_mod_right m k
  have nk : N/m = k := by rw [hN]; exact Nat.mul_div_cancel_left k (by omega)
  have near (h : N ∈ numbers) := side (special_of h hN.symm odd k1 k2 m1 m2) N h n0 (by rw [nk]; exact odd)
  rw [nr]
  have P : 0 < (2:ℝ)^h := by positivity
  rcases le_or_gt h (-2) with l | l
  · have p : (2:ℝ)^h ≤ 1/4 := (zpow_le_zpow_right₀ (by norm_num) l).trans (by norm_num)
    have : (N:ℝ)*2^h ≤ 2^49*(1/4) := mul_le_mul a2 p P.le (by positivity)
    left; norm_num at this; constructor <;> linarith
  rcases le_or_gt 1 h with g | g
  · have p : (2:ℝ) ≤ 2^h := (show (2:ℝ) ≤ 2^(1:ℤ) by norm_num).trans (zpow_le_zpow_right₀ (by norm_num) g)
    have : (2:ℝ)^47*2 ≤ N*2^h := mul_le_mul a1 p (by norm_num) (by positivity)
    right; norm_num at this; constructor <;> linarith
  rcases (by omega : h = 0 ∨ h = -1) with rfl | rfl
  · rw [zpow_zero, mul_one]
    rcases Nat.lt_or_ge N 179192535600704 with w | w
    · have : (N:ℝ) ≤ 179192535600703 := by exact_mod_cast Nat.le_of_lt_succ w
      left; constructor <;> linarith
    rcases Nat.lt_or_ge N 179192535600713 with w' | w'
    · obtain ⟨s1, s2, -, -⟩ := near (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨N-179192535600704, List.mem_range.mpr (by omega),
        by omega⟩)))
      rcases Nat.lt_or_ge 179192535600708 N with g | g
      · have : (179192535600709:ℝ) ≤ N := by exact_mod_cast g
        exact .inr ⟨s2 (by omega) g, by linarith⟩
      · have : (N:ℝ) ≤ 179192535600708 := by exact_mod_cast g
        exact .inl ⟨s1 (by omega) g, by linarith⟩
    · have : (179192535600713:ℝ) ≤ N := by exact_mod_cast w'
      right; constructor <;> linarith
  · rw [show (2:ℝ)^(-1:ℤ) = 1/2 by norm_num, mul_one_div]
    rcases Nat.lt_or_ge N 358385071201408 with w | w
    · have : (N:ℝ) ≤ 358385071201407 := by exact_mod_cast Nat.le_of_lt_succ w
      left; constructor <;> linarith
    rcases Nat.lt_or_ge N 358385071201426 with w' | w'
    · obtain ⟨-, -, s1, s2⟩ := near (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨N-358385071201408, List.mem_range.mpr (by omega),
        by omega⟩)))
      rcases Nat.lt_or_ge 358385071201416 N with g | g
      · have : (358385071201417:ℝ) ≤ N := by exact_mod_cast g
        exact .inr ⟨s2 (by omega) g, by linarith⟩
      · have : (N:ℝ) ≤ 358385071201416 := by exact_mod_cast g
        exact .inl ⟨s1 (by omega) g, by linarith⟩
    · have : (358385071201426:ℝ) ≤ N := by exact_mod_cast w'
      right; constructor <;> linarith

/-! ### The quotient of the code -/

def minusRatio : DF := DF.mk (fneg 0x3f22f983#32) (fneg 0x32dc9c88#32)
def quot (m : ℕ) : DF := asif_df_div minusRatio (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32)

noncomputable def quotOk (m : ℕ) : Bool :=
  dfDivF minusRatio (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) fun q => forceInt (-(val q.hi + val q.lo)*(m:ℤ)) fun Z =>
  numbers.all fun N => !Nat.beq (Nat.mod N m) 0 || Nat.beq (Nat.mod (Nat.div N m) 2) 0 || cond (Nat.blt N (2^48))
    (cond (Nat.ble N 179192535600708) (decide ((N:ℤ)*2^124 < Z)) (decide (Z < (N:ℤ)*2^124)))
    (cond (Nat.ble N 358385071201416) (decide ((N:ℤ)*2^123 < Z)) (decide (Z < (N:ℤ)*2^123)))

theorem quots_ok : (special.all fun m => Nat.beq m 0xc0a608 || quotOk m) = true := by decide +kernel

theorem quot_side {m : ℕ} (hm : m ∈ special) (ne : m ≠ 0xc0a608) : Side (-dv (quot m)*(m*2^25)) m := by
  have h := List.all_eq_true.mp quots_ok m hm
  rw [Bool.or_eq_true, Nat.beq_eq] at h
  have h := h.resolve_left ne
  rw [quotOk, dfDivF_eq, forceInt_eq, List.all_eq_true] at h
  change ∀ N ∈ numbers, _ at h
  rw [show asif_df_div minusRatio (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) = quot m from rfl] at h
  intro N hN n0 n1
  have h := h N hN
  have e : -dv (quot m)*((m:ℝ)*2^25) = ((-(val (quot m).hi + val (quot m).lo)*(m:ℤ) : ℤ) : ℝ)/2^124 := by
    unfold dv real
    rw [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast]; field_simp
  rw [e]
  generalize -(val (quot m).hi + val (quot m).lo)*(m:ℤ) = Z at *
  have P : (0:ℝ) < 2^124 := by positivity
  have two : (2:ℝ)^124 = 2*2^123 := by norm_num
  rw [show Nat.mod N m = 0 from n0, show Nat.mod (Nat.div N m) 2 = 1 from n1, show (!Nat.beq 0 0 || Nat.beq 1 0) = false from rfl, Bool.false_or] at h
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [Nat.blt_eq.mpr a, Bool.cond_true, Nat.ble_eq.mpr b, Bool.cond_true, decide_eq_true_eq] at h
    rw [lt_div_iff₀ P]; exact_mod_cast h
  · rw [Nat.blt_eq.mpr a, Bool.cond_true, show Nat.ble N 179192535600708 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.cond_false, decide_eq_true_eq] at h
    rw [div_lt_iff₀ P]; exact_mod_cast h
  · rw [show Nat.blt N (2^48) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false, Nat.ble_eq.mpr b, Bool.cond_true,
      decide_eq_true_eq] at h
    rw [lt_div_iff₀ P, two, show (N:ℝ)/2*(2*2^123) = N*2^123 by ring]; exact_mod_cast h
  · rw [show Nat.blt N (2^48) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false,
      show Nat.ble N 358385071201416 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, Bool.cond_false, decide_eq_true_eq] at h
    rw [div_lt_iff₀ P, two, show (N:ℝ)/2*(2*2^123) = N*2^123 by ring]; exact_mod_cast h

theorem quot_near {m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) : (∃ z, Pair z (quot m)) ∧ |-dv (quot m)*(m*2^25) - 2/π*2^48| ≤ 457/100 := by
  obtain ⟨r, fin⟩ := BesselI.code_real (a := BitVec.ofNat 32 (0x3f000000+m)) (b := 127) (m := m) (by norm_num) (by norm_num) m1 m2
    (by rw [BitVec.toNat_ofNat]; omega)
  have r : real (BitVec.ofNat 32 (0x3f000000+m)) = m/2^23 := by rw [r]; norm_num; ring
  obtain ⟨od, dd⟩ := BesselI.ok_word fin
  have or : Ok (DF.mk 0x3f22f983#32 0x32dc9c88#32) := ⟨two_pi_sizes.2.1.hi, two_pi_sizes.2.1.lo, by
    have h : |(val 0x32dc9c88#32 : ℚ)/2^149| ≤ 1/2^24 * |(val 0x3f22f983#32 : ℚ)/2^149| := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).mpr h
    rw [Rat.cast_mul, Rat.cast_abs, Rat.cast_abs, ← real_cast, ← real_cast] at this
    exact this.trans (le_of_eq (by push_cast; rfl))⟩
  have hp : real 0x3f22f983#32 = 10680707/2^24 := by unfold real; rw [show val 0x3f22f983#32 = 10680707*2^125 by decide +kernel]; norm_num
  have M1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have ah : |real minusRatio.hi| = 10680707/2^24 := by
    change |real (fneg 0x3f22f983#32)| = _; rw [real_neg, abs_neg, hp, abs_of_pos (by positivity)]
  have on := ok_neg or
  obtain ⟨-, p, e⟩ := AtOver.df_div_pair (r := minusRatio) (d := DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) on od
    (by change _ ≤ real (BitVec.ofNat 32 (0x3f000000+m)); rw [r, le_div_iff₀ (by positivity)]; norm_num at M1 ⊢; linarith)
    (by change real (BitVec.ofNat 32 (0x3f000000+m)) ≤ _; rw [r, div_le_iff₀ (by positivity)]; norm_num at M2 ⊢; linarith)
    (by rw [ah]; norm_num) (by rw [ah]; norm_num)
  refine ⟨p, ?_⟩
  rw [ah, dd, r, show asif_df_div minusRatio (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) = quot m from rfl] at e
  have dr : dv minusRatio = -(real 0x3f22f983#32 + real 0x32dc9c88#32) := by
    change real (fneg 0x3f22f983#32) + real (fneg 0x32dc9c88#32) = _; rw [real_neg, real_neg]; ring
  have w := two_pi_words
  have w3 := two_pi_sizes.2.2
  rw [dr] at e
  generalize dv (quot m) = q at *
  generalize real 0x3f22f983#32 + real 0x32dc9c88#32 = s at *
  generalize real 0x25a94fe1#32 = t at *
  generalize 2/π = c at *
  rw [show -q*((m:ℝ)*2^25) - c*2^48 = -((m/2^23*q - -s) + (c - (s + t)) + t)*2^48 by ring, abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 2^48 by positivity)]
  have t1 := abs_add_le ((m/2^23*q - -s) + (c - (s + t))) t
  have t2 := abs_add_le (m/2^23*q - -s) (c - (s + t))
  have b := t1.trans (add_le_add (t2.trans (add_le_add e w)) w3)
  refine (mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^48 by positivity)).trans ?_
  norm_num

/-- The scaling of a negative pair. -/
theorem scale_negative {r : DF} {z : ℤ} {k : BitVec 32} (p : Pair z r) (lo : 1/2^40 ≤ -dv r) (hi : -dv r ≤ 2^40)
    (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) : 2^31 ≤ (asif_mc_scale_df_pow2 r k).toNat ∧
      Nearest (-dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k &&& 0x7fffffff#32) := by
  obtain ⟨oo, dz⟩ := ok_of_pair p
  have P : (0:ℝ) < 2^149 := by positivity
  have az : ((-z : ℤ) : ℝ) = -dv r*2^149 := by rw [dz, Int.cast_neg]; field_simp
  have z1 : 2^109 ≤ -z := by
    have : ((2^109 : ℤ) : ℝ) ≤ ((-z : ℤ) : ℝ) := by
      rw [az, Int.cast_pow, Int.cast_ofNat]
      calc (2:ℝ)^109 = 1/2^40*2^149 := by norm_num
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have z2 : -z ≤ 2^189 := by
    have : ((-z : ℤ) : ℝ) ≤ ((2^189 : ℤ) : ℝ) := by
      rw [az, Int.cast_pow, Int.cast_ofNat]
      calc _ ≤ (2:ℝ)^40*2^149 := by gcongr
        _ = _ := by norm_num
    exact_mod_cast this
  have s : z < 0 := by omega
  have h0 : val r.hi ≠ 0 := by
    intro h
    have : real r.hi = 0 := by unfold real; rw [h]; simp
    have s := oo.small
    rw [this, abs_zero, mul_zero] at s
    have : dv r = 0 := by unfold dv; rw [this, abs_nonpos_iff.mp s, add_zero]
    rw [this] at lo
    norm_num at lo
  have n := normal_signed p s.ne h0
  have c := Hyp.scale_code (h := r.hi) (l := r.lo) (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) ⟨p.hi, p.lo, n⟩
    (by rw [p.sum]; omega) (by rw [p.sum]; omega) (by omega) k1 k2
  rw [p.sum, ite_eq_left s] at c
  change (asif_mc_scale_df_pow2 r k).toNat = _ at c
  have Q := Nat.two_pow_pos (-k.toInt).toNat
  have top : round AsIf.EFT.Lane.F (2^(-k.toInt).toNat) (z.natAbs*2^k.toInt.toNat) ≤ 0x7f800000 := by
    have := (round_correct AsIf.EFT.Lane.F Q (z.natAbs*2^k.toInt.toNat)).1; rwa [F_inf] at this
  refine ⟨by omega, ?_⟩
  have e : (asif_mc_scale_df_pow2 r k &&& 0x7fffffff#32).toNat = round AsIf.EFT.Lane.F (2^(-k.toInt).toNat) (z.natAbs*2^k.toInt.toNat) := by
    rw [mag_word, BitVec.toNat_ofNat, c]; omega
  have N := Stirling.nearest_round Q (z.natAbs*2^k.toInt.toNat) e
  have za : (z.natAbs : ℝ) = -z := by rw [← Int.cast_natCast z.natAbs, show ((z.natAbs : ℕ) : ℤ) = -z by omega, Int.cast_neg]
  have t : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  have g : -dv r*(2:ℝ)^k.toInt = ((z.natAbs*2^k.toInt.toNat : ℕ) : ℝ)/((2^(-k.toInt).toNat : ℕ) : ℝ)/2^149 := by
    rw [dz, t, Nat.cast_mul, za, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [g]
  exact N

/-! ### The branch -/

theorem split_spec {a : BitVec 32} {e : ℤ} {m : ℕ} (d : Log2.Decoded a e m) : (Y1.frac a).toNat = m ∧ (Y1.expo a).toInt = e := by
  have b := d.bound
  have f := d.frac
  have x := d.exp
  have top : (127#32 <<< 23 : BitVec 32).toNat = 127*2^23 := by decide
  unfold Y1.frac Y1.expo
  unfold Log2.decode at f x
  generalize BitVec.ult a 0x800000#32 = u at f x ⊢
  cases u
  · rw [cond_f] at f x ⊢
    rw [cond_f]
    exact ⟨f, x⟩
  · rw [cond_t] at f x ⊢
    rw [cond_t]
    dsimp only at f x
    refine ⟨?_, x⟩
    have l : ((a <<< (clz a - 8#32).toNat) &&& 0x7fffff#32).toNat < 2^23 := by rw [frac_eq]; omega
    rw [frac_eq, or_eq_add (k := 23) l (by decide), top] at f
    omega

theorem special_word : ∀ n < 130, (0xbed89169#32 + (BitVec.ofNat 32 n <<< 23)).toNat = 0xbed89169 + n*2^23 := by decide +kernel

theorem tiny_rounds {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x32800000) : Rounds (besselY 1 (real a)) (Y1.tiny a) := by
  obtain ⟨e, m', d⟩ := Log2.decoded a0 (by omega)
  obtain ⟨fr, ex⟩ := split_spec d
  have r := Log2.decoded_value d
  have mb := d.bound
  have e0 := d.low
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23+m' := ⟨_, rfl⟩
  have m1 : 2^23 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  have M1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have M0 : (0:ℝ) < m := by linarith [show (0:ℝ) < 2^23 by positivity]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2:ℝ)^e := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  rw [← hE] at r
  have ra : real a*2^23 = m*E := by rw [r, hm]; push_cast; field_simp; norm_num
  have x0 : 0 < real a := by rw [r]; positivity
  have x1 : real a < 1/2^26 := by
    have := value_strict a1
    rw [show value AsIf.EFT.Lane.F.n 0x32800000 = 2^123 by decide +kernel] at this
    have : (value AsIf.EFT.Lane.F.n a.toNat : ℝ) < ((2^123 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Atan.real_of_code (by omega), div_lt_div_iff₀ (by positivity) (by positivity)]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at this
    calc (value AsIf.EFT.Lane.F.n a.toNat : ℝ)*2^26 < 2^123*2^26 := by gcongr
      _ = _ := by norm_num
  have e1 : e < -26 := by
    have : (2:ℝ)^e < 2^(-26:ℤ) := by
      rw [← hE]
      have : E*2^23 ≤ real a*2^23 := by rw [ra, mul_comm]; gcongr
      have := le_of_mul_le_mul_right this (by positivity)
      refine this.trans_lt (x1.trans_le (by norm_num))
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
  have E1 : E ≤ 1/2^27 := by
    rw [hE]; exact (zpow_le_zpow_right₀ (by norm_num) (by omega : e ≤ -27)).trans (by norm_num)
  obtain ⟨y1, y2⟩ := Y1_tiny x0 x1.le
  obtain ⟨c1, c2⟩ := ratio_place
  obtain ⟨w, hw⟩ : ∃ w, w = -besselY 1 (real a) := ⟨_, rfl⟩
  rw [← hw] at y1 y2
  have c0 := ratio_size.1
  have qn := quot_near m1 m2
  generalize 2/π = c at *
  have w0 : 0 < w := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos x0.le (not_lt.mp h)
    linarith
  have ne : (-(Y1.expo a)).toInt = -e := by rw [BitVec.toInt_neg, ex, Int.bmod_def]; split <;> omega
  have goal {y : BitVec 32} (h1 : 2^31 ≤ y.toNat) (h2 : Nearest w (y &&& 0x7fffffff#32)) : Rounds (besselY 1 (real a)) y :=
    .inr ⟨by linarith, h1, by rw [← hw]; exact h2⟩
  unfold Y1.tiny
  by_cases s : m' = 0x40a608
  · -- The significand next to a midpoint.
    have mc : (m:ℝ) = 12625416 := by rw [hm, s]; norm_num
    rw [show Y1.frac a = 0x40a608#32 from BitVec.eq_of_toNat_eq (fr.trans s), show ((0x40a608#32 : BitVec 32) == 0x40a608#32) = true by decide, cond_t]
    by_cases big : 130 ≤ -e
    · rw [show BitVec.sle 130#32 (-(Y1.expo a)) = true by
        rw [BitVec.sle, ne, show (130#32 : BitVec 32).toInt = 130 by decide, decide_eq_true_eq]; exact big, cond_t]
      refine goal (by decide) ?_
      rw [show (0xff800000#32 &&& 0x7fffffff#32 : BitVec 32) = 0x7f800000#32 by decide]
      refine AsIfReal.nearest_top ?_
      have E2 : E ≤ 1/2^130 := by
        rw [hE]; exact (zpow_le_zpow_right₀ (by norm_num) (by omega : e ≤ -130)).trans (by norm_num)
      have : real a*2^128 ≤ real a*w := by
        have : real a*2^23 ≤ 12625416*(1/2^130) := by rw [ra, mc]; gcongr
        norm_num at this c1 ⊢; linarith
      exact le_of_mul_le_mul_left this x0
    · rw [show BitVec.sle 130#32 (-(Y1.expo a)) = false by
        rw [BitVec.sle, ne, show (130#32 : BitVec 32).toInt = 130 by decide, decide_eq_false_iff_not]; exact big, cond_f]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = -e := ⟨(-e).toNat, by omega⟩
      have nw : -(Y1.expo a) = BitVec.ofNat 32 n := by
        apply BitVec.eq_of_toInt_eq
        rw [ne, BitVec.toInt_ofNat', ← hn, Int.bmod_def]; split <;> omega
      have t := special_word n (by omega)
      rw [nw]
      generalize 0xbed89169#32 + (BitVec.ofNat 32 n <<< 23) = y at *
      refine goal (by omega) ?_
      have ty : (y &&& 0x7fffffff#32).toNat = 0x3ed89169 + n*2^23 := by rw [mag_eq, t]; omega
      have F1 := cut_fields (i := 0x3ed89168 + n*2^23) (by omega)
      have F2 := cut_fields (i := 0x3ed89169 + n*2^23) (by omega)
      rw [show 2*(2^23+(0x3ed89168 + n*2^23)%2^23)+1 = 28386001 by omega,
        show (((0x3ed89168 + n*2^23)/2^23 : ℕ) : ℤ) - 151 = -e - (26:ℕ) by omega, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, ← hE] at F1
      rw [show 2*(2^23+(0x3ed89169 + n*2^23)%2^23)+1 = 28386003 by omega,
        show (((0x3ed89169 + n*2^23)/2^23 : ℕ) : ℤ) - 151 = -e - (26:ℕ) by omega, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, ← hE] at F2
      have rm (k : ℝ) : real a*(k*(E⁻¹/2^26)) = 12625416*k/2^49 := by
        have : real a = 12625416*E/2^23 := by rw [← mc, ← ra]; field_simp
        rw [this]; field_simp
      refine AsIfReal.nearest_between (by omega) (by omega) ?_ ?_
      · rw [ty, show 0x3ed89169 + n*2^23 - 1 = 0x3ed89168 + n*2^23 by omega, F1]
        refine lt_of_mul_lt_mul_left ?_ x0.le
        rw [rm]
        refine lt_of_lt_of_le ?_ y1
        norm_num at c1 ⊢; linarith
      · rw [ty, F2]
        refine lt_of_mul_lt_mul_left ?_ x0.le
        rw [rm]
        refine lt_of_le_of_lt y2 ?_
        norm_num at c2 ⊢; linarith
  · -- The quotient.
    rw [show (Y1.frac a == 0x40a608#32) = false from beq_eq_false_iff_ne.mpr fun h => s (by rw [← fr, h]; rfl), cond_f]
    have word : 0x3f800000#32 ||| Y1.frac a = BitVec.ofNat 32 (0x3f000000+m) := by
      apply BitVec.eq_of_toNat_eq
      rw [or_eq_add (k := 23) (by rw [fr]; exact mb) (by decide), fr, show (0x3f800000#32 : BitVec 32).toNat = 0x3f800000 from rfl, BitVec.toNat_ofNat]
      omega
    rw [word]
    change Rounds _ (asif_mc_scale_df_pow2 (quot m) (-(Y1.expo a)))
    obtain ⟨⟨z, p⟩, near⟩ := qn
    have side : m ∈ special → Side (-dv (quot m)*(m*2^25)) m := fun h => quot_side h (by omega)
    obtain ⟨u1, u2⟩ := abs_le.mp near
    obtain ⟨q, hq⟩ : ∃ q, q = -dv (quot m) := ⟨_, rfl⟩
    rw [← hq] at u1 u2 side
    have q1 : 1/4 ≤ q := by
      by_contra h
      have : q*(m*2^25) ≤ 1/4*(2^24*2^25) := by
        have := not_le.mp h
        calc q*(m*2^25) ≤ 1/4*(m*2^25) := by gcongr
          _ ≤ _ := by gcongr
      norm_num at this; linarith
    have q2 : q ≤ 1 := by
      by_contra h
      have : 1*(2^23*2^25) ≤ q*(m*2^25) := by
        have := (not_le.mp h).le
        calc 1*(2^23*2^25) ≤ 1*((m:ℝ)*2^25) := by gcongr
          _ ≤ _ := by gcongr
      norm_num at this; linarith
    obtain ⟨big, N⟩ := scale_negative (k := -(Y1.expo a)) p (by rw [← hq]; exact le_trans (by norm_num) q1) (by rw [← hq]; exact q2.trans (by norm_num))
      (by rw [ne]; omega) (by rw [ne]; omega)
    rw [ne, zpow_neg, ← hq, ← hE] at N
    refine goal big (nearest_same (fun i hi => ?_) N)
    have big1 : 2^20 ≤ q*E⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ E0]
      calc 2^20*E ≤ 2^20*(1/2^27) := by gcongr
        _ ≤ 1/4 := by norm_num
        _ ≤ q := q1
    rcases Nat.lt_or_ge i (2^23) with l | l
    · have cs := cut_small l
      have cs : cut i < 1/2 := lt_of_le_of_lt cs (by norm_num)
      refine .inl ⟨by norm_num at big1; linarith, cs.trans ?_⟩
      by_contra h
      have : real a*w ≤ 1/2^26*(1/2) := mul_le_mul x1.le (not_lt.mp h) w0.le (by positivity)
      norm_num at this c1; linarith
    · rw [cut_fields l]
      obtain ⟨k, hk⟩ : ∃ k, k = 2*(2^23+i%2^23)+1 := ⟨_, rfl⟩
      rw [← hk]
      have A := apart (m := m) (k := k) (h := e + (((i/2^23 : ℕ) : ℤ) - 151) + 25) (V := real a*w*2^48) c1 c2 (by omega) (by omega) (by omega) m1 m2
        (by linarith) (by linarith) (by gcongr) (by norm_num at y2 ⊢; linarith) side
      generalize ((i/2^23 : ℕ) : ℤ) - 151 = j at *
      have X0 : 0 < real a*2^48 := by positivity
      have k1 : real a*2^48*((k:ℝ)*2^j) = m*k*2^(e+j+25) := by
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← hE, show real a*2^48 = m*E*2^25 by rw [← ra]; ring]
        norm_num; ring
      have k2 : real a*2^48*(q*E⁻¹) = q*(m*2^25) := by
        rw [show real a*2^48 = m*E*2^25 by rw [← ra]; ring]; field_simp
      have k3 : real a*2^48*w = real a*w*2^48 := by ring
      rw [← k1, ← k2, ← k3] at A
      exact A.imp (fun h => ⟨lt_of_mul_lt_mul_left h.1 X0.le, lt_of_mul_lt_mul_left h.2 X0.le⟩)
        (fun h => ⟨lt_of_mul_lt_mul_left h.1 X0.le, lt_of_mul_lt_mul_left h.2 X0.le⟩)

end AsIfReal.BesselY
