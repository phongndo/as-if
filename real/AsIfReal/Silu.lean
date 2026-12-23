import AsIfReal.Sigmoid1
import AsIf.MathCore.SiluTable

/-! Correct rounding of `as_if_siluf_cr`: `x/(1 + e^-x)`. -/

namespace AsIfReal.Silu
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Sigmoid1 (Near Make Span sigmoidAt pointIs pointOk outcome of_pointRange coverOk_sound outcomeF_sound)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Signs -/

/-- A check on the magnitude, and the sign. -/
theorem signed_sound {neg : Bool} {f : ℕ → Bool} {y : W} (h : AsIf.Silu.signed neg f y = true) :
    f (y &&& 0x7fffffff#32).toNat = true ∧ (neg = true → 2^31 ≤ y.toNat) ∧ (neg = false → y &&& 0x7fffffff#32 = y ∨
      2^31 ≤ y.toNat ∧ f y.toNat = true) ∨ neg = false ∧ f y.toNat = true := by
  have lt := y.isLt
  unfold AsIf.Silu.signed at h
  cases neg
  · right; exact ⟨rfl, by rwa [cond_f] at h⟩
  · left
    rw [cond_t, Bool.and_eq_true, Nat.ble_eq] at h
    refine ⟨?_, fun _ => h.1, fun c => absurd c (by decide)⟩
    rw [mag_eq, show y.toNat % 2^31 = y.toNat - 2^31 by omega]
    exact h.2

/-- A checked magnitude with the right sign is the rounded value. -/
theorem rounds_signed {neg : Bool} {mk : Make} {D : ℝ → Prop} {F G : ℝ → ℝ} (M : Makes mk D F) {g : ℕ} {s : ℤ} {y : W}
    (ok : AsIf.Silu.signed neg (fun n => pointIs mk g s n) y = true) {X : ℝ} (hX : X*2^g = s) (dom : D X)
    (hF : F X = cond neg (-G X) (G X)) (pos : 0 < F X) : Rounds (G X) y := by
  rcases signed_sound ok with ⟨h, h1, -⟩ | ⟨rfl, h⟩
  · have N := point_nearest M h hX dom
    cases neg
    · rw [Bool.cond_false] at hF
      unfold AsIf.Silu.signed at ok
      rw [cond_f] at ok
      exact .inl ⟨by rwa [← hF], by rw [← hF]; exact point_nearest M ok hX dom⟩
    · rw [Bool.cond_true] at hF
      exact .inr ⟨by rw [hF] at pos; linarith, h1 rfl, by rwa [← hF]⟩
  · rw [Bool.cond_false] at hF
    exact .inl ⟨by rwa [← hF], by rw [← hF]; exact point_nearest M h hX dom⟩

/-- A computed value near a number whose magnitude is far from the midpoints. -/
theorem rounds_of_far {V Y δ : ℝ} {w : W} (N : Rounds V w) (near : |V - Y| ≤ δ) (small : δ < |Y|)
    (far : ∀ i, δ < |(|Y|) - cut i|) : Rounds Y w := by
  have b := abs_le.mp near
  have δ0 := (abs_nonneg _).trans near
  rcases N with ⟨p, N⟩ | ⟨p, h, N⟩
  · have Y0 : 0 < Y := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at small
      linarith [b.2]
    rw [abs_of_pos Y0] at far
    exact .inl ⟨Y0, nearest_of_far N near far⟩
  · have Y0 : Y < 0 := by
      by_contra n
      rw [abs_of_nonneg (not_lt.mp n)] at small
      linarith [b.1]
    rw [abs_of_neg Y0] at far
    exact .inr ⟨Y0, h, nearest_of_far N (δ := δ) (by rw [abs_le]; constructor <;> linarith [b.1, b.2]) far⟩

/-- **The maker describes the magnitude.** -/
theorem silu_makes (neg : Bool) (n d : ℕ) :
    Makes (AsIf.Silu.siluAt neg n d) (fun _ => True) (fun X => cond neg (-X) X*sigmoid X) := by
  intro R z f hR h y hy _
  unfold AsIf.Silu.siluAt at h
  obtain ⟨S, k, hS, h⟩ := sigmoid_makes n d R z _ hR h y hy trivial
  have a : Is y (cond neg ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (AsIf.Sigmoid1.argumentAt z))
      (cond neg (-(z/2^80 + y)) (z/2^80 + y)) := by
    cases neg
    · exact argument_is z y
    · unfold Is
      simp only [line, Bool.cond_true]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
  obtain ⟨F, hF, h⟩ := mul_is hy hR a hS h
  exact ⟨F, k, by dsimp only; rwa [mul_div_assoc], h⟩

/-! ### Small arguments -/

/-- Products of tiny pairs. -/
theorem df_mul_tiny {r s : DF} {D : ℝ} (o : Ok r) (K1 : 1/2^103 ≤ |real r.hi| * D) (K2 : |real r.hi| * D ≤ 1)
    (s1 : finite s.hi) (s2 : finite s.lo) (sh : |real s.hi| ≤ D) (sl : |real s.lo| ≤ 1/2^20*D) :
    finite (asif_df_mul r s).hi ∧ finite (asif_df_mul r s).lo ∧
    |real (asif_df_mul r s).hi| ≤ (1+1/2^18) * (|real r.hi| * D) ∧
    |real (asif_df_mul r s).lo| ≤ 1/2^21 * (|real r.hi| * D) ∧
    |dv (asif_df_mul r s) - dv r * dv s| ≤ 1/2^38 * (|real r.hi| * D) := by
  have rs := o.small
  have R0 := abs_nonneg (real r.hi)
  obtain ⟨K, hK⟩ : ∃ K, K = |real r.hi| * D := ⟨_, rfl⟩
  rw [← hK] at K1 K2
  have m1 : |real r.hi * real s.hi| ≤ K := by
    rw [hK, abs_mul]; exact mul_le_mul_of_nonneg_left sh R0
  have m2 : |real r.lo * real s.hi| ≤ 1/2^24*K := by
    rw [hK, abs_mul, ← mul_assoc]; exact mul_le_mul rs sh (abs_nonneg _) (by positivity)
  have m3 : |real r.hi * real s.lo| ≤ 1/2^20*K := by
    rw [hK, abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left sl R0
  have m4 : |real r.lo * real s.lo| ≤ 1/2^44*K := by
    rw [hK, abs_mul]
    refine (mul_le_mul rs sl (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  rw [← hK]
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real o.hi s1 (m1.trans (K2.trans (by norm_num)))
  unfold asif_df_mul
  dsimp only
  have n0 := abs_near p4
  have dr : dv r * dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
      real r.lo*real s.lo := by unfold dv; ring
  rw [dr]
  generalize asif_df_2prod r.hi s.hi = P at *
  have dP : dv P = real P.hi + real P.lo := rfl
  clear hK dr rs sh sl R0
  obtain ⟨f1, e1⟩ := fma_real o.lo s1 p2 (by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have t1 := abs_add_le (real r.lo * real s.hi) (real P.lo)
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  obtain ⟨f2, e2⟩ := fma_real o.hi s2 f1 (by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_nonneg, -abs_mul] at *; linarith)
  have t2 := abs_add_le (real r.hi * real s.lo) (real L1)
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  generalize real r.hi*real s.hi = A at *
  generalize real r.lo*real s.hi = B at *
  generalize real r.hi*real s.lo = C at *
  generalize real r.lo*real s.lo = E at *
  have Ph : |real P.hi| ≤ (1+1/2^20)*K := by norm_num [-abs_nonneg] at *; linarith
  have Lb : |real L2| ≤ 1/2^19*K := by norm_num [-abs_nonneg] at *; linarith
  have err : |real P.hi + real L2 - (A + B + C + E)| ≤ 1/2^39*K := by
    rw [show real P.hi + real L2 - (A + B + C + E) = (dv P - A) + (real L1 - (B + real P.lo)) +
      (real L2 - (C + real L1)) + -E by rw [dP]; ring]
    have a1 := abs_add_le (dv P - A) (real L1 - (B + real P.lo))
    have a2 := abs_add_le (dv P - A + (real L1 - (B + real P.lo))) (real L2 - (C + real L1))
    have a3 := abs_add_le (dv P - A + (real L1 - (B + real P.lo)) + (real L2 - (C + real L1))) (-E)
    rw [abs_neg] at a3
    norm_num [-abs_nonneg] at *; linarith
  clear p3 p4 p5 e1 e2 n0 n1 n2 t1 t2 m1 m2 m3 m4 dP
  obtain ⟨f3, f4, e3, h3, l3⟩ := fast_crude p1 f2 (by norm_num [-abs_nonneg] at *; linarith)
  have t3 := abs_add_le (real P.hi) (real L2)
  generalize asif_df_fast2sum P.hi L2 = V at *
  refine ⟨f3, f4, ?_, ?_, ?_⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · have a := abs_add_le (dv V - (real P.hi + real L2)) (real P.hi + real L2 - (A + B + C + E))
    rw [sub_add_sub_cancel] at a
    norm_num [-abs_nonneg] at *; linarith

/-- A multiple of 4 units is divided by 4 without an error. -/
theorem quarter_exact {a : W} (fa : finite a) (h : (4:ℤ) ∣ val a) :
    finite (fmul a 0x3e800000#32) ∧ real (fmul a 0x3e800000#32) = real a/4 := by
  obtain ⟨c, hc⟩ := h
  have fq : finite 0x3e800000#32 := by unfold finite; decide
  have vq : val 0x3e800000#32 = 2^147 := by decide +kernel
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have fit : Fits F c := by
    rcases Nat.lt_or_ge s 2 with l | g
    · refine fits_of c.natAbs 0 (by simp) ?_ (by decide)
      have : m*2^s ≤ 2^24*2 := Nat.mul_le_mul (by omega) (by
        calc 2^s ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 := rfl)
      omega
    · refine fits_of m (s-2) ?_ (by omega) (by omega)
      have : 2^s = 4*2^(s-2) := by rw [show 4 = 2^2 from rfl, ← pow_add]; congr 1; omega
      rw [this, Nat.mul_left_comm] at e
      omega
  obtain ⟨f, v⟩ := mul_exact (y := c) fa fq (by rw [hc, vq]; ring) fit
  refine ⟨f, ?_⟩
  change real (mul a _) = _
  unfold real
  rw [v, hc]; push_cast; ring

/-- Both parts of the square of a word are multiples of 4 units. -/
theorem square_parts {x : W} (fx : finite x) (lo : 1/2^25 ≤ |real x|) (hi : |real x| ≤ 1) :
    (4:ℤ) ∣ val (asif_df_2prod x x).hi ∧ (4:ℤ) ∣ val (asif_df_2prod x x).lo := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨o, e⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have size {w : W} (fw : finite w) {j : ℕ} (hj : j ≤ 80) (h : 1/2^j ≤ |real w|) : ((2^(125-j) : ℕ) : ℤ) ∣ val w := by
    obtain ⟨m, s, e, m1, -, -⟩ := mantissa fw
    have l1 : 2^(149-j) ≤ (val w).natAbs := by
      unfold real at h
      rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T] at h
      have : ((2^(149-j) : ℕ) : ℝ) ≤ (val w).natAbs := by
        refine le_trans (le_of_eq ?_) h
        rw [show (2:ℝ)^149 = 2^(149-j)*2^j by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp
      exact_mod_cast this
    have s2 : 125 - j ≤ s := by
      by_contra lt
      have : m*2^s < 2^24*2^(125-j) := by
        calc m*2^s < 2^24*2^s := Nat.mul_lt_mul_of_pos_right m1 (Nat.pow_pos (by decide))
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← pow_add, show 24 + (125 - j) = 149 - j by omega] at this
      omega
    rw [← Int.natAbs_dvd_natAbs, e, Int.natAbs_natCast]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 s2) m
  have dx := size fx (j := 25) (by decide) lo
  obtain ⟨c, hc⟩ := dx
  have sq : 1/2^50 ≤ dv (asif_df_2prod x x) := by
    rw [e, ← abs_mul_abs_self]
    calc (1:ℝ)/2^50 = 1/2^25*(1/2^25) := by norm_num
      _ ≤ _ := by gcongr
  have hp := hi_pos o (by linarith [show (0:ℝ) < 1/2^50 by positivity])
  have p := ok_parts o
  rw [abs_of_pos hp, abs_of_pos (by linarith [show (0:ℝ) < 1/2^50 by positivity] : 0 < dv (asif_df_2prod x x))] at p
  have dh := size o.hi (j := 51) (by decide) (by rw [abs_of_pos hp]; have := p.2.1; norm_num at this sq ⊢; linarith)
  have dh : (4:ℤ) ∣ val (asif_df_2prod x x).hi := dvd_trans (by norm_num) dh
  refine ⟨dh, ?_⟩
  have sum : val (asif_df_2prod x x).hi + val (asif_df_2prod x x).lo = 2^51*(c*c) := by
    have h : (val (asif_df_2prod x x).hi + val (asif_df_2prod x x).lo : ℝ)*2^149 = val x*val x := by
      unfold dv real at e
      field_simp at e
      linarith
    have h : (val (asif_df_2prod x x).hi + val (asif_df_2prod x x).lo)*2^149 = val x*val x := by exact_mod_cast h
    rw [hc] at h
    have : (val (asif_df_2prod x x).hi + val (asif_df_2prod x x).lo)*2^149 = 2^51*(c*c)*2^149 := by
      rw [h]; push_cast; ring
    exact mul_right_cancel₀ (by positivity) this
  have : val (asif_df_2prod x x).lo = 2^51*(c*c) - val (asif_df_2prod x x).hi := by omega
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_left (by norm_num) _) dh

/-- The last steps: two pairs and a correction, rounded once. `A` is the scale of the first word. -/
theorem finish_near {s : DF} {q c1 c2 : W} {A : ℝ} (A0 : 0 < A) (A1 : A ≤ 1) (os : Ok s) (s1 : 9/10*A ≤ |real s.hi|)
    (s2 : |real s.hi| ≤ 11/10*A) (fq : finite q) (hq : |real q| ≤ 1/2^27*A) (f1 : finite c1) (f2 : finite c2)
    (h1 : |real c1| ≤ 1/2^16*A) (h2 : |real c2| ≤ 1/2^36*A) :
    ∃ V, Rounds V (asif_mc_rto_add3 s.hi (asif_df_2sum (asif_df_2sum s.lo q).hi c1).hi
        (fadd (fadd (asif_df_2sum s.lo q).lo (asif_df_2sum (asif_df_2sum s.lo q).hi c1).lo) c2)) ∧
      |V - (dv s + real q + real c1 + real c2)| ≤ 1/2^58*A := by
  have T : (0:ℝ) < 2^149 := by positivity
  have sl := os.small
  have p0 : |real s.lo| ≤ 1.1/2^24*A := by crunch
  obtain ⟨o1, e1⟩ := two_real os.lo fq (by crunch)
  have t1 := abs_add_le (real s.lo) (real q)
  generalize asif_df_2sum s.lo q = S at *
  have r1 := ok_parts o1
  rw [e1] at r1
  have S1 : |real S.hi| ≤ 1.3/2^24*A := by crunch
  have S2 : |real S.lo| ≤ 1.3/2^47*A := by crunch
  obtain ⟨o2, e2⟩ := two_real o1.hi f1 (by crunch)
  have t2 := abs_add_le (real S.hi) (real c1)
  generalize asif_df_2sum S.hi c1 = R at *
  have r2 := ok_parts o2
  rw [e2] at r2
  have R1 : |real R.hi| ≤ 1.1/2^16*A := by crunch
  have R2 : |real R.lo| ≤ 1.1/2^39*A := by crunch
  obtain ⟨f3, e3⟩ := add_real o1.lo o2.lo (by
    have := abs_add_le (real S.lo) (real R.lo); crunch)
  have n3 := abs_near e3
  have t3 := abs_add_le (real S.lo) (real R.lo)
  generalize fadd S.lo R.lo = a at *
  have a1 : |real a| ≤ 1.2/2^39*A := by crunch
  obtain ⟨f4, e4⟩ := add_real f3 f2 (by
    have := abs_add_le (real a) (real c2); crunch)
  have n4 := abs_near e4
  have t4 := abs_add_le (real a) (real c2)
  generalize fadd a c2 = u at *
  have u1 : |real u| ≤ 1.2/2^36*A := by crunch
  have size (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have r := AsIf.LogTools.rto_sum os.hi o2.hi f4 (by
      have : 32*(|real R.hi| + |real u|) ≤ |real s.hi| := by crunch
      rw [size, size, size, ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at this
      exact_mod_cast this)
    (by
      intro z
      have : real s.hi = 0 := by unfold real; rw [z]; simp
      rw [this, abs_zero] at s1; linarith)
    (by
      have : |real s.hi| ≤ 2 := by crunch
      rw [size, div_le_iff₀ T] at this
      have : ((val s.hi).natAbs : ℝ) ≤ ((2^240 : ℕ) : ℝ) := this.trans (by norm_num)
      exact_mod_cast this)
  dsimp only at r
  obtain ⟨ne, code, -⟩ := r
  have N := rounds_code (p := 0) (q := 0) ne (by rw [pow_zero, mul_one]; exact code)
  have V : ((val s.hi + val R.hi + val u : ℤ) : ℝ)/2^149*(2^0/2^0) = real s.hi + real R.hi + real u := by
    unfold real; push_cast; ring
  rw [V] at N
  refine ⟨_, N, ?_⟩
  have d : real s.hi + real R.hi + real u - (dv s + real q + real c1 + real c2) =
      (real u - (real a + real c2)) + (real a - (real S.lo + real R.lo)) := by
    unfold dv at e1 e2 ⊢; linarith
  rw [d]
  refine (abs_add_le _ _).trans ?_
  crunch

theorem small_eq (x : W) : AsIf.Silu.small x =
    let t := asif_df_2prod x x
    let s := asif_df_2sum (fmul x 0x3f000000#32) (fmul t.hi 0x3e800000#32)
    let c := asif_df_mul (smallPoly t) (asif_df_mul t t)
    let a := asif_df_2sum s.lo (fmul t.lo 0x3e800000#32)
    let b := asif_df_2sum a.hi c.hi
    asif_mc_rto_add3 s.hi b.hi (fadd (fadd a.lo b.lo) c.lo) := rfl

set_option maxHeartbeats 1000000 in
/-- **The result for `2^-24 ≤ |x| < 1/16`.** -/
theorem small_value {x : W} (fx : finite x) (lo : 1/2^24 ≤ |real x|) (hi : |real x| ≤ 1/16) :
    ∃ V, Rounds V (AsIf.Silu.small x) ∧ |V - real x*sigmoid (real x)| ≤ 1/2^52*|real x*sigmoid (real x)| := by
  obtain ⟨o2, e2⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨q1, q2⟩ := square_parts fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨A, hA⟩ : ∃ A, A = |real x| := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact lt_of_lt_of_le (by positivity) lo
  have sq : real x*real x = A*A := by rw [hA, abs_mul_abs_self]
  rw [← hA] at lo hi
  have z0 : 1/2^48 ≤ A*A := by
    calc (1:ℝ)/2^48 = 1/2^24*(1/2^24) := by norm_num
      _ ≤ _ := by gcongr
  have z1 : A*A ≤ 1/2^4*A := by gcongr; norm_num at hi ⊢; linarith
  have z2 : A*A ≤ 1/2^8 := by norm_num at z1 hi ⊢; linarith
  have cube : A*A*(A*A) ≤ 1/2^12*A := by
    calc A*A*(A*A) ≤ 1/2^8*(1/2^4*A) := by gcongr
      _ = _ := by ring
  have cube0 : 1/2^96 ≤ A*A*(A*A) := by
    calc (1:ℝ)/2^96 = 1/2^48*(1/2^48) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨op, ep⟩ := smallPoly_near o2 (by rw [e2, sq]; positivity) (by rw [e2, sq]; exact z2)
  have p2 := ok_parts o2
  have h2 := hi_pos o2 (by rw [e2, sq]; positivity)
  rw [abs_of_pos h2, abs_of_pos (by rw [e2, sq]; positivity : 0 < dv (asif_df_2prod x x)), e2, sq] at p2
  obtain ⟨g1, v1⟩ := quarter_exact o2.hi q1
  obtain ⟨g2, v2⟩ := quarter_exact o2.lo q2
  obtain ⟨g3, v3⟩ := mul_two (k := -1) (w := 0x3f000000#32) fx (by unfold finite; decide) (by decide +kernel)
    (by rw [← hA]; exact le_trans (by norm_num) lo) (by rw [← hA]; exact hi.trans (by norm_num)) (by norm_num) (by norm_num)
  have v3 : real (fmul x 0x3f000000#32) = real x/2 := by rw [v3]; norm_num [zpow_neg]; ring
  have E2 := e2
  rw [sq] at e2
  rw [e2] at ep
  -- The fourth power.
  have sl := o2.small
  rw [abs_of_pos h2] at sl
  obtain ⟨m1, m2, m3, m4, m5⟩ := df_mul_tiny (r := asif_df_2prod x x) (s := asif_df_2prod x x)
    (D := real (asif_df_2prod x x).hi) o2
    (by
      rw [abs_of_pos h2]
      calc (1:ℝ)/2^103 ≤ (1/2^49)*(1/2^49) := by norm_num
        _ ≤ _ := by
          have : 1/2^49 ≤ real (asif_df_2prod x x).hi := by have := p2.2.1; norm_num at this z0 ⊢; linarith
          gcongr)
    (by
      rw [abs_of_pos h2]
      have : real (asif_df_2prod x x).hi ≤ 1 := by have := p2.1; norm_num at this z2 ⊢; linarith
      calc _ ≤ (1:ℝ)*1 := by gcongr
        _ = 1 := by norm_num)
    o2.hi o2.lo (by rw [abs_of_pos h2]) (by norm_num [-abs_nonneg] at sl ⊢; linarith)
  rw [abs_of_pos h2] at m3 m4 m5
  rw [e2] at m5
  rw [small_eq]
  dsimp only
  have hh : real (asif_df_2prod x x).hi*real (asif_df_2prod x x).hi ≤ 1.00001*(A*A*(A*A)) := by
    calc _ ≤ ((1 + 1/2^23)*(A*A))*((1 + 1/2^23)*(A*A)) := by gcongr <;> exact p2.1
      _ = (1 + 1/2^23)^2*(A*A*(A*A)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have eh : real (asif_df_2prod x x).hi + real (asif_df_2prod x x).lo = A*A := e2
  generalize asif_df_2prod x x = t at *
  generalize real t.hi*real t.hi = H2 at *
  generalize smallPoly t = P at *
  generalize asif_df_mul t t = Q at *
  obtain ⟨B, hB⟩ : ∃ B, B = A*A*(A*A) := ⟨_, rfl⟩
  rw [← hB] at cube cube0 hh m5
  have Q1 : |real Q.hi| ≤ 1.0001*B := by norm_num [-abs_nonneg] at m3 hh ⊢; linarith
  have Q2 : |real Q.lo| ≤ 1/2^20*(1.0001*B) := by norm_num [-abs_nonneg] at m4 hh cube0 ⊢; linarith
  have Q3 : |dv Q - B| ≤ 1.001/2^38*B := by norm_num [-abs_nonneg] at m5 hh ⊢; linarith
  -- The polynomial.
  obtain ⟨G, hG⟩ : ∃ G, G = -1/48 + A*A/480 - 17*(A*A)^2/80640 + 31*(A*A)^3/1451520 := ⟨_, rfl⟩
  rw [← hG] at ep
  have sq2 : (A*A)^2 ≤ (1/2^8)^2 := by gcongr
  have sq3 : (A*A)^3 ≤ (1/2^8)^3 := by gcongr
  have sq2' : 0 ≤ (A*A)^2 := by positivity
  have sq3' : 0 ≤ (A*A)^3 := by positivity
  have G0 : |G| ≤ 0.0209 := by
    rw [hG, abs_le]; constructor <;> norm_num at sq2 sq3 z2 z0 ⊢ <;> linarith
  have G1 : 0.0208 ≤ |G| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [hG]; norm_num at sq2 sq3 z2 ⊢; linarith
  have Pn := abs_near ep
  have Pm := abs_near (x := G) (y := dv P) (le_of_eq_of_le (abs_sub_comm _ _) ep)
  have pP := ok_parts op
  have Ph : |real P.hi| ≤ 0.021 := by have := pP.1; norm_num [-abs_nonneg] at this Pn G0 ⊢; linarith
  have Ph' : 0.0207 ≤ |real P.hi| := by have := pP.2.1; norm_num [-abs_nonneg] at this Pm G1 ⊢; linarith
  have B1 : B ≤ 1/2^16 := by norm_num at cube hi ⊢; linarith
  have B0 : 0 < B := by rw [hB]; positivity
  have K0 : 0.0207*(1.0001*B) ≤ |real P.hi| *(1.0001*B) := by gcongr
  have K1 : |real P.hi| *(1.0001*B) ≤ 0.021*(1.0001*B) := by gcongr
  obtain ⟨k1, k2, k3, k4, k5⟩ := df_mul_tiny (r := P) (s := Q) (D := 1.0001*B) op
    (by norm_num [-abs_nonneg] at K0 cube0 ⊢; linarith) (by norm_num [-abs_nonneg] at K1 B1 ⊢; linarith) m1 m2 Q1 Q2
  generalize asif_df_mul P Q = K at *
  generalize |real P.hi| *(1.0001*B) = Z at *
  have near : |dv K - B*G| ≤ 1/2^42*B := by
    have t1 : |dv P*(dv Q - B)| ≤ 0.021*(1.001/2^38*B) := by
      rw [abs_mul]
      have : |dv P| ≤ 0.021 := by norm_num [-abs_nonneg] at Pn G0 ⊢; linarith
      gcongr
    have t2 : |B*(dv P - G)| ≤ B*(1/3/2^48) := by rw [abs_mul, abs_of_pos B0]; gcongr
    have a := abs_add_le (dv K - dv P*dv Q) (dv P*(dv Q - B) + B*(dv P - G))
    have b := abs_add_le (dv P*(dv Q - B)) (B*(dv P - G))
    rw [show dv K - dv P*dv Q + (dv P*(dv Q - B) + B*(dv P - G)) = dv K - B*G by ring] at a
    norm_num [-abs_mul, -abs_nonneg] at a b t1 t2 k5 K1 ⊢; linarith
  -- The first sum.
  obtain ⟨os, es⟩ := two_real g3 g1 (by
    rw [v3, v1, abs_div, abs_div, ← hA, abs_of_pos h2]
    have := p2.1; norm_num at this z2 hi ⊢; linarith)
  rw [v3, v1] at es
  have ps := ok_parts os
  have S0 : |dv (asif_df_2sum (fmul x 0x3f000000#32) (fmul t.hi 0x3e800000#32)) - real x/2| ≤ 1/60*A := by
    rw [es, add_sub_cancel_left, abs_of_pos (by positivity)]
    have := p2.1; norm_num at this z1 ⊢; linarith
  have S1 := abs_near S0
  have S2 := abs_near (x := real x/2) (y := dv (asif_df_2sum (fmul x 0x3f000000#32) (fmul t.hi 0x3e800000#32)))
    (le_of_eq_of_le (abs_sub_comm _ _) S0)
  rw [abs_div, ← hA] at S1 S2
  generalize asif_df_2sum (fmul x 0x3f000000#32) (fmul t.hi 0x3e800000#32) = s at *
  have ql : |real (fmul t.lo 0x3e800000#32)| ≤ 1/2^27*(A/2) := by
    rw [v2, abs_div]
    have := p2.2.2
    norm_num [-abs_nonneg] at this z1 ⊢; linarith
  obtain ⟨V, N, near2⟩ := finish_near (A := A/2) (by positivity) (by linarith) os
    (by have := ps.2.1; norm_num [-abs_nonneg] at this S2 ⊢; linarith)
    (by have := ps.1; norm_num [-abs_nonneg] at this S1 ⊢; linarith) g2 ql k1 k2
    (by norm_num [-abs_nonneg] at k3 K1 cube ⊢; linarith) (by norm_num [-abs_nonneg] at k4 K1 cube ⊢; linarith)
  refine ⟨V, N, ?_⟩
  -- Collect.
  have T := Sigmoid1.taylor_near (X := real x) (by rw [← hA]; exact hi)
  rw [← hA] at T
  have a11 : A*A^11 ≤ (1/2^44)*A := by
    calc A*A^11 ≤ A*(1/16)^11 := by gcongr
      _ = _ := by ring
  have T : |real x*(sigmoid (real x) - taylor (real x))| ≤ 3/2^20*(1/2^44*A) := by
    rw [abs_mul, ← hA]
    calc A*|sigmoid (real x) - taylor (real x)| ≤ A*(3/2^20*A^11) := by gcongr
      _ = 3/2^20*(A*A^11) := by ring
      _ ≤ _ := by gcongr
  have whole : dv s + real (fmul t.lo 0x3e800000#32) + real K.hi + real K.lo - real x*taylor (real x) = dv K - B*G := by
    have : real x*taylor (real x) = real x/2 + real x*real x/4 + real x*real x*(real x*real x)*(-1/48 + real x*real x/480 -
      17*(real x*real x)^2/80640 + 31*(real x*real x)^3/1451520) := by unfold Sigmoid1.taylor; ring
    rw [this, sq, ← hB, ← hG, es, v2]
    unfold dv
    linarith
  -- The size of the function.
  have low : 0.47*A ≤ |real x*sigmoid (real x)| := by
    have TB : |real x*taylor (real x) - real x/2| ≤ 1/60*A := by
      have : real x*taylor (real x) - real x/2 = A*A/4 + B*G := by
        have : real x*taylor (real x) = real x/2 + real x*real x/4 + real x*real x*(real x*real x)*(-1/48 + real x*real x/480 -
          17*(real x*real x)^2/80640 + 31*(real x*real x)^3/1451520) := by unfold Sigmoid1.taylor; ring
        rw [this, sq, ← hB, ← hG]; ring
      rw [this]
      have a := abs_add_le (A*A/4) (B*G)
      have b : |B*G| ≤ B*0.0209 := by rw [abs_mul, abs_of_pos B0]; gcongr
      rw [abs_of_pos (by positivity : 0 < A*A/4)] at a
      norm_num [-abs_mul] at a b z1 cube ⊢; linarith
    have a := abs_add_le (real x*(sigmoid (real x) - taylor (real x))) (real x*taylor (real x) - real x/2)
    rw [show real x*(sigmoid (real x) - taylor (real x)) + (real x*taylor (real x) - real x/2) =
      real x*sigmoid (real x) - real x/2 by ring] at a
    have b := abs_near (x := real x/2) (y := real x*sigmoid (real x)) (le_of_eq_of_le (abs_sub_comm _ _) a)
    rw [abs_div, ← hA] at b
    norm_num [-abs_mul, -abs_nonneg] at b TB T ⊢; linarith
  have a := abs_add_le (V - (dv s + real (fmul t.lo 0x3e800000#32) + real K.hi + real K.lo)) (dv K - B*G)
  have b := abs_sub (V - (dv s + real (fmul t.lo 0x3e800000#32) + real K.hi + real K.lo) + (dv K - B*G))
    (real x*(sigmoid (real x) - taylor (real x)))
  rw [show V - (dv s + real (fmul t.lo 0x3e800000#32) + real K.hi + real K.lo) + (dv K - B*G) -
    real x*(sigmoid (real x) - taylor (real x)) = V - real x*sigmoid (real x) by rw [← whole]; ring] at b
  norm_num [-abs_mul, -abs_nonneg] at a b near near2 T low cube ⊢; linarith

/-! ### The outer ranges -/

/-- `|σ(X) - 1/2| < |X|/4`. -/
theorem sigmoid_half {X : ℝ} (h0 : X ≠ 0) (h : |X| ≤ 1/2^24) : 0 < (sigmoid X - 1/2)*X ∧ |sigmoid X - 1/2| < |X|/4 := by
  have y := abs_le.mp (sigmoid_side (h.trans (by norm_num)))
  have p : 0 < |X| := abs_pos.mpr h0
  have a3 : |X|^3 ≤ 1/2^48*|X| := by
    calc |X|^3 = |X|^2*|X| := by ring
      _ ≤ (1/2^24)^2*|X| := by gcongr
      _ = _ := by norm_num
  have a3' : 0 < |X|^3 := by positivity
  rcases lt_or_gt_of_ne h0 with n | n
  · have e : |X|^3 = -X^3 := by rw [abs_of_neg n]; ring
    rw [e] at a3 a3' y
    rw [abs_of_neg n] at a3
    norm_num at y a3 a3'
    have s : sigmoid X - 1/2 < 0 := by linarith [y.2]
    refine ⟨mul_pos_of_neg_of_neg s n, ?_⟩
    rw [abs_of_neg s, abs_of_neg n]; linarith [y.1]
  · rw [abs_of_pos n] at a3 a3' y
    norm_num at y a3 a3'
    have s : 0 < sigmoid X - 1/2 := by linarith [y.1]
    refine ⟨mul_pos s n, ?_⟩
    rw [abs_of_pos s, abs_of_pos n]; linarith [y.2]

theorem small_mag {x : W} (h : x.toNat % 2^31 < 0x33800000) : |real x| < 1/2^24 := by
  rw [Hypot1.abs_code, div_lt_iff₀ (by positivity)]
  have : value F.n (x.toNat % 2^31) < 2^125 := by
    rw [show 2^125 = value F.n 0x33800000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have : (value F.n (x.toNat % 2^31) : ℝ) < ((2^125 : ℕ) : ℝ) := by exact_mod_cast this
  refine this.trans_le ?_
  norm_num

/-- Half of a word that is not close to the subnormal range. -/
theorem small_mag_le {x : W} (h : x.toNat % 2^31 ≤ 0x33800000) : |real x| ≤ 1/2^24 := by
  rw [Hypot1.abs_code, div_le_iff₀ (by positivity)]
  have : value F.n (x.toNat % 2^31) ≤ value F.n 0x33800000 := value_le.mpr h
  rw [show value F.n 0x33800000 = 2^125 by decide +kernel] at this
  have : (value F.n (x.toNat % 2^31) : ℝ) ≤ ((2^125 : ℕ) : ℝ) := by exact_mod_cast this
  exact this.trans (le_of_eq (by norm_num))

theorem half_word {x : W} (h : 2^24 ≤ x.toNat % 2^31) (fx : finite x) :
    finite (fmul x 0x3f000000#32) ∧ real (fmul x 0x3f000000#32) = real x/2 := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have half : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have v := (val_code x).1
  have e : value F.n (x.toNat % 2^31) = 2*value F.n (x.toNat % 2^31 - 2^23) := by
    rw [value_fields (by omega), value_fields (c := x.toNat % 2^31 - 2^23) (by omega)]
    rw [show (x.toNat % 2^31 - 2^23) % 2^23 = x.toNat % 2^31 % 2^23 by omega,
      show x.toNat % 2^31 / 2^23 - 1 = ((x.toNat % 2^31 - 2^23)/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  rw [e] at v
  obtain ⟨y, hy, m⟩ : ∃ y : ℤ, val x = 2*y ∧ y.natAbs = value F.n (x.toNat % 2^31 - 2^23) :=
    ⟨val x/2, by omega, by omega⟩
  obtain ⟨f, r⟩ := mul_exact (y := y) fx half (by
    rw [hy, show val 0x3f000000#32 = 2^148 by decide +kernel]; ring)
    ⟨_, by rw [F_inf]; omega, m.symm⟩
  refine ⟨f, ?_⟩
  unfold real
  rw [show val (fmul x 0x3f000000#32) = y from r, hy]
  push_cast; ring

/-- **`2^-125 ≤ |x| < 2^-24`**: half of `x`, for a factor `S` near `1/2`. -/
theorem half_rounds_of {x : W} {S : ℝ} (h1 : 0x01000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x33800000)
    (hS : |S - 1/2| < 1/2^26) : Rounds (real x*S) (fmul x 0x3f000000#32) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  obtain ⟨f, e⟩ := half_word (x := x) (by omega) fx
  have p : 0 < |real x| := by
    rw [Hypot1.abs_code]
    have : 0 < value F.n (x.toNat % 2^31) := by
      have := value_le (i := 0x01000000) (j := x.toNat % 2^31) |>.mpr h1
      have : 0 < value F.n 0x01000000 := by decide +kernel
      omega
    positivity
  refine Hypot1.rounds_close f ?_
  rw [e, show real x*S - real x/2 = real x*(S - 1/2) by ring, abs_mul, abs_div, show |(2:ℝ)| = 2 by norm_num]
  calc |real x| *|S - 1/2| < |real x| *(1/2^26) := by gcongr
    _ = _ := by ring

theorem half_rounds {x : W} (h1 : 0x01000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x33800000) :
    Rounds (real x*sigmoid (real x)) (fmul x 0x3f000000#32) := by
  have hi := small_mag_le h2
  refine half_rounds_of h1 h2 ?_
  by_cases z : real x = 0
  · rw [z, sigmoid_zero]; norm_num
  · refine (sigmoid_half z hi).2.trans_le ?_
    calc |real x|/4 ≤ 1/2^24/4 := by gcongr
      _ = _ := by norm_num

/-- Half of the significand. A tie goes up for a positive `x`. -/
theorem halved_code (x : W) : (AsIf.Silu.halved x).toNat = x.toNat/2^31*2^31 +
    (x.toNat % 2^31 + (if x.toNat < 2^31 then 1 else 0))/2 := by
  have lt := x.isLt
  have odd : ((x &&& 0x7fffffff#32) &&& 1#32).toNat = x.toNat % 2 := by
    rw [and_low _ (k := 1) rfl, mag_eq]; omega
  have sgn : ((x &&& 0x80000000#32) == 0#32) = decide (x.toNat < 2^31) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, sign_eq, show (0#32 : W).toNat = 0 from rfl]
    omega
  have bit : ((x &&& 0x7fffffff#32) &&& 1#32 != 0#32) = decide (x.toNat % 2 = 1) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, odd, show (0#32 : W).toNat = 0 from rfl]
    omega
  have shift : ((x &&& 0x7fffffff#32) >>> 1).toNat = x.toNat % 2^31/2 := by
    rw [BitVec.toNat_ushiftRight, mag_eq, Nat.shiftRight_eq_div_pow, pow_one]
  have join {h : W} (k : h.toNat < 2^31) : ((x &&& 0x80000000#32) ||| h).toNat = x.toNat/2^31*2^31 + h.toNat := by
    rw [or_eq_add (k := 31) k (by rw [sign_eq]; omega), sign_eq]
  unfold AsIf.Silu.halved
  dsimp only
  rw [bit, sgn]
  have up : ((x &&& 0x7fffffff#32) >>> 1 + 1#32).toNat = x.toNat % 2^31/2 + 1 := by
    rw [BitVec.toNat_add, shift, show (1#32 : W).toNat = 1 from rfl]; omega
  by_cases c : x.toNat % 2 = 1 <;> by_cases d : x.toNat < 2^31
  · rw [decide_eq_true c, decide_eq_true d, ite_eq_left d, Bool.and_self, Bool.cond_true, join (by rw [up]; omega), up]; omega
  · rw [decide_eq_false d, ite_eq_right d, Bool.and_false, Bool.cond_false, join (by rw [shift]; omega), shift]; omega
  · rw [decide_eq_false c, ite_eq_left d, Bool.false_and, Bool.cond_false, join (by rw [shift]; omega), shift]; omega
  · rw [decide_eq_false c, ite_eq_right d, Bool.false_and, Bool.cond_false, join (by rw [shift]; omega), shift]; omega

theorem cut_low {i : ℕ} (h : i < 2^23) : cut i = (2*i+1)/2^150 := by
  unfold cut mid
  rw [value_low (by omega), value_low (by omega)]; push_cast; ring

/-- Numbers between the midpoints around a small word. -/
theorem nearest_low {v : ℝ} {y : W} (hy : y.toNat < 2^23 + 1) (lo : y.toNat = 0 ∨ (2*(y.toNat:ℝ) - 1)/2^150 < v)
    (hi : v < (2*(y.toNat:ℝ) + 1)/2^150) : Nearest v y := by
  rcases Nat.eq_zero_or_pos y.toNat with z | pos
  · have yz : y = 0#32 := BitVec.eq_of_toNat_eq (by rw [z]; rfl)
    rw [z] at hi
    rw [yz]; exact AsIfReal.nearest_zero (hi.le.trans (le_of_eq (by norm_num)))
  · refine AsIfReal.nearest_between (by omega) pos ?_ ?_
    · rw [cut_low (by omega), Nat.cast_sub pos]
      have := lo.resolve_left (by omega)
      push_cast
      rwa [show 2*((y.toNat:ℝ) - 1) + 1 = 2*(y.toNat:ℝ) - 1 by ring]
    · unfold cut mid
      rw [value_low (by omega), value_low (by omega)]; push_cast
      rwa [show (y.toNat:ℝ) + (y.toNat + 1) = 2*(y.toNat:ℝ) + 1 by ring]

/-- **`|x| < 2^-125`**, for a factor `S` next to `1/2`, on the side that the sign of `x` gives. -/
theorem halved_rounds_of {x : W} {S : ℝ} (h0 : 0 < x.toNat % 2^31) (h : x.toNat % 2^31 < 0x01000000)
    (s1 : 0 < (S - 1/2)*real x) (s2 : |S - 1/2| < |real x|) : Rounds (real x*S) (AsIf.Silu.halved x) := by
  have lt := x.isLt
  have T : (0:ℝ) < 2^149 := by positivity
  have hi := small_mag (x := x) (by omega)
  have code := Hypot1.abs_code x
  rw [value_low h] at code
  obtain ⟨c, hc⟩ : ∃ c, c = x.toNat % 2^31 := ⟨_, rfl⟩
  rw [← hc] at code h0 h
  have c0 : (1:ℝ) ≤ c := by exact_mod_cast h0
  have c1 : (c:ℝ) ≤ 2^24 := by exact_mod_cast h.le
  have p : 0 < |real x| := by rw [code]; positivity
  -- The distance of the value from half of `x` is below a quarter of a unit.
  have small : |real x*(S - 1/2)| < 1/2^152 := by
    rw [abs_mul]
    calc |real x| *|S - 1/2| < |real x| *|real x| := by gcongr
      _ = (c:ℝ)*c/2^298 := by rw [code]; ring
      _ ≤ 2^24*2^24/2^298 := by gcongr
      _ ≤ _ := by norm_num
  have split : real x*S = real x/2 + real x*(S - 1/2) := by ring
  rw [mul_comm] at s1
  have b := abs_lt.mp small
  have R := halved_code x
  rw [← hc] at R
  generalize AsIf.Silu.halved x = y at *
  generalize real x*(S - 1/2) = E at *
  rw [split]
  have sg := val_signed x
  have rc : real x = (val x : ℝ)/2^149 := rfl
  rw [← hc, value_low h] at sg
  by_cases neg : x.toNat < 2^31
  · rw [ite_eq_right (by omega)] at sg
    rw [sg] at rc
    push_cast at rc
    rw [ite_eq_left neg, show x.toNat/2^31 = 0 by omega, Nat.zero_mul, Nat.zero_add] at R
    have r1 : 2*(y.toNat:ℝ) ≤ c + 1 := by exact_mod_cast (by omega : 2*y.toNat ≤ c + 1)
    have r2 : (c:ℝ) ≤ 2*y.toNat := by exact_mod_cast (by omega : c ≤ 2*y.toNat)
    have half : real x/2 = c/2^150 := by rw [rc]; norm_num; ring
    rw [half]
    refine .inl ⟨by positivity, nearest_low (by omega) (.inr ?_) ?_⟩
    · have : (2*(y.toNat:ℝ) - 1)/2^150 ≤ c/2^150 := by gcongr; linarith
      linarith
    · have : ((c:ℝ) + 1)/2^150 ≤ (2*(y.toNat:ℝ) + 1)/2^150 := by gcongr
      rw [add_div] at this
      norm_num at this b ⊢; linarith [b.2]
  · rw [ite_eq_left (by omega)] at sg
    rw [sg] at rc
    push_cast at rc
    rw [ite_eq_right neg, show x.toNat/2^31 = 1 by omega, Nat.one_mul, Nat.add_zero] at R
    have half : real x/2 = -(c/2^150) := by rw [rc]; norm_num; ring
    have m : (y &&& 0x7fffffff#32).toNat = c/2 := by rw [mag_eq]; omega
    rw [half]
    have low : 1/2^150 ≤ (c:ℝ)/2^150 := by gcongr
    refine .inr ⟨by norm_num at low b ⊢; linarith [b.2], by omega, ?_⟩
    have r1 : 2*((c/2 : ℕ):ℝ) ≤ c := by exact_mod_cast (by omega : 2*(c/2) ≤ c)
    have r2 : (c:ℝ) ≤ 2*(c/2 : ℕ) + 1 := by exact_mod_cast (by omega : c ≤ 2*(c/2) + 1)
    refine nearest_low (by omega) (.inr ?_) ?_
    · rw [m]
      have : (2*((c/2 : ℕ):ℝ) - 1)/2^150 ≤ (c - 1)/2^150 := by gcongr
      rw [sub_div (c:ℝ)] at this
      norm_num at this b ⊢; linarith [b.2]
    · rw [m]
      have : (c:ℝ)/2^150 ≤ (2*((c/2 : ℕ):ℝ) + 1)/2^150 := by gcongr
      linarith

theorem halved_rounds {x : W} (h0 : 0 < x.toNat % 2^31) (h : x.toNat % 2^31 < 0x01000000) :
    Rounds (real x*sigmoid (real x)) (AsIf.Silu.halved x) := by
  have hi := small_mag (x := x) (by omega)
  have p : 0 < |real x| := by
    rw [Hypot1.abs_code, value_low h]
    have : (0:ℝ) < (x.toNat % 2^31 : ℕ) := by exact_mod_cast h0
    positivity
  obtain ⟨s1, s2⟩ := sigmoid_half (abs_pos.mp p) hi.le
  exact halved_rounds_of h0 h s1 (s2.trans (by linarith))

/-- **`x ≥ 17.5`**: the result is `x`. -/
theorem high_rounds {x : W} (fx : finite x) (h : 17.5 ≤ real x) : Rounds (real x*sigmoid (real x)) x := by
  have l := ln2_bounds
  have E := exp_pos (-real x)
  have e : exp (-real x) < 1/2^25 := by
    have : (1:ℝ)/2^25 = exp (-(log 2*(25:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_lt_exp.mpr; push_cast; linarith [l.2]
  have p : 0 < real x := by linarith
  refine Hypot1.rounds_close fx ?_
  have D : 0 < 1 + exp (-real x) := by linarith
  rw [show real x*sigmoid (real x) - real x = -(real x*(exp (-real x)/(1 + exp (-real x)))) by
    rw [sigmoid_def]; field_simp; ring, abs_neg, abs_mul, abs_of_pos p, abs_of_pos (by positivity), mul_comm]
  refine mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ e) p
  rw [div_le_iff₀ D]
  have : 0 ≤ exp (-real x)*exp (-real x) := by positivity
  linarith

/-- **`x ≤ -111`**: the result is `-0`. -/
theorem low_rounds {X : ℝ} (h : X ≤ -111) : Rounds (X*sigmoid X) 0x80000000#32 := by
  have l := ln2_bounds
  have p := sigmoid_pos X
  refine .inr ⟨mul_neg_of_neg_of_pos (by linarith) p, by decide, ?_⟩
  rw [show (0x80000000#32 : W) &&& 0x7fffffff#32 = 0#32 by decide]
  refine AsIfReal.nearest_zero ?_
  have s : sigmoid X ≤ exp X := by
    rw [sigmoid_def, exp_neg, inv_le_comm₀ (by positivity) (exp_pos X)]
    linarith [inv_pos.mpr (exp_pos X)]
  have a := add_one_le_exp (-X/111 - 1)
  have b : exp (-X/111 - 1)*exp X ≤ exp (-111) := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have c : 111*exp (-111) ≤ 1/2^150 := by
    have e7 : (111:ℝ) ≤ exp (log 2*(7:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]; norm_num
    have : (1:ℝ)/2^150 = exp (-(log 2*(150:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]
    calc 111*exp (-111) ≤ exp (log 2*(7:ℕ))*exp (-111) := by gcongr
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  calc -(X*sigmoid X) = -X*sigmoid X := by ring
    _ ≤ -X*exp X := by gcongr; linarith
    _ = 111*((-X/111 - 1 + 1)*exp X) := by ring
    _ ≤ 111*(exp (-X/111 - 1)*exp X) := by gcongr
    _ ≤ 111*exp (-111) := by gcongr
    _ ≤ _ := c

/-! ### Ordinary inputs -/

theorem runF_sound {g : ℕ} {neg : Bool} {x : W} {f : ℕ → Bool} (h : AsIf.Silu.runF g neg x f = true) :
    AsIf.Silu.signed neg f (cond (Nat.ble 28 g) (AsIf.Silu.small x) (outcome x x)) = true := by
  unfold AsIf.Silu.runF at h
  cases c : Nat.ble 28 g
  · rw [c, cond_f] at h; rw [cond_f]
    exact outcomeF_sound h
  · rw [c, cond_t, AsIf.Silu.smallF_eq] at h; rwa [cond_t]

/-- **`2^-24 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x33800000 ≤ x.toNat % 2^31) (top : real x < 17.5)
    (low : -111 < real x) (soft : x ∉ AsIf.Silu.hardWords) (apart : x ≠ 0xb3800000#32) : Rounds (real x*sigmoid (real x))
      (cond (Nat.ble 28 (150 - x.toNat % 2^31/2^23)) (AsIf.Silu.small x) (outcome x x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have h2 : x.toNat % 2^31 < 0x42de0000 := by
    by_contra m
    have a : value F.n 0x42de0000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42de0000 = 111*2^149 by decide +kernel] at a
    have : 111 ≤ |real x| := by
      rw [Hypot1.abs_code, le_div_iff₀ T]; exact_mod_cast a
    rcases abs_cases (real x) with c | c <;> linarith [c.1]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have sr := Expm1.sign_word hX
  have hi : |real x| ≤ 111 := by rw [abs_le]; constructor <;> linarith
  rw [← hg]
  have g47 : g ≤ 47 := by omega
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.Silu.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound AsIf.Silu.spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have : x.toNat % 2^31 < 0x418c0000 := by
        by_contra m
        have a : value F.n 0x418c0000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
        rw [show value F.n 0x418c0000 = 35*2^148 by decide +kernel] at a
        have : 17.5 ≤ |real x| := by
          rw [Hypot1.abs_code, le_div_iff₀ T]
          have : ((35*2^148 : ℕ) : ℝ) ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast a
          refine le_trans ?_ this
          norm_num
        have : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
        rw [abs_of_nonneg this] at *; linarith
      exact coverOk_sound AsIf.Silu.spans_cover.1 h1 this hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.Silu.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Silu.spans_fit r mem
  simp only [AsIf.Silu.spanFits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at fit
  obtain ⟨⟨⟨sound, g17⟩, hrel⟩, sides⟩ := fit
  subst rg
  have neg : r.lo < 0 ↔ real x < 0 := by
    rw [sr]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  have same : decide (r.lo < 0) = decide (real x < 0) := decide_eq_decide.mpr neg
  rw [same] at swept points hrel
  have mag : cond (decide (real x < 0)) (-real x) (real x) = |real x| := by
    by_cases c : real x < 0
    · rw [decide_eq_true c, Bool.cond_true, abs_of_neg c]
    · rw [decide_eq_false c, Bool.cond_false, abs_of_nonneg (not_lt.mp c)]
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) Z1
  have S0 := sigmoid_pos (real x)
  have pos : 0 < |real x| *sigmoid (real x) := by positivity
  have size : |real x*sigmoid (real x)| = |real x| *sigmoid (real x) := by rw [abs_mul, abs_of_pos S0]
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => (List.mem_cons.mp (List.contains_iff_mem.mp c)).elim apart soft)
    refine rounds_signed (G := fun X => X*sigmoid X) (silu_makes _ 1 12) (runF_sound ok) hX trivial ?_ ?_
    · cases decide (real x < 0) <;> simp
    · rwa [mag]
  obtain ⟨-, far⟩ := span_far (silu_makes _ r.n r.n) sound swept rlo rhi sk hX trivial
  rw [mag] at far
  have rel : (r.rel:ℝ)/2^80 < 1 := by
    simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    have : (r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
    rw [div_lt_one (by positivity)]
    exact this.trans_lt (by norm_num)
  have less : (r.rel:ℝ)/2^80*(|real x| *sigmoid (real x)) < |real x*sigmoid (real x)| := by
    rw [size]; exact mul_lt_of_lt_one_left pos rel
  cases c : Nat.ble 28 r.g
  · have lt : r.g < 28 := by
      by_contra m
      rw [Nat.ble_eq_true_of_le (by omega)] at c; exact absurd c (by decide)
    rw [cond_f]
    have lo : 1/2^4 ≤ |real x| := by
      refine le_trans ?_ Z1
      rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨V, N, near⟩ := outcome_value fx (le_trans (by norm_num) lo) hi top.le fx (le_trans (by norm_num) lo)
      (hi.trans (by norm_num)) id
    rw [size] at near
    refine rounds_of_far N (near.trans ?_) less (fun i => by rw [size]; exact far i)
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    rw [AsIf.Silu.need, c, cond_f] at hrel
    rw [hrel, div_le_div_iff₀ (by positivity) (by positivity)]
    refine scale_le ?_
    have cases : r.g = 17 ∨ r.g = 18 ∨ r.g = 19 ∨ r.g = 20 ∨ r.g = 21 ∨ r.g = 22 ∨ r.g = 23 ∨ r.g = 24 ∨ r.g = 25 ∨
      r.g = 26 ∨ r.g = 27 := by omega
    by_cases m : real x < 0
    · rw [ite_eq_left m, decide_eq_true m]
      rcases cases with c | c | c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 ⊢ <;>
        norm_num [AsIf.Silu.rates, -abs_nonneg] at Z2 hi ⊢ <;> linarith
    · have a : |real x| ≤ 17.5 := by rw [abs_of_nonneg (not_lt.mp m)]; exact top.le
      rw [ite_eq_right m, decide_eq_false m]
      have g19 : 19 ≤ r.g := by
        by_contra m
        have : (2:ℝ)^23/2^18 ≤ 2^23/2^r.g := by gcongr <;> [norm_num; omega]
        have := this.trans Z1
        norm_num [-abs_nonneg] at this a; linarith
      rcases cases with c | c | c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 g19 ⊢ <;>
        first | (exfalso; omega) | (norm_num [AsIf.Silu.rates, -abs_nonneg] at Z2 a ⊢; linarith)
  · have ge : 28 ≤ r.g := Nat.le_of_ble_eq_true c
    rw [cond_t]
    have h16 : |real x| ≤ 1/16 := by
      refine Z2.trans ?_
      rw [div_le_iff₀ G]
      calc (2:ℝ)^24 = 1/16*2^28 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    have lo : 1/2^24 ≤ |real x| := by
      refine le_trans ?_ Z1
      rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨V, N, near⟩ := small_value fx lo h16
    rw [size] at near
    refine rounds_of_far N (near.trans ?_) less (fun i => by rw [size]; exact far i)
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    rw [AsIf.Silu.need, c, cond_t] at hrel
    rw [hrel]
    push_cast
    norm_num

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Silu.hardWords) : Rounds (real x*sigmoid (real x)) (as_if_siluf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Silu.entries_ok x h
  unfold AsIf.Silu.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  have hX := word_real ok.1.2 ok.1.1
  have sr := Expm1.sign_word hX
  have x0 : 0 < cond (decide (s < 0)) (-real x) (real x) := by
    have s0 : s ≠ 0 := by
      have : 0 < m := Nat.add_pos_left (by decide) _
      change cond _ _ _ ≠ 0
      cases Nat.ble (2^31) x.toNat <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    by_cases c : s < 0
    · rw [decide_eq_true c, Bool.cond_true]; linarith [sr.mpr c]
    · rw [decide_eq_false c, Bool.cond_false]
      have : 0 ≤ real x := by by_contra n; exact c (sr.mp (not_le.mp n))
      refine lt_of_le_of_ne this ?_
      intro z
      rw [← z, zero_mul] at hX
      exact s0 (by exact_mod_cast hX.symm)
  refine rounds_signed (G := fun X => X*sigmoid X) (silu_makes _ 1 12) ok.2 hX trivial ?_ ?_
  · cases decide (s < 0) <;> simp
  · have := sigmoid_pos (real x)
    positivity

theorem ends_real : finite 0x418c0000#32 ∧ real 0x418c0000#32 = 17.5 ∧ finite (fneg 0x42de0000#32) ∧
    real (fneg 0x42de0000#32) = -111 :=
  ⟨by unfold finite; decide, (real_const (q := 35/2) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -111) (by decide +kernel)).trans (by norm_num)⟩

end AsIfReal.Silu

namespace AsIfReal
open AsIf AsIf.Silu AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Silu
open AsIf.Sigmoid1 (mag_below)

set_option maxRecDepth 10000

/-- **`as_if_siluf_cr` is correctly rounded.** For every finite input other than a zero, subnormals included, the
result is the binary32 number nearest to `x/(1 + e^-x)`, ties to even, with the sign of the exact value and with gradual
underflow. A zero gives itself, with its sign. -/
theorem siluf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_siluf_cr x = x) ∨ Rounds (real x/(1 + exp (-real x))) (as_if_siluf_cr x) := by
  have f := AsIf.Exp.fields fx
  obtain ⟨f1, r1, f2, r2⟩ := AsIfReal.Silu.ends_real
  by_cases zero : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, by rw [unfolded, AsIf.Silu.of_zero zero]⟩
    have c := (val_code x).1
    rw [zero, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  rw [show real x/(1 + exp (-real x)) = real x*sigmoid (real x) by rw [sigmoid_def, div_eq_mul_inv]]
  by_cases hard : x ∈ AsIf.Silu.hardWords
  · exact AsIfReal.Silu.hard_rounds hard
  by_cases apart : x = 0xb3800000#32
  · -- The value is next to the midpoint below `-2^-25`.
    have r := AsIfReal.Silu.half_rounds (x := x) (by rw [apart]; decide) (by rw [apart]; decide)
    rwa [show fmul x 0x3f000000#32 = as_if_siluf_cr x by rw [apart]; decide +kernel] at r
  rw [unfolded, of_number (by omega) zero]
  by_cases hi : 17.5 ≤ real x
  · rw [Sigmoid1.fle_real f1 fx, r1, decide_eq_true hi, cond_t]; exact AsIfReal.Silu.high_rounds fx hi
  have hi' : fle 0x418c0000#32 x = false := by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_false hi
  by_cases lo : real x ≤ -111
  · rw [hi', cond_f, Sigmoid1.fle_real fx f2, r2, decide_eq_true lo, cond_t]; exact AsIfReal.Silu.low_rounds lo
  have lo' : fle x (fneg 0x42de0000#32) = false := by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_false lo
  by_cases sub : x.toNat % 2^31 < 0x01000000
  · rw [hi', cond_f, lo', cond_f, mag_below, decide_eq_true (by exact sub), cond_t]
    exact halved_rounds (by omega) sub
  by_cases half : x.toNat % 2^31 < 0x33800000
  · rw [hi', cond_f, lo', cond_f, mag_below, decide_eq_false (by exact sub), cond_f, mag_below, decide_eq_true (by exact half),
      cond_t]
    exact AsIfReal.Silu.half_rounds (by omega) half.le
  have r := AsIfReal.Silu.ordinary_rounds fx (by omega) (not_le.mp hi) (not_le.mp lo) hard apart
  by_cases sm : x.toNat % 2^31 < 0x3d800000
  · rw [hi', cond_f, lo', cond_f, mag_below, decide_eq_false (by exact sub), cond_f, mag_below, decide_eq_false (by exact half),
      cond_f, mag_below, decide_eq_true (by exact sm), cond_t]
    rwa [Nat.ble_eq_true_of_le (by omega), cond_t] at r
  · rw [← of_number (by omega) zero, AsIf.Silu.ordinary hi' lo' (by omega) (by omega) hard]
    rwa [show Nat.ble 28 (150 - x.toNat % 2^31/2^23) = false by
      rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f] at r

/-- The remaining inputs: `+inf` gives itself, `-inf` gives `-0`, and a NaN gives a NaN. -/
theorem siluf_special : as_if_siluf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_siluf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_siluf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.Silu.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
