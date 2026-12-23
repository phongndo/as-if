import AsIfReal.BesselICells
import AsIfReal.Asin
import AsIfReal.Atanpi

/-!
The arithmetic of the C code for large arguments, for any factor `P` near `T = √(2πx)*e^(-x)*y`:
`P*√(2/π)/√(x/4^k)*e^x`, scaled by a power of two and rounded once. The general lemmas on pairs come first.
-/

namespace AsIfReal.BesselI
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselI Softsign AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Relative errors -/

theorem rel_mul {a A b B u v : ℝ} (ha : |a - A| ≤ u*A) (hb : |b - B| ≤ v*B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (u0 : 0 ≤ u) :
    |a*b - A*B| ≤ (u + v + u*v)*(A*B) := by
  have h1 : |(a-A)*b| ≤ u*A*((1+v)*B) := by
    rw [abs_mul]
    refine mul_le_mul ha ?_ (abs_nonneg _) (by positivity)
    have := abs_add_le (b-B) B
    rw [sub_add_cancel, abs_of_nonneg B0] at this
    linarith
  have h2 : |A*(b-B)| ≤ A*(v*B) := by rw [abs_mul, abs_of_nonneg A0]; gcongr
  have := abs_add_le ((a-A)*b) (A*(b-B))
  rw [show (a-A)*b + A*(b-B) = a*b - A*B by ring] at this
  linarith

theorem rel_add {p q r u w : ℝ} (h : |p - q| ≤ u*q) (h' : |r - p| ≤ w*q) : |r - q| ≤ (u+w)*q := by
  have := abs_sub_le r p q
  linarith

theorem rat_le {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := Rat.cast_le.mpr h

/-! ### Pairs of words -/

theorem fit_mono {A B : ℝ} {r : DF} (h : Fit A r) (le : A ≤ B) : Fit B r :=
  ⟨h.hi, h.lo, h.big.trans le, h.small.trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩

theorem fit_ok {r : DF} (o : Ok r) : Fit |real r.hi| r :=
  ⟨o.hi, o.lo, le_rfl, o.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

theorem fit_dv {A : ℝ} {r : DF} (h : Fit A r) : |dv r| ≤ (1+1/2^23)*A := by
  have a := h.big
  have b := h.small
  have t : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
  have : 0 ≤ A := (abs_nonneg _).trans a
  norm_num [-abs_nonneg] at *; linarith

theorem real_of_val {w : BitVec 32} {z : ℤ} (h : val w = z*2^149) : real w = z := by
  unfold real; rw [h, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp

theorem ok_word {a : BitVec 32} (fa : finite a) : Ok ⟨a, 0x00000000#32⟩ ∧ dv ⟨a, 0x00000000#32⟩ = real a := by
  have z : real 0x00000000#32 = 0 := by have := real_of_val (w := 0x00000000#32) (z := 0) (by decide +kernel); simpa using this
  refine ⟨⟨fa, show finite 0x00000000#32 by unfold finite; decide +kernel, ?_⟩, ?_⟩
  · change |real 0x00000000#32| ≤ _; rw [z, abs_zero]; positivity
  · change real a + real 0x00000000#32 = _; rw [z, add_zero]

/-- `join_parts` for a second part of up to `2^-20` of the first. -/
theorem join_wide {p l : BitVec 32} {X Y : ℝ} (fp : finite p) (fl : finite l) (hp : |real p| ≤ (1+1/2^20)*X)
    (hl : |real l| ≤ Y) (Y1 : Y ≤ 1/2^20*X) (X1 : X ≤ 2^62) (X0 : 0 ≤ X) :
    Fit (X*(1+1/2^18)) (asif_df_fast2sum p l) ∧
      (dv (asif_df_fast2sum p l) = real p + real l ∨ (|real p| ≤ |real l| ∧
        |dv (asif_df_fast2sum p l) - (real p + real l)| ≤ (1/2^24+1/2^43) * |real l|)) := by
  have t := abs_add_le (real p) (real l)
  have l0 := abs_nonneg (real l)
  rcases le_total |real l| |real p| with ord | ord
  · obtain ⟨o, e⟩ := fast_real fp fl (by crunch) ord
    refine ⟨Fit.of_ok (B := (1+1/2^19)*X) o ?_ ?_ (by positivity), .inl e⟩
    · rw [e]; crunch
    · crunch
  · obtain ⟨f1, f2, e, h, k⟩ := fast_any fp fl (by crunch)
    refine ⟨⟨f1, f2, ?_, ?_⟩, .inr ⟨ord, ?_⟩⟩ <;> crunch

/-- `asif_df_add_f`. `C` bounds the sum, which may cancel. -/
theorem addf_fit {r : DF} {q : BitVec 32} {A C E : ℝ} (o : Ok r) (hA : |real r.hi| ≤ A) (fq : finite q)
    (hC : |dv r + real q| ≤ C) (C0 : 1/2^20 ≤ C) (C1 : C ≤ 2^40) (AC : A ≤ 8*C) (h1 : C + A ≤ E) (h2 : 2 * |real q| ≤ E) :
    Fit (C*(1+1/2^18)) (asif_df_add_f r q) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ (1+1/2^7)/2^48*E := by
  have s := o.small
  have r0 := abs_nonneg (real r.hi)
  have qa : |real q| ≤ C + (1+1/2^24)*A := by
    have t := abs_sub (dv r + real q) (dv r)
    rw [add_sub_cancel_left] at t
    have t2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨oS, eS⟩ := two_real o.hi fq (by norm_num [-abs_nonneg] at *; linarith)
  have p := parts_of oS
  have qS := oS.small
  have dS : dv (asif_df_2sum r.hi q) = real (asif_df_2sum r.hi q).hi + real (asif_df_2sum r.hi q).lo := rfl
  have aS : |dv (asif_df_2sum r.hi q)| ≤ C + 1/2^24*A := by
    have t := abs_sub (dv r + real q) (real r.lo)
    rw [show dv r + real q - real r.lo = real r.hi + real q by unfold dv; ring, ← eS] at t
    norm_num [-abs_nonneg] at *; linarith
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have tl := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨fl, el⟩ := add_real oS.lo o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have nl := abs_near el
  generalize fadd S.lo r.lo = l at *
  have S0 := abs_nonneg (real S.hi)
  have ll : |real l| ≤ (1+1/2^8)/2^24*(C+A) := by norm_num [-abs_nonneg] at *; linarith
  have A0 : 0 ≤ A := r0.trans hA
  obtain ⟨F, c⟩ := join_wide (X := C) (Y := (1+1/2^8)/2^24*(C+A)) oS.hi fl
    (by norm_num [-abs_nonneg] at *; linarith) ll (by norm_num [-abs_nonneg] at *; linarith)
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  refine ⟨F, ?_⟩
  have e0 : dv r + real q = real S.hi + (real S.lo + real r.lo) := by
    have : dv r + real q = dv S + real r.lo := by rw [eS]; unfold dv; ring
    rw [this, dS]; ring
  rw [e0]
  rcases c with c | ⟨c, d⟩
  · rw [c, show real S.hi + real l - (real S.hi + (real S.lo + real r.lo)) = real l - (real S.lo + real r.lo) by ring]
    norm_num [-abs_nonneg] at *; linarith
  · have t := abs_add_le (dv (asif_df_fast2sum S.hi l) - (real S.hi + real l)) (real l - (real S.lo + real r.lo))
    rw [show dv (asif_df_fast2sum S.hi l) - (real S.hi + real l) + (real l - (real S.lo + real r.lo)) =
      dv (asif_df_fast2sum S.hi l) - (real S.hi + (real S.lo + real r.lo)) by ring] at t
    have k : |real r.hi| ≤ |real q| + (1+1/2^20) * |real l| := by
      have t3 := abs_sub (dv S) (real q)
      rw [eS, add_sub_cancel_right] at t3
      have t4 : |real r.hi + real q| ≤ |real S.hi| + |real S.lo| := by rw [← eS]; exact abs_add_le _ _
      norm_num [-abs_nonneg] at *; linarith
    have l0 := abs_nonneg (real l)
    clear ll p aS qa hC hA dS eS e0
    norm_num [-abs_nonneg] at *; linarith

/-- The product of two pairs is normalized if its leading part is not small against the bounds. -/
theorem mul_pair {r s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (lo : 1/2^60 ≤ A*B) (hi : A*B ≤ 2^60)
    (big : A*B ≤ 1024 * |real r.hi*real s.hi|) : ∃ x, Pair x (asif_df_mul r s) := by
  have M := mul_le_abs h.big g.big
  have N1 := mul_le_abs h.small g.big
  have N2 := mul_le_abs h.big g.small
  rw [show (1+1/2^9)/2^24*A*B = (1+1/2^9)/2^24*(A*B) by ring] at N1
  rw [show A*((1+1/2^9)/2^24*B) = (1+1/2^9)/2^24*(A*B) by ring] at N2
  have m0 := abs_nonneg (real r.hi*real s.hi)
  obtain ⟨f1, f2, s0, p1, p2⟩ := prod_real h.hi g.hi (M.trans (by crunch))
  have t := abs_add_le (real r.lo*real s.hi) (real (asif_df_2prod r.hi s.hi).lo)
  obtain ⟨f3, e3⟩ := fma_real h.lo g.hi f2 (by crunch)
  have n3 := abs_near e3
  have n1 := abs_near p1
  have back := abs_near (x := real r.hi*real s.hi) (y := real (asif_df_2prod r.hi s.hi).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) p1)
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  generalize fmaf r.lo s.hi P.lo = k at *
  have t' := abs_add_le (real r.hi*real s.lo) (real k)
  have kk : |real k| ≤ (2+1/2^8)/2^24*(A*B) := by
    generalize A*B = X at *; clear back; crunch
  obtain ⟨f4, e4⟩ := fma_real h.hi g.lo f3 (by generalize A*B = X at *; crunch)
  have n4 := abs_near e4
  generalize fmaf r.hi s.lo k = l at *
  have t2 := abs_add_le (real P.hi) (real l)
  generalize real r.hi*real s.hi = m at *
  generalize real r.lo*real s.hi = n at *
  generalize real r.hi*real s.lo = o at *
  generalize A*B = X at *
  have ll : |real l| ≤ (3+1/2^7)/2^24*X := by clear back; crunch
  clear n3 n4 e3 e4 kk t t' N1 N2 p1 p2 s0
  exact ⟨_, fast_pair f1 f4 (by crunch) (by crunch)⟩

/-- The same product relative to its value. -/
theorem mul_rel {r s : DF} (o : Ok r) (o' : Ok s) (lo : 1/2^40 ≤ dv r*dv s) (hi : dv r*dv s ≤ 2^40) :
    Ok (asif_df_mul r s) ∧ |dv (asif_df_mul r s) - dv r*dv s| ≤ (6+1/2^10)/2^48*(dv r*dv s) := by
  obtain ⟨p1, p2, -⟩ := Rsqrt1p.ok_parts o
  obtain ⟨q1, q2, -⟩ := Rsqrt1p.ok_parts o'
  have pos : 0 < dv r*dv s := lt_of_lt_of_le (by positivity) lo
  have e : |dv r| * |dv s| = dv r*dv s := by rw [← abs_mul, abs_of_pos pos]
  have up : |real r.hi*real s.hi| ≤ (1+1/2^21)*(dv r*dv s) := by
    rw [abs_mul, ← e]
    calc |real r.hi| * |real s.hi| ≤ ((1+1/2^23) * |dv r|)*((1+1/2^23) * |dv s|) := by gcongr
      _ = (1+1/2^23)^2*(|dv r| * |dv s|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have dn : (1-1/2^21)*(dv r*dv s) ≤ |real r.hi*real s.hi| := by
    rw [abs_mul, ← e]
    calc (1-1/2^21)*(|dv r| * |dv s|) ≤ (1-1/2^23)^2*(|dv r| * |dv s|) := by gcongr; norm_num
      _ = ((1-1/2^23) * |dv r|)*((1-1/2^23) * |dv s|) := by ring
      _ ≤ _ := by gcongr
  have sl {t : DF} (o : Ok t) : |real t.lo| ≤ 1/2^24*(1+1/2^20) * |real t.hi| :=
    o.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  obtain ⟨ok, h⟩ := Hypot1.df_mul_real o.hi o.lo o'.hi o'.lo (sl o) (sl o') (by norm_num [-abs_mul] at *; linarith)
    (by norm_num [-abs_mul] at *; linarith)
  refine ⟨ok, h.trans ?_⟩
  norm_num [-abs_mul] at *; linarith

/-! ### `1/√x` -/

/-- The start `s` of `asif_bessel_inv_sqrt_norm` is `X*(1+a)` for `X = 1/√x`. -/
theorem inv_sqrt_start {x : BitVec 32} (fx : finite x) (x1 : 1 ≤ real x) (x4 : real x ≤ 4) :
    ∃ X a, X = 1/√(real x) ∧ 1/2 ≤ X ∧ X ≤ 1 ∧ finite (fdiv 0x3f800000#32 (sqrtf x)) ∧
      real (fdiv 0x3f800000#32 (sqrtf x)) = X*(1+a) ∧ |a| ≤ 1.001/2^23 ∧ |(1+a)^2 - 1| ≤ 1.0002/2^22 ∧ X^2*real x = 1 := by
  obtain ⟨fo, one⟩ := Hypot1.real_one
  obtain ⟨X, hX⟩ : ∃ X, X = 1/√(real x) := ⟨_, rfl⟩
  have x0 : 0 < real x := by linarith
  have q0 : 0 < √(real x) := sqrt_pos.mpr x0
  have X0 : 0 < X := by rw [hX]; positivity
  have sq : X^2*real x = 1 := by rw [hX, div_pow, one_pow, sq_sqrt x0.le]; field_simp
  have Xl : 1/2 ≤ X := by nlinarith
  have Xh : X ≤ 1 := by nlinarith
  obtain ⟨fr, r0, hr⟩ := Hypot1.sqrt_real fx x0
  generalize sqrtf x = r at *
  have hr' := abs_le.mp hr
  have r2l : (0.99:ℝ) ≤ real r*real r := by norm_num at *; linarith
  have r2h : real r*real r ≤ 4.1 := by norm_num at *; linarith
  have rl : 1/2 ≤ real r := by nlinarith
  have rh : real r ≤ 2.1 := by nlinarith
  obtain ⟨fs, hs⟩ := quotient fo fr rl (by linarith [show (2.1:ℝ) ≤ 2^30 by norm_num]) (by rw [one]; norm_num)
  rw [one] at hs
  generalize fdiv 0x3f800000#32 r = s at *
  -- `s = X*(1+a)`
  obtain ⟨c, hc⟩ : ∃ c, c = real r*real s := ⟨_, rfl⟩
  rw [← hc] at hs
  have hc1 : |c - 1| ≤ 1.0001/2^24 := by
    have := abs_near hs
    rw [abs_one] at this
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨c1, c2⟩ := abs_le.mp hc1
  have s0 : 0 < real s := by
    have : 0 < real r*real s := by rw [← hc]; norm_num at *; linarith
    exact pos_of_mul_pos_right this r0.le
  have E : |real s^2*real x - 1| ≤ 1.0002/2^22 := by
    have e : (real s^2*real x - 1)*(real r*real r) = c^2*(real x - real r*real r) + (c^2-1)*(real r*real r) := by rw [hc]; ring
    have R0 : 0 < real r*real r := by linarith
    have b1 : |c^2| ≤ 1.0001 := by rw [abs_of_nonneg (sq_nonneg c)]; norm_num at *; nlinarith
    have b2 : |c^2-1| ≤ 2.0003/2^24 := by rw [abs_le]; constructor <;> norm_num at * <;> nlinarith
    have : |(real s^2*real x - 1)*(real r*real r)| ≤ 1.0002/2^22*(real r*real r) := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (c^2-1), abs_of_pos R0]
      have h1 : |c^2| * |real x - real r*real r| ≤ 1.0001*(1/2^23*(real r*real r)) := by gcongr
      have h2 : |c^2-1| * (real r*real r) ≤ 2.0003/2^24*(real r*real r) := by gcongr
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
    rw [abs_mul, abs_of_pos R0] at this
    exact le_of_mul_le_mul_right this R0
  obtain ⟨a, ha⟩ : ∃ a, a = real s/X - 1 := ⟨_, rfl⟩
  have sX : real s = X*(1+a) := by rw [ha]; field_simp; ring
  have Ea : real s^2*real x = (1+a)^2 := by rw [sX]; linear_combination (1+a)^2*sq
  have a1 : -1 < a := by rw [ha]; linarith [show 0 < real s/X by positivity]
  rw [Ea] at E
  obtain ⟨E1, E2⟩ := abs_le.mp E
  have ab : |a| ≤ 1.001/2^23 := by
    have c1 : a ≤ 1/2^20 := by norm_num at *; nlinarith
    have c2 : -(1/2^20) ≤ a := by norm_num at *; nlinarith
    rw [abs_le]; constructor <;> norm_num at * <;> nlinarith
  exact ⟨X, a, hX, Xl, Xh, fs, sX, ab, E, sq⟩

set_option maxHeartbeats 1000000 in
/-- `asif_bessel_inv_sqrt_norm` for arguments from 1 to 4. -/
theorem inv_sqrt_real {x : BitVec 32} (fx : finite x) (x1 : 1 ≤ real x) (x4 : real x ≤ 4) :
    Ok (asif_bessel_inv_sqrt_norm x) ∧ |dv (asif_bessel_inv_sqrt_norm x) - 1/√(real x)| ≤ 10.6/2^48*(1/√(real x)) := by
  obtain ⟨X, a, hX, Xl, Xh, fs, sX, ab, E, sq⟩ := inv_sqrt_start fx x1 x4
  have x0 : 0 < real x := by linarith
  have X0 : 0 < X := by linarith
  rw [← hX]
  unfold asif_bessel_inv_sqrt_norm
  dsimp only
  generalize fdiv 0x3f800000#32 (sqrtf x) = s at *
  have Ea : real s^2*real x = (1+a)^2 := by rw [sX]; linear_combination (1+a)^2*sq
  obtain ⟨ab1, ab2⟩ := abs_le.mp ab
  obtain ⟨E1, E2⟩ := abs_le.mp E
  have s0 : 0 < real s := by rw [sX]; exact mul_pos X0 (by norm_num at *; linarith)
  clear hX sq
  have sl : 0.49 ≤ real s := by rw [sX]; linarith [mul_le_mul_of_nonneg_right Xl (show 0 ≤ 1+a by linarith), show 0.49 ≤ (1:ℝ)/2*(1 - 1.001/2^23) by norm_num]
  have sh : real s ≤ 1.01 := by rw [sX]; linarith [mul_le_mul_of_nonneg_right Xh (show 0 ≤ 1+a by linarith), show 1*(1 + 1.001/2^23) ≤ (1.01:ℝ) by norm_num]
  -- The square and the residual.
  have big : (1.03:ℝ) ≤ 2^40 := by norm_num
  have ss : |real s*real s| ≤ 1.03 := by rw [abs_of_pos (by positivity)]; nlinarith
  have fm := (mul_real fs fs (ss.trans (by norm_num))).1
  obtain ⟨o2, e2⟩ := Asin.prod_ok fs fs fm (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_df_2prod s s = p2 at *
  have e2' : dv p2*real x = (1+a)^2 := by rw [e2, ← Ea]; ring
  obtain ⟨k1, k2, -⟩ := Rsqrt1p.ok_parts o2
  have near1 : 0.99 ≤ dv p2*real x ∧ dv p2*real x ≤ 1.01 := by rw [e2']; constructor <;> norm_num at * <;> linarith
  have hh : |real p2.hi*real x| ≤ 1.0001*(1+1.0002/2^22) ∧ 0.9 ≤ |real p2.hi*real x| := by
    have d0 : 0 < dv p2 := by rw [e2]; positivity
    rw [abs_mul, abs_of_pos x0]
    rw [abs_of_pos d0] at k1 k2
    constructor
    · calc |real p2.hi| * real x ≤ (1+1/2^23)*dv p2*real x := by gcongr
        _ = (1+1/2^23)*(1+a)^2 := by rw [← e2']; ring
        _ ≤ _ := by norm_num at *; nlinarith
    · calc (0.9:ℝ) ≤ (1-1/2^23)*(dv p2*real x) := by norm_num at *; linarith
        _ = (1-1/2^23)*dv p2*real x := by ring
        _ ≤ _ := by gcongr
  obtain ⟨⟨z, pz⟩, -, e3⟩ := mulf_real o2 fx (hh.1.trans (by norm_num)) (le_trans (by norm_num) hh.2)
  have o3 := (ok_of_pair pz).1
  rw [e2'] at e3
  generalize asif_df_mul_f p2 x = p3 at *
  have e3 : |dv p3 - (1+a)^2| ≤ 2.001/2^48 := by
    refine e3.trans ?_
    have h := hh.1
    linarith
  obtain ⟨d1, d2, d3, d4, e4⟩ := Rsqrt1p.residual_real o3 (by
    have := abs_sub_le (dv p3) ((1+a)^2) 1
    norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_add_f ⟨fneg p3.hi, fneg p3.lo⟩ 0x3f800000#32 = d at *
  obtain ⟨fh, eh⟩ := Rsqrt1p.half_any fs
  have hh1 : |real (fmul 0x3f000000#32 s)| ≤ 1 := by
    have := abs_near eh
    rw [abs_of_pos (show 0 < real s/2 by linarith)] at this
    norm_num [-abs_nonneg] at *; linarith
  generalize fmul 0x3f000000#32 s = h at *
  obtain ⟨F5, e5⟩ := mulf_fit (r := d) (q := h) (A := 1/2^16) (Q := 1)
    ⟨d1, d2, d3.trans (by norm_num), d4.trans (by norm_num)⟩ fh hh1 (by norm_num) (by norm_num)
  generalize asif_df_mul_f d h = c5 at *
  have b5 := fit_dv F5
  obtain ⟨f6, e6⟩ := add_real F5.hi F5.lo (by change |dv c5| ≤ _; exact b5.trans (by norm_num))
  change |real (fadd c5.hi c5.lo) - dv c5| ≤ _ at e6
  generalize fadd c5.hi c5.lo = c6 at *
  -- The correction `u = -(a + a²/2)*s`.
  obtain ⟨u, hu⟩ : ∃ u, u = (1-(1+a)^2)/2*real s := ⟨_, rfl⟩
  have e7 : |dv c5 - u| ≤ 2.52/2^48*real s + 1/2^60 := by
    have t1 : |(dv d - (1-(1+a)^2))*(real s/2)| ≤ 5.0311/2^48*(real s/2) := by
      rw [abs_mul, abs_of_pos (show 0 < real s/2 by positivity)]
      gcongr
      have := abs_sub_le (dv d) (1 - dv p3) (1-(1+a)^2)
      rw [show 1 - dv p3 - (1-(1+a)^2) = -(dv p3 - (1+a)^2) by ring, abs_neg] at this
      norm_num [-abs_nonneg] at *; linarith
    have t2 : |dv d*(real h - real s/2)| ≤ 1*(1/2^148) := by
      rw [abs_mul]
      have : |dv d| ≤ |real d.hi| + |real d.lo| := abs_add_le _ _
      gcongr
      norm_num [-abs_nonneg] at *; linarith
    have t3 := abs_add_le (dv c5 - dv d*real h) (dv d*(real h - real s/2) + (dv d - (1-(1+a)^2))*(real s/2))
    have t4 := abs_add_le (dv d*(real h - real s/2)) ((dv d - (1-(1+a)^2))*(real s/2))
    rw [show dv c5 - dv d*real h + (dv d*(real h - real s/2) + (dv d - (1-(1+a)^2))*(real s/2)) = dv c5 - u by rw [hu]; ring] at t3
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have bu : |u| ≤ 1.0011/2^23*real s := by
    rw [hu, abs_mul, abs_of_pos s0]
    gcongr
    rw [abs_le]; constructor <;> norm_num at * <;> nlinarith
  have b6 : |real c6| ≤ 1.0012/2^23*real s := by
    have t1 := abs_near e6
    have t2 := abs_near e7
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨ok, e8⟩ := fast_real fs f6 (by
    have := abs_add_le (real s) (real c6)
    rw [abs_of_pos s0] at this
    norm_num [-abs_nonneg] at *; linarith) (by rw [abs_of_pos s0]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨ok, ?_⟩
  rw [e8]
  have main : real s + u - X = X*(-(3/2*a^2) - a^3/2) := by rw [hu, sX]; ring
  have cube : |-(3/2*a^2) - a^3/2| ≤ 6.02/2^48 := by
    have a2 : a^2 ≤ (1.001/2^23)^2 := by rw [← sq_abs]; gcongr
    have a3 : |a^3| ≤ 1/2^23*(1.001/2^23)^2*2 := by
      rw [show a^3 = a*a^2 by ring, abs_mul, abs_of_nonneg (sq_nonneg a)]
      calc |a| * a^2 ≤ 1.001/2^23*(1.001/2^23)^2 := by gcongr
        _ ≤ _ := by norm_num
    obtain ⟨a4, a5⟩ := abs_le.mp a3
    have a6 := sq_nonneg a
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have t1 : |X*(-(3/2*a^2) - a^3/2)| ≤ X*(6.02/2^48) := by rw [abs_mul, abs_of_pos X0]; gcongr
  have t2 := abs_add_le (real s + u - X) ((dv c5 - u) + (real c6 - dv c5))
  have t3 := abs_add_le (dv c5 - u) (real c6 - dv c5)
  rw [show real s + u - X + ((dv c5 - u) + (real c6 - dv c5)) = real s + real c6 - X by ring, main] at t2
  have sX' : real s ≤ X*(1+1.001/2^23) := by rw [sX]; gcongr
  norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### The argument of the polynomial, and the polynomial -/

theorem far_arg {a : BitVec 32} (fa : finite a) {s : ℕ}
    (h : (s = 3 ∧ 8 ≤ real a ∧ real a ≤ 16) ∨ (s = 1 ∧ 16 ≤ real a ∧ real a ≤ 2^30)) :
    Fit (1+1/2^17) (farArg s a) ∧ |dv (farArg s a) - (32/real a - s)| ≤ 27/2^48 := by
  obtain ⟨fo, one⟩ := Hypot1.real_one
  obtain ⟨oa, da⟩ := ok_word fa
  obtain ⟨o1, d1⟩ := ok_word fo
  have x8 : 8 ≤ real a := by rcases h with h | h <;> linarith [h.2.1]
  have xh : real a ≤ 2^30 := by rcases h with h | h <;> [exact h.2.2.trans (by norm_num); exact h.2.2]
  obtain ⟨oD, eD⟩ := df_div_real (z := 0x00000000#32) fo o1.lo (by decide +kernel) oa (by change _ ≤ real a; linarith) xh
    (by rw [one]; norm_num) (by rw [one]; norm_num)
  rw [da, one, abs_one, mul_one] at eD
  have f32 : finite 0x42000000#32 := by unfold finite; decide +kernel
  have r32 : real 0x42000000#32 = 32 := by have := real_of_val (w := 0x42000000#32) (z := 32) (by decide +kernel); exact_mod_cast this
  unfold farArg
  generalize asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32) = D at *
  generalize real a = x at *
  have x0 : 0 < x := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 32/x := ⟨_, rfl⟩
  have vx : v*x = 32 := by rw [hv]; field_simp
  have v0 : 0 < v := by rw [hv]; positivity
  have eD : |dv D - v/32| ≤ 3.02/2^48*(v/32) := by
    have : dv D - v/32 = (x*dv D - 1)*(v/32) := by linear_combination (-dv D/32)*vx
    rw [this, abs_mul, abs_of_pos (show 0 < v/32 by positivity)]
    gcongr; exact eD.trans (by norm_num)
  have vl : 1/2^25 ≤ v := by rw [hv, le_div_iff₀ x0]; norm_num at *; linarith
  have vh : v ≤ 4 := by rw [hv, div_le_iff₀ x0]; linarith
  have eD' := abs_le.mp eD
  have Dp : 0 < dv D := by norm_num at *; linarith
  obtain ⟨k1, k2, -⟩ := Rsqrt1p.ok_parts oD
  have Hp := Rsqrt1p.hi_pos oD Dp
  rw [abs_of_pos Dp, abs_of_pos Hp] at k1 k2
  have m : |real D.hi*real 0x42000000#32| = real D.hi*32 := by rw [r32, abs_of_pos (by positivity)]
  obtain ⟨⟨z, pz⟩, -, eM⟩ := mulf_real oD f32 (by rw [m]; norm_num at *; linarith) (by rw [m]; norm_num at *; linarith)
  have oM := (ok_of_pair pz).1
  rw [m, r32] at eM
  generalize asif_df_mul_f D 0x42000000#32 = M at *
  have eM : |dv M - v| ≤ 5.03/2^48*v := by
    have t := abs_add_le (dv M - dv D*32) ((dv D - v/32)*32)
    rw [show dv M - dv D*32 + (dv D - v/32)*32 = dv M - v by ring, abs_mul (dv D - v/32), abs_of_pos (show (0:ℝ) < 32 by norm_num)] at t
    norm_num [-abs_nonneg] at *; linarith
  have nM := abs_near eM
  rw [abs_of_pos v0] at nM
  obtain ⟨j1, -, -⟩ := Rsqrt1p.ok_parts oM
  rw [← hv]
  have go {q : BitVec 32} {s : ℕ} {A E : ℝ} (fq : finite q) (rq : real q = -s) (hA : v ≤ A) (vs : |v-s| ≤ 1) (A1 : 1 ≤ A) (A7 : A ≤ 7)
      (e1 : 1.0001 + 1.0001*A ≤ E) (e2 : 2*(s:ℝ) ≤ E) : Fit (1+1/2^17) (asif_df_add_f M q) ∧
      |dv (asif_df_add_f M q) - (v - s)| ≤ (1+1/2^7)/2^48*E + 5.03/2^48*A := by
    obtain ⟨F, e⟩ := addf_fit (r := M) (q := q) (A := 1.0001*A) (C := 1+1/2^20) (E := E) oM
      (by norm_num [-abs_nonneg] at *; linarith) fq (by
        have t := abs_add_le (dv M - v) (v - s)
        rw [rq, show dv M + -(s:ℝ) = dv M - v + (v-s) by ring]
        norm_num [-abs_nonneg] at *; linarith) (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num at *; linarith)
      (by rw [rq, abs_neg, Nat.abs_cast]; exact e2)
    refine ⟨fit_mono F (by norm_num), ?_⟩
    have t := abs_add_le (dv (asif_df_add_f M q) - (dv M + real q)) (dv M - v)
    rw [show dv (asif_df_add_f M q) - (dv M + real q) + (dv M - v) = dv (asif_df_add_f M q) - (v - s) by rw [rq]; ring] at t
    norm_num [-abs_nonneg] at *; linarith
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have r3 : real (shiftOf 3) = -((3:ℕ):ℝ) := by
      have := real_of_val (w := shiftOf 3) (z := -3) (by decide +kernel); rw [this]; norm_num
    have v2 : 2 ≤ v := by rw [hv, le_div_iff₀ x0]; linarith
    have r := go (A := 4) (E := 6) (by unfold finite; decide +kernel) r3 vh (by push_cast; rw [abs_le]; constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨r.1, r.2.trans (by norm_num)⟩
  · have r1 : real (shiftOf 1) = -((1:ℕ):ℝ) := by
      have := real_of_val (w := shiftOf 1) (z := -1) (by decide +kernel); rw [this]; norm_num
    have v2 : v ≤ 2 := by rw [hv, div_le_iff₀ x0]; linarith
    have r := go (A := 2) (E := 3.01) (by unfold finite; decide +kernel) r1 v2 (by push_cast; rw [abs_le]; constructor <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨r.1, r.2.trans (by norm_num)⟩

theorem evalT_near {T : List DF} {A E : ℚ} (ok : reachOk T A E = true) (ne : T ≠ []) {u : DF} (hu : Fit (1+1/2^17) u) :
    Fit (A:ℝ) (evalT T u) ∧ |dv (evalT T u) - Erf.poly T (dv u)| ≤ (E:ℝ)/2^48 := by
  simp only [reachOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have b := fit_dv hu
  have hu := fit_mono hu (show (1:ℝ)+1/2^17 ≤ 1+1/2^10 by norm_num)
  have H := horner_near (f := fun p => asif_df_mul p u) (x := dv u) (Q := argMax) (m := prodErr) (l := T)
    (by unfold argMax; push_cast; exact b.trans (by norm_num))
    (fun {r B} F l h => by
      unfold argMax prodErr at *
      push_cast at l h ⊢
      exact mul_fit F hu l h) ne h1
  have h2 : ((reach argMax prodErr T).2.1 : ℝ) ≤ A := by exact_mod_cast h2
  have h3 : ((reach argMax prodErr T).2.2 : ℝ) ≤ (E:ℝ)/2^48 := (rat_le h3).trans (le_of_eq (by norm_num))
  exact ⟨fit_mono H.1 h2, H.2.trans h3⟩

theorem slope_near {T : List DF} {x y : ℝ} (hx : |x| ≤ (argMax:ℝ)) (hy : |y| ≤ (argMax:ℝ)) :
    |Erf.poly T x| ≤ ((slope T).1:ℝ) ∧ |Erf.poly T x - Erf.poly T y| ≤ ((slope T).2:ℝ) * |x-y| := by
  induction T with
  | nil => simp [Erf.poly, AsIf.BesselI.slope]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih
    have c0 : |dv c| ≤ (((val c.hi).natAbs + (val c.lo).natAbs : ℕ) : ℝ)/2^149 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      unfold real
      rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]; push_cast; ring
    have Q0 : (0:ℝ) ≤ argMax := (abs_nonneg _).trans hx
    simp only [Erf.poly, AsIf.BesselI.slope]
    push_cast
    push_cast at c0
    constructor
    · refine (abs_add_le _ _).trans (add_le_add c0 ?_)
      rw [abs_mul]; gcongr
    · rw [show dv c + x*Erf.poly l x - (dv c + y*Erf.poly l y) = (x-y)*Erf.poly l x + y*(Erf.poly l x - Erf.poly l y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 : |x-y| * |Erf.poly l x| ≤ |x-y| * ((slope l).1:ℝ) := by gcongr
      have a2 : |y| * |Erf.poly l x - Erf.poly l y| ≤ (argMax:ℝ)*(((slope l).2:ℝ) * |x-y|) := by gcongr
      linarith

theorem least_le {T : List DF} {x : ℝ} (hx : |x| ≤ (argMax:ℝ)) : ((least T : ℚ) : ℝ) ≤ Erf.poly T x := by
  cases T with
  | nil => simp [Erf.poly, least]
  | cons c l =>
    have h := (slope_near (T := l) hx hx).1
    have Q0 : (0:ℝ) ≤ argMax := (abs_nonneg _).trans hx
    have t : |x*Erf.poly l x| ≤ (argMax:ℝ)*((slope l).1:ℝ) := by rw [abs_mul]; gcongr
    simp only [Erf.poly, least]
    have e : (((((val c.hi + val c.lo : ℤ) : ℚ)/2^149 - argMax*(slope l).1 : ℚ)) : ℝ) = dv c - argMax*(slope l).1 := by
      unfold dv real; push_cast; ring
    rw [e]
    linarith [(abs_le.mp t).1]

/-- The polynomial in `1/x` of the C code. -/
theorem far_poly {n s : ℕ} (hn : n < 2) {a : BitVec 32} (fa : finite a)
    (h : (s = 3 ∧ 8 ≤ real a ∧ real a ≤ 16) ∨ (s = 1 ∧ 16 ≤ real a ∧ real a ≤ 2^30)) :
    Fit 1.021 (evalT (farT n s) (farArg s a)) ∧ 0.93 ≤ G n (real a) ∧ G n (real a) ≤ 1.022 ∧
      |dv (evalT (farT n s) (farArg s a)) - G n (real a)| ≤ 4.5/2^48*G n (real a) := by
  obtain ⟨Fu, eu⟩ := far_arg fa h
  have x0 : 0 < real a := by rcases h with h | h <;> linarith [h.2.1]
  have t1 : |32/real a - (s:ℝ)| ≤ 1 := by
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · have h1 : 32/real a ≤ 4 := by rw [div_le_iff₀ x0]; linarith
      have h2 : 2 ≤ 32/real a := by rw [le_div_iff₀ x0]; linarith
      push_cast; rw [abs_le]; constructor <;> linarith
    · have h1 : 32/real a ≤ 2 := by rw [div_le_iff₀ x0]; linarith
      have h2 : 0 ≤ 32/real a := by positivity
      push_cast; rw [abs_le]; constructor <;> linarith
  have tab : reachOk (farT n s) (102/100) (32/10) = true ∧ (slope (farT n s)).2 ≤ 1/64 ∧ 94/100 ≤ least (farT n s) ∧
      farT n s ≠ [] ∧ |Erf.poly (farT n s) (32/real a - s) - G n (real a)| ≤ 0.51/2^48 := by
    have ft := far_table hn (x := real a)
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact ⟨(reach_far n hn).1, (slope_far n hn).1, (least_far n hn).1, by interval_cases n <;> decide, by exact_mod_cast ft.1 h1 h2⟩
    · exact ⟨(reach_far n hn).2, (slope_far n hn).2, (least_far n hn).2, by interval_cases n <;> decide, by exact_mod_cast ft.2 h1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := tab
  have Q : (argMax:ℝ) = 1+1/2^10 := by unfold argMax; push_cast; rfl
  have b := fit_dv Fu
  obtain ⟨F, e⟩ := evalT_near h1 h4 Fu
  have l := (slope_near (T := farT n s) (x := dv (farArg s a)) (y := 32/real a - s) (by rw [Q]; exact b.trans (by norm_num))
    (by rw [Q]; exact t1.trans (by norm_num))).2
  have w := least_le (T := farT n s) (x := 32/real a - s) (by rw [Q]; exact t1.trans (by norm_num))
  have h2 : ((slope (farT n s)).2:ℝ) ≤ 1/64 := (rat_le h2).trans (by norm_num)
  have h3 : (94/100:ℝ) ≤ ((least (farT n s) : ℚ) : ℝ) := le_trans (by norm_num) (rat_le h3)
  have l' : ((slope (farT n s)).2:ℝ) * |dv (farArg s a) - (32/real a - s)| ≤ 1/64*(27/2^48) := by gcongr
  push_cast at F e
  have f := fit_dv F
  generalize evalT (farT n s) (farArg s a) = P at *
  generalize Erf.poly (farT n s) (dv (farArg s a)) = p1 at *
  generalize Erf.poly (farT n s) (32/real a - s) = p2 at *
  generalize G n (real a) = T at *
  have c1 := abs_le.mp e
  have c2 := abs_le.mp (l.trans l')
  have c3 := abs_le.mp h5
  have c4 := abs_le.mp f
  refine ⟨fit_mono F (by norm_num), by norm_num at *; linarith, by norm_num at *; linarith, ?_⟩
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! ### The powers of two -/

/-- A word with 24 significant bits. -/
theorem code_real {a : BitVec 32} {b m : ℕ} (b1 : 1 ≤ b) (b2 : b ≤ 254) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (e : a.toNat = (b-1)*2^23 + m) : real a = m*2^b/2^150 ∧ finite a := by
  refine ⟨(Atan.real_code (a := a) (b := b) (m := m) (by omega) (by omega) (by omega) (by omega)).2, ?_⟩
  unfold finite; rw [F_sign, F_inf]; omega

theorem expo_spec {a : BitVec 32} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    halfExpo a = BitVec.ofNat 32 ((a.toNat/2^23-127)/2) ∧
      (mant a).toNat = (127+(a.toNat/2^23-127)%2)*2^23 + a.toNat%2^23 := by
  have e : (a >>> 23) - 127#32 = BitVec.ofNat 32 (a.toNat/2^23-127) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have n1 : a.toNat/2^23-127 < 128 := by omega
  have h1 : ∀ n < 128, (BitVec.ofNat 32 n).sshiftRight 1 = BitVec.ofNat 32 (n/2) := by decide +kernel
  have h2 : ∀ n < 128, ((BitVec.ofNat 32 n - (2#32 * BitVec.ofNat 32 (n/2)) + 127#32) <<< 23).toNat = (127+n%2)*2^23 := by
    decide +kernel
  have h : halfExpo a = BitVec.ofNat 32 ((a.toNat/2^23-127)/2) := by unfold halfExpo; rw [e]; exact h1 _ n1
  refine ⟨h, ?_⟩
  have m := h2 _ n1
  unfold mant
  rw [e, h, or_eq_add (k := 23) (by rw [frac_eq]; omega) (by rw [m]; omega), m, frac_eq]

/-- `a = mant a*4^k`. -/
theorem split_real {a : BitVec 32} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) : ∃ k : ℕ, k ≤ 63 ∧
    halfExpo a = BitVec.ofNat 32 k ∧ finite (mant a) ∧ real a = real (mant a)*4^k ∧ 1 ≤ real (mant a) ∧ real (mant a) ≤ 4 := by
  obtain ⟨h1, h2⟩ := expo_spec lo hi
  obtain ⟨n, hn⟩ : ∃ n, n = a.toNat/2^23-127 := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat%2^23 := ⟨_, rfl⟩
  have r1 := (code_real (a := a) (b := 127+n) (m := m) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  obtain ⟨r2, f2⟩ := code_real (a := mant a) (b := 127+n%2) (m := m) (by omega) (by omega) (by omega) (by omega) (by rw [h2, hm, show 127+n%2-1 = 126+n%2 by omega]; ring)
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast (by omega : 2^23 ≤ m)
  have m2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : m ≤ 2^24)
  refine ⟨n/2, by omega, h1, f2, ?_, ?_, ?_⟩
  · rw [r1, r2, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, show 127+n = 127+n%2+2*(n/2) by omega, pow_add _ (127+n%2)]; ring
  · have t : (2:ℝ)^23*2^127 ≤ (m:ℝ)*2^(127+n%2) := by gcongr <;> [norm_num; omega]
    rw [r2, le_div_iff₀ (by positivity)]
    exact (le_of_eq (by norm_num)).trans t
  · have t : (m:ℝ)*2^(127+n%2) ≤ (2:ℝ)^24*2^128 := by gcongr <;> [norm_num; omega]
    rw [r2, div_le_iff₀ (by positivity)]
    exact t.trans (le_of_eq (by norm_num))

/-- `√(2/π)` as the C code stores it. -/
theorem root_near : Ok rootTwoPi ∧ |dv rootTwoPi - √(2/π)| ≤ 1/10/2^48*√(2/π) := by
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by unfold real; exact natAbs_real (by decide +kernel)⟩, ?_⟩
  have P := pi_pos
  have h : |((val rootTwoPi.hi + val rootTwoPi.lo : ℤ) : ℚ)^2*piQ/2^299 - 1| ≤ 1/2^52 := by decide +kernel
  have h : |((val rootTwoPi.hi + val rootTwoPi.lo : ℤ) : ℝ)^2*piQ/2^299 - 1| ≤ 1/2^52 := by
    have := (Rat.cast_le (K := ℝ)).mpr h; push_cast at this ⊢; exact this
  obtain ⟨c, hc⟩ : ∃ c, c = dv rootTwoPi := ⟨_, rfl⟩
  have e : ((val rootTwoPi.hi + val rootTwoPi.lo : ℤ) : ℝ) = c*2^149 := by rw [hc]; exact ints_near _
  rw [e, show (c*2^149)^2*(piQ:ℝ)/2^299 = c^2*(piQ/2) by field_simp] at h
  rw [← hc]
  have c0 : 0 ≤ c ∧ c ≤ 1 := by
    have i : 0 ≤ val rootTwoPi.hi + val rootTwoPi.lo ∧ val rootTwoPi.hi + val rootTwoPi.lo ≤ 2^149 := by decide +kernel
    have i1 : (0:ℝ) ≤ ((val rootTwoPi.hi + val rootTwoPi.lo : ℤ) : ℝ) := by exact_mod_cast i.1
    have i2 : ((val rootTwoPi.hi + val rootTwoPi.lo : ℤ) : ℝ) ≤ 2^149 := by exact_mod_cast i.2
    rw [e] at i1 i2
    constructor <;> norm_num at * <;> linarith
  have p := pi_near
  refine (Rsqrt1p.inverse_close (Z := π/2) (E := 1/10/2^48) c0.1 (by positivity) (by rw [sq_sqrt (by positivity)]; field_simp) ?_)
  have c2 : c^2 ≤ 1 := by nlinarith [c0.1, c0.2]
  have t : |c^2*((π-piQ)/2)| ≤ 1*(1/2^100/2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c), abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr
  have := abs_add_le (c^2*((π-piQ)/2)) (c^2*(piQ/2) - 1)
  rw [show c^2*((π-piQ)/2) + (c^2*(piQ/2) - 1) = c^2*(π/2) - 1 by ring] at this
  norm_num [-abs_nonneg] at *; linarith

theorem ok_of_exp {h l : BitVec 32} (p : Exp.Pair h l) : Ok ⟨h, l⟩ := by
  refine ⟨p.hi, p.lo, ?_⟩
  unfold real
  refine natAbs_real ?_
  rcases p.gap with z | ⟨s, -, h1, h2⟩
  · rw [z]; simp
  · change 2^24*(val l).natAbs ≤ (val h).natAbs
    omega

/-! ### The result -/

/-- The factor `1/√m*√(2/π)` of the code. -/
theorem base_near {m : BitVec 32} (fm : finite m) (m1 : 1 ≤ real m) (m4 : real m ≤ 4) :
    0.39 ≤ 1/√(real m)*√(2/π) ∧ 1/√(real m)*√(2/π) ≤ 0.8 ∧ Ok (asif_df_mul (asif_bessel_inv_sqrt_norm m) rootTwoPi) ∧
      |dv (asif_df_mul (asif_bessel_inv_sqrt_norm m) rootTwoPi) - 1/√(real m)*√(2/π)| ≤ 16.71/2^48*(1/√(real m)*√(2/π)) := by
  obtain ⟨oi, ei⟩ := inv_sqrt_real fm m1 m4
  obtain ⟨oc, ec⟩ := root_near
  have C1 : √(2/π) ≤ 0.8 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]; norm_num; linarith [pi_gt_d4]
  have C0 : 0.79 ≤ √(2/π) := le_sqrt_of_sq_le (by rw [le_div_iff₀ pi_pos]; norm_num; linarith [pi_lt_d4])
  have R0 : 0.5 ≤ 1/√(real m) := by
    rw [le_div_iff₀ (sqrt_pos.mpr (by linarith))]
    have : √(real m) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith
    linarith
  have R1 : 1/√(real m) ≤ 1 := by
    rw [div_le_iff₀ (sqrt_pos.mpr (by linarith)), one_mul]; exact one_le_sqrt.mpr m1
  generalize asif_bessel_inv_sqrt_norm m = i at *
  generalize rootTwoPi = c at *
  generalize 1/√(real m) = R at *
  generalize √(2/π) = C at *
  have K0 : 0.39 ≤ R*C := by nlinarith
  have K1 : R*C ≤ 0.8 := by nlinarith
  have s1 := rel_mul ei ec (by linarith) (by linarith) (by norm_num)
  generalize R*C = K at *
  clear ei ec R0 R1 C0 C1 fm m1 m4
  have s1 : |dv i*dv c - K| ≤ 10.7001/2^48*K := s1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have l := abs_le.mp s1
  obtain ⟨ob, eb⟩ := mul_rel oi oc (by norm_num at *; linarith) (by norm_num at *; linarith)
  have s2 : |dv (asif_df_mul i c) - dv i*dv c| ≤ 6.002/2^48*K := by
    refine eb.trans ?_
    clear eb s1
    norm_num at *; linarith
  exact ⟨K0, K1, ob, (rel_add s1 s2).trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))⟩

/-- The product with the polynomial. -/
theorem base_mul {P b : DF} {T K : ℝ} (hP : Fit 1.021 P) (T0 : 0.93 ≤ T) (near : |dv P - T| ≤ 4.5/2^48*T)
    (ob : Ok b) (K0 : 0.39 ≤ K) (K1 : K ≤ 0.8) (s2 : |dv b - K| ≤ 16.71/2^48*K) :
    ∃ B, 0.36 ≤ B ∧ B ≤ 0.83 ∧ B ≤ 1.02101*K ∧ Fit B (asif_df_mul P b) ∧ 0.34 ≤ real (asif_df_mul P b).hi ∧
      |dv (asif_df_mul P b) - T*K| ≤ 27.9/2^48*(T*K) ∧ ∃ z, Pair z (asif_df_mul P b) := by
  have pos : 0.93*K ≤ T*K := mul_le_mul_of_nonneg_right T0 (by linarith)
  have l := abs_le.mp s2
  have b0 : 0 < dv b := by norm_num at *; linarith
  obtain ⟨b1, b2, -⟩ := Rsqrt1p.ok_parts ob
  have bh := Rsqrt1p.hi_pos ob b0
  rw [abs_of_pos b0, abs_of_pos bh] at b1 b2
  have fb := fit_ok ob
  rw [abs_of_pos bh] at fb
  have B1 : real b.hi ≤ 1.000001*K := by norm_num at *; linarith
  have B0 : 0.38 ≤ real b.hi := by norm_num at *; linarith
  obtain ⟨Fq, eq⟩ := mul_fit hP fb (by linarith [show (1:ℝ)/2^60 ≤ 0.1 by norm_num]) (by linarith [show (1:ℝ) ≤ 2^60 by norm_num])
  have t1 := rel_mul near s2 (by linarith) (by linarith) (by norm_num)
  have t2 : |dv (asif_df_mul P b) - dv P*dv b| ≤ 6.66/2^48*(T*K) := by
    refine eq.trans ?_
    calc (6+1/2^4)/2^48*(1.021*real b.hi) ≤ (6+1/2^4)/2^48*(1.021*(1.000001*K)) := by gcongr
      _ ≤ 6.66/2^48*(0.93*K) := by norm_num; linarith
      _ ≤ _ := by gcongr
  have s3 := (rel_add t1 t2).trans (mul_le_mul_of_nonneg_right (show _ ≤ 27.9/2^48 by norm_num) (show 0 ≤ T*K by linarith))
  have B2 : 1.021*real b.hi*(1+1/2^19) ≤ 1.02101*K := by norm_num at *; linarith
  have Phi : 0.92 ≤ real P.hi := by
    have h1 := (abs_le.mp hP.small).2
    have h2 := (abs_le.mp near).1
    have e : dv P = real P.hi + real P.lo := rfl
    clear t1 t2 eq Fq s3 near s2 l
    norm_num at *; linarith
  have Pp : 0 < real P.hi := by linarith
  have pz := mul_pair hP fb (by linarith [show (1:ℝ)/2^60 ≤ 0.1 by norm_num]) (by linarith [show (1:ℝ) ≤ 2^60 by norm_num]) (by
    rw [abs_of_pos (by positivity)]
    have : 0.92*real b.hi ≤ real P.hi*real b.hi := by gcongr
    linarith)
  refine ⟨_, by norm_num at *; linarith, B2.trans (by linarith), B2, Fq, ?_, s3, pz⟩
  have h1 := (abs_le.mp Fq.small).2
  have h2 := (abs_le.mp s3).1
  have h3 : (1+1/2^9)/2^24*(1.021*real b.hi*(1+1/2^19)) ≤ (1+1/2^9)/2^24*(1.02101*K) := by gcongr
  have e : dv (asif_df_mul P b) = real (asif_df_mul P b).hi + real (asif_df_mul P b).lo := rfl
  clear t1 t2 eq Fq s3 near s2 l
  norm_num at *; linarith

/-- The product with the exponential. -/
theorem exp_mul {q v : DF} {B T K Y E : ℝ} (Fq : Fit B q) (B0 : 0.36 ≤ B) (B1 : B ≤ 0.83) (BK : B ≤ 1.02101*K)
    (qh : 0.34 ≤ real q.hi) (T0 : 0.93 ≤ T) (K0 : 0.39 ≤ K) (s3 : |dv q - T*K| ≤ 27.9/2^48*(T*K)) (ov : Ok v)
    (v0 : 0.98 ≤ Y) (v1 : Y ≤ 2.02) (_E0 : 0 ≤ E) (E1 : E ≤ 657) (ev : |dv v - Y| ≤ E/2^48*Y) :
    (∃ z, Pair z (asif_df_mul q v)) ∧ |dv (asif_df_mul q v) - T*K*Y| ≤ (E+35)/2^48*(T*K*Y) := by
  have Y0 : 0 < Y := by linarith
  have Kp : 0 < K := by linarith
  have Tp : 0 < T := by linarith
  have l := abs_le.mp (ev.trans (show E/2^48*Y ≤ 657/2^48*Y by gcongr))
  have vp : 0 < dv v := by norm_num at *; linarith
  obtain ⟨v2, v3, -⟩ := Rsqrt1p.ok_parts ov
  have vh := Rsqrt1p.hi_pos ov vp
  rw [abs_of_pos vp, abs_of_pos vh] at v2 v3
  have fv := fit_ok ov
  rw [abs_of_pos vh] at fv
  have V1 : real v.hi ≤ 1.000001*Y := by norm_num at *; linarith
  have V0 : 0.97 ≤ real v.hi := by norm_num at *; linarith
  have V2 : real v.hi ≤ 2.1 := by linarith
  have Bp : 0 < B := by linarith
  have qp : 0 < real q.hi := by linarith
  have BV0 : (0.3:ℝ) ≤ B*real v.hi := by
    calc (0.3:ℝ) ≤ 0.36*0.97 := by norm_num
      _ ≤ _ := by gcongr
  have BV1 : B*real v.hi ≤ 2 := by
    calc B*real v.hi ≤ 0.83*2.1 := by gcongr
      _ ≤ _ := by norm_num
  have BV2 : B*real v.hi ≤ 1.02102*(K*Y) := by
    calc B*real v.hi ≤ (1.02101*K)*(1.000001*Y) := by gcongr
      _ = 1.02101*1.000001*(K*Y) := by ring
      _ ≤ _ := by gcongr; norm_num
  have lo : (1:ℝ)/2^60 ≤ B*real v.hi := le_trans (by norm_num) BV0
  have hi : B*real v.hi ≤ 2^60 := BV1.trans (by norm_num)
  refine ⟨mul_pair Fq fv lo hi ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    have h1 : 0.34*real v.hi ≤ real q.hi*real v.hi := by gcongr
    have h2 : B*real v.hi ≤ 0.83*real v.hi := by gcongr
    linarith
  · have t1 := rel_mul s3 ev (by positivity) Y0.le (by norm_num)
    have t2 : |dv (asif_df_mul q v) - dv q*dv v| ≤ 6.67/2^48*(T*K*Y) := by
      refine (mul_fit Fq fv lo hi).2.trans ?_
      have h2 : 0.93*(K*Y) ≤ T*(K*Y) := by gcongr
      rw [mul_assoc T]
      calc (6+1/2^4)/2^48*(B*real v.hi) ≤ (6+1/2^4)/2^48*(1.02102*(K*Y)) := by gcongr
        _ = (6+1/2^4)*1.02102/0.93/2^48*(0.93*(K*Y)) := by ring
        _ ≤ (6+1/2^4)*1.02102/0.93/2^48*(T*(K*Y)) := by gcongr
        _ ≤ _ := by gcongr ?_/2^48*_; norm_num
    refine (rel_add t1 t2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h : 27.9/2^48*(E/2^48) ≤ 27.9/2^48*((657:ℝ)/2^48) := by gcongr
    have h' : 27.9/2^48*((657:ℝ)/2^48) ≤ 0.1/2^48 := by norm_num
    rw [show (E+35)/2^48 = 27.9/2^48 + E/2^48 + 0.1/2^48 + 6.67/2^48 + 0.33/2^48 by ring]
    linarith [show (0:ℝ) ≤ 0.33/2^48 by positivity]

theorem far_root {x m : ℝ} {k : ℕ} (e : x = m*4^k) (m1 : 1 ≤ m) : 1/√(2*π*x) = 1/√m*√(2/π)/2/2^k := by
  have half : 1/√(2*π) = √(2/π)/2 := by
    have h : √(2*π)*√(2/π) = 2 := by
      rw [← sqrt_mul (by positivity), show 2*π*(2/π) = 2^2 by field_simp, sqrt_sq (by norm_num)]
    have : √(2*π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp; linarith
  rw [e, sqrt_mul (show 0 ≤ 2*π by positivity), sqrt_mul (show 0 ≤ m by linarith), show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    sqrt_sq (by positivity)]
  calc 1/(√(2*π)*(√m*2^k)) = 1/√(2*π)*(1/√m)/2^k := by field_simp
    _ = _ := by rw [half]; ring

/-- The last step, which scales by `2^(w-k-1)`. -/
theorem scale_out {o : DF} {z : ℤ} {w h : BitVec 32} {k : ℕ} (pz : Pair z o) (o0 : 0.3 ≤ dv o) (o1 : dv o ≤ 2) (k63 : k ≤ 63)
    (hk : h = BitVec.ofNat 32 k) (w1 : w.toInt.natAbs ≤ 512) :
    Nearest (dv o*(2:ℝ)^(w.toInt - k - 1)) (asif_mc_scale_df_pow2 o ((w - h) - 1#32)) := by
  have oo := (ok_of_pair pz).1
  have oh := Rsqrt1p.hi_pos oo (by linarith)
  have hv : 0 < val o.hi := by
    unfold real at oh
    rw [div_pos_iff_of_pos_right (by positivity)] at oh
    exact_mod_cast oh
  have sums : ((val o.hi + val o.lo : ℤ) : ℝ) = dv o*2^149 := ints_near o
  have z0 : 0 < z := by
    have : (0:ℝ) < ((val o.hi + val o.lo : ℤ) : ℝ) := by rw [sums]; exact mul_pos (by linarith) (by positivity)
    rw [pz.sum] at this
    exact_mod_cast this
  have wi : ((w - h) - 1#32).toInt = w.toInt - k - 1 := by
    have h1 : (BitVec.ofNat 32 k).toInt = k := by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; split <;> omega
    rw [hk, BitVec.toInt_sub, BitVec.toInt_sub, h1, show (1#32).toInt = 1 from rfl]
    simp only [Int.bmod]; omega
  have p : (0:ℝ) < 2^147 := by positivity
  have N := nearest_scaled (h := o.hi) (l := o.lo) (k := (w - h) - 1#32) ⟨oo.hi, oo.lo, Atanpi.normal_of_pair pz z0 hv⟩
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val o.hi + val o.lo : ℤ) : ℝ) := by
        rw [sums, show (2:ℝ)^149 = 4*2^147 by norm_num, Int.cast_pow, Int.cast_ofNat, ← mul_assoc]
        exact le_mul_of_one_le_left p.le (by linarith)
      exact Int.cast_le.mp this)
    (by
      have : ((val o.hi + val o.lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        rw [sums, show (2^151 : ℤ) = 4*2^149 by norm_num, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact Int.cast_le.mp this) (by rw [wi]; omega) (by rw [wi]; omega)
  rw [wi] at N
  exact N

set_option maxHeartbeats 1000000 in
/-- **The arithmetic for large arguments.** `T = √(2πx)*e^(-x)*y` for the wanted `y`. The code rounds a value `V`. -/
theorem far_core {P : DF} {a : BitVec 32} {T : ℝ} {e : ℕ} (lo : 0x3f800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000)
    (xe : real a ≤ 2^e) (e7 : e ≤ 7) (hP : Fit 1.021 P) (T0 : 0.93 ≤ T) (T1 : T ≤ 1.022)
    (near : |dv P - T| ≤ 4.5/2^48*T) : ∃ V, Nearest V (farOut P a) ∧
      |V - T*exp (real a)/√(2*π*real a)| ≤ (5*2^e+55)/2^48*(T*exp (real a)/√(2*π*real a)) := by
  obtain ⟨k, k63, hk, fm, ek, m1, m4⟩ := split_real lo hi
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have a0 : 0 < real a := by rw [ek]; positivity
  have root := far_root ek m1
  obtain ⟨K0, K1, ob, eb⟩ := base_near fm m1 m4
  generalize 1/√(real (mant a))*√(2/π) = K at *
  -- The exponential.
  have size : (val a).natAbs ≤ 2^(149+e) := by
    have : |real a| ≤ 2^e := by rw [abs_of_pos a0]; exact xe
    unfold real at this
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this
  have X := exp_core (AsIf.Exp.Valid.word fa e7 size)
  have ra : realPair ⟨a, 0#32⟩ = real a := (ok_word fa).2
  rw [ra] at X
  unfold farOut farProd farBase
  generalize asif_exp_df_scaled (DF.mk a 0x00000000#32) = r at *
  obtain ⟨v, w⟩ := r
  dsimp only at X ⊢
  obtain ⟨pv, w1, ev, v0, v1⟩ := X
  change |dv v - _| ≤ _ at ev
  have ov : Ok v := ok_of_exp pv
  obtain ⟨Y, hY⟩ : ∃ Y, Y = exp (real a)*(2:ℝ)^(-w.toInt) := ⟨_, rfl⟩
  rw [← hY] at ev v0 v1
  generalize asif_df_mul (asif_bessel_inv_sqrt_norm (mant a)) rootTwoPi = b at *
  obtain ⟨B, B0, B1, BK, Fq, qh, s3, -⟩ := base_mul hP T0 near ob K0 K1 eb
  generalize asif_df_mul P b = q at *
  have e2 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := by gcongr; norm_num
      _ = _ := by norm_num
  obtain ⟨⟨z, pz⟩, s4⟩ := exp_mul Fq B0 B1 BK qh T0 K0 s3 ov v0 v1 (E := 17+5*2^e) (by positivity) (by linarith) ev
  generalize asif_df_mul q v = o at *
  have Kp : 0 < K := by linarith
  have Yp : 0 < Y := by linarith
  have Tp : 0 < T := by linarith
  have W1 : 0.35 ≤ T*K*Y := by
    calc (0.35:ℝ) ≤ 0.93*0.39*0.98 := by norm_num
      _ ≤ _ := by gcongr
  have W2 : T*K*Y ≤ 1.7 := by
    calc T*K*Y ≤ 1.022*0.8*2.02 := by gcongr
      _ ≤ _ := by norm_num
  have s5 := abs_le.mp (s4.trans (show (17+5*2^e+35)/2^48*(T*K*Y) ≤ 0.01 by
    calc (17+5*2^e+35)/2^48*(T*K*Y) ≤ (17+5*128+35)/2^48*1.7 := by gcongr
      _ ≤ _ := by norm_num))
  refine ⟨_, scale_out pz (by linarith [s5.1]) (by linarith [s5.2]) k63 hk w1, ?_⟩
  have goal : T*exp (real a)/√(2*π*real a) = T*K*Y*(2:ℝ)^(w.toInt - k - 1) := by
    rw [div_eq_mul_one_div, root, hY, show w.toInt - k - 1 = w.toInt + (-(k:ℤ) + -1) by ring, zpow_add₀ (by norm_num),
      zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast]
    field_simp
  rw [goal, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^(w.toInt - k - 1) by positivity), ← mul_assoc]
  gcongr
  exact s4.trans (mul_le_mul_of_nonneg_right (by gcongr ?_/2^48; linarith) (by linarith))

/-- **From 8 on** the C code rounds a value near `I_n x`. -/
theorem far_value {n s e : ℕ} (hn : n < 2) {a : BitVec 32} (hi : a.toNat < 0x7f800000)
    (h : (s = 3 ∧ 8 ≤ real a ∧ real a ≤ 16) ∨ (s = 1 ∧ 16 ≤ real a)) (lo : 0x3f800000 ≤ a.toNat) (xe : real a ≤ 2^e) (e7 : e ≤ 7) :
    ∃ V, Nearest V (farOut (evalT (farT n s) (farArg s a)) a) ∧
      |V - besselI n (real a)| ≤ (5*2^e+55)/2^48*besselI n (real a) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have x30 : real a ≤ 2^30 := xe.trans (by gcongr <;> [norm_num; omega])
  obtain ⟨F, T0, T1, near⟩ := far_poly hn fa (s := s) (by
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
    · exact .inl ⟨h0, h1, h2⟩
    · exact .inr ⟨h0, h1, x30⟩)
  have x0 : 0 < real a := by rcases h with ⟨-, h1, -⟩ | ⟨-, h1⟩ <;> linarith
  have r := far_core lo hi xe e7 F T0 T1 near
  have e : G n (real a)*exp (real a)/√(2*π*real a) = besselI n (real a) := by
    have s1 : 0 < √(2*π) := sqrt_pos.mpr (by positivity)
    have s2 : 0 < √(real a) := sqrt_pos.mpr x0
    have ee : exp (-(1*real a))*exp (real a) = 1 := by rw [← exp_add]; simp
    unfold G
    rw [sqrt_mul (by positivity) (real a), div_eq_iff (by positivity)]
    linear_combination (√(2*π)*√(real a)*besselI n (real a))*ee
  rwa [e] at r

end AsIfReal.BesselI
