import AsIfReal.TanfTile

/-!
One box: every tangent is far from the midpoints of its binade, or the check of single inputs accepts it.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ Real
open AsIf.BesselJ (Level levelF bad scan)
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- The angle `φ`, counted from a zero of the tangent, or with `flip` through `P` from the pole. -/
noncomputable def ang (flip : Bool) (φ : ℤ) : ℝ := cond flip (π/2 - ((P:ℝ) - φ)/2^331) (φ/2^331)

/-- The tangent of the angle `φ`, in units of `2^-110`. -/
noncomputable def tanV (flip : Bool) (φ : ℤ) : ℝ := 2^110*tan (ang flip φ)

/-- The error that a sweep allows at the tangent `v`, in units of `2^-110`. -/
noncomputable def allow (c ext : ℕ) (v : ℝ) : ℝ := ((c:ℝ)-1/16)*v/2^48 + ext*(1+(v/2^110)^2) + 1

/-- The tangent is farther from the midpoints of its binade than the error of the C code, and this error is small against the binade. -/
def FarT (r : Arc) (φ : ℤ) : Prop := ∀ h q : ℕ, 2^(h+24) ≤ tanV r.flip φ → tanV r.flip φ < 2^(h+25) →
  allow r.c r.ext (tanV r.flip φ) ≤ |tanV r.flip φ - (2*q+1)*2^h| ∧ 2*allow r.c r.ext (tanV r.flip φ) ≤ 2^h

theorem ang_add (flip : Bool) (φ δ : ℤ) : ang flip (φ+δ) = ang flip φ + δ/2^331 := by
  unfold ang; push_cast; cases flip <;> simp <;> ring

theorem tan_sum {a b : ℝ} (ha : cos a ≠ 0) (hb : cos b ≠ 0) : tan (a+b) = (tan a + tan b)/(1 - tan a*tan b) := by
  have e : (tan a + tan b)/(1 - tan a*tan b) = ((tan a + tan b)*(cos a*cos b))/((1 - tan a*tan b)*(cos a*cos b)) :=
    (mul_div_mul_right _ _ (mul_ne_zero ha hb)).symm
  rw [e, tan_eq_sin_div_cos (a+b), sin_add, cos_add]
  congr 1 <;> rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] <;> field_simp

/-- The tangent at the centre. -/
theorem tanG_spec {r : Arc} {φ : ℤ} {f : ℕ → Bool} (ok : tanG r φ.toNat f = true) : ∃ T : ℕ, f T = true ∧ 1 ≤ T ∧ T < 2^r.top ∧
    0 < tan (ang r.flip φ) ∧ |(T:ℝ)/2^110 - tan (ang r.flip φ)| ≤ tan (ang r.flip φ)/2^60 := by
  unfold tanG at ok
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  obtain ⟨⟨lo, hi⟩, ok⟩ := ok
  change 2^300 ≤ cond r.flip (P-φ.toNat) φ.toNat at lo
  change cond r.flip (P-φ.toNat) φ.toNat ≤ 2^333/5 at hi
  have big : 2^333/5 < P := by decide +kernel
  have eq : tanS r.flip (side r.flip φ.toNat) = tan (ang r.flip φ) := by
    unfold tanS side ang
    cases h : r.flip with
    | false =>
      rw [h] at lo; simp only [Bool.cond_false] at lo ⊢
      have : ((φ.toNat : ℕ) : ℝ) = φ := by exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((φ.toNat : ℕ) : ℤ) = φ)
      rw [this, tan_eq_sin_div_cos]
    | true =>
      rw [h] at lo hi; simp only [Bool.cond_true] at lo hi ⊢
      have p0 : 0 ≤ φ := by by_contra c; have : φ.toNat = 0 := by omega
                            rw [this] at hi; omega
      have : ((φ.toNat : ℕ) : ℝ) = φ := by exact_mod_cast (Int.toNat_of_nonneg p0 : ((φ.toNat : ℕ) : ℤ) = φ)
      rw [Nat.cast_sub (by omega), this, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  have s0 : (1:ℝ)/2^32 ≤ side r.flip φ.toNat := by
    unfold side
    have : ((2^300 : ℕ) : ℝ) ≤ ((cond r.flip (P-φ.toNat) φ.toNat : ℕ) : ℝ) := by exact_mod_cast lo
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ this
    norm_num
  have s1 : side r.flip φ.toNat ≤ 4/5 := by
    unfold side
    have : ((cond r.flip (P-φ.toNat) φ.toNat*5 : ℕ) : ℝ) ≤ ((2^333 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le (by decide)).mp hi
    rw [div_le_iff₀ (by positivity)]
    push_cast at this
    linarith [show (2:ℝ)^333 = 4*2^331 by norm_num]
  obtain ⟨T, hT, near⟩ := tanF_spec series_ok ok s0 s1
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hT
  obtain ⟨⟨T0, T1⟩, hT⟩ := hT
  rw [eq] at near
  generalize tan (ang r.flip φ) = p at *
  have p0 : 0 ≤ p := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans near) (by norm_num)
  have near' : |(T:ℝ)/2^110 - p| ≤ p/2^60 := near.trans (by
    rw [div_eq_mul_one_div p, mul_comm p]; exact mul_le_mul_of_nonneg_right (by norm_num) p0)
  refine ⟨T, hT, T0, T1, lt_of_le_of_ne p0 fun h => ?_, near'⟩
  rw [← h, sub_zero, zero_div] at near'
  have : (0:ℝ) < T := by exact_mod_cast T0
  have : (0:ℝ) < T/2^110 := by positivity
  exact absurd ((le_abs_self _).trans near') (not_le.mpr this)

/-- A small error of the tangent at the centre moves the tangent of the lane only a little. -/
theorem centre_shift {p q τ : ℝ} (p0 : 0 < p) (h : |q - p| ≤ p/2^60) (hτ : |τ| ≤ 1/50) (hq : |q*τ| ≤ 17/64) :
    |(p+τ)/(1-p*τ) - (q+τ)/(1-q*τ)| ≤ p/2^58 ∧ 1 + ((p+τ)/(1-p*τ))^2 ≤ 2*(1+q^2) ∧ p ≤ 1.01*q := by
  have h' := abs_le.mp h
  have pq : p ≤ 1.001*q := by linarith
  have q0 : 0 < q := by linarith
  have pτ : |p*τ| ≤ 0.266 := by
    rw [abs_mul, abs_of_pos q0] at hq
    rw [abs_mul, abs_of_pos p0]
    calc p*|τ| ≤ 1.001*q*|τ| := mul_le_mul_of_nonneg_right pq (abs_nonneg _)
      _ = 1.001*(q*|τ|) := by ring
      _ ≤ 1.001*(17/64) := by gcongr
      _ ≤ _ := by norm_num
  have u0 : 0.734 ≤ 1-p*τ := by linarith [(abs_le.mp pτ).2]
  have w0 : 0.734 ≤ 1-q*τ := by linarith [(abs_le.mp hq).2]
  have u : 0 < 1-p*τ := by linarith
  have w : 0 < 1-q*τ := by linarith
  have τ2 : τ^2 ≤ 1/2500 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
  refine ⟨?_, ?_, by linarith⟩
  · have e : (p+τ)/(1-p*τ) - (q+τ)/(1-q*τ) = -(q-p)*(1+τ^2)/((1-p*τ)*(1-q*τ)) := by
      rw [div_sub_div _ _ u.ne' w.ne']; congr 1; ring
    rw [e, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos u w), abs_of_pos (by positivity : 0 < 1+τ^2), div_le_iff₀ (mul_pos u w)]
    have uw : 0.5 ≤ (1-p*τ)*(1-q*τ) := by nlinarith
    calc |q-p| * (1+τ^2) ≤ p/2^60*(1+1/2500) := by gcongr
      _ ≤ p/2^58*0.5 := by linarith
      _ ≤ _ := by gcongr
  · have e : 1 + ((p+τ)/(1-p*τ))^2 = (1+p^2)*(1+τ^2)/(1-p*τ)^2 := by
      have : 1 + (p+τ)^2/(1-p*τ)^2 = ((1-p*τ)^2 + (p+τ)^2)/(1-p*τ)^2 := by rw [add_div, div_self (pow_ne_zero 2 u.ne')]
      rw [div_pow, this]; congr 1; ring
    rw [e, div_le_iff₀ (by positivity)]
    have u2 : 0.5387 ≤ (1-p*τ)^2 := by nlinarith
    have p2 : 1+p^2 ≤ 1.003*(1+q^2) := by nlinarith
    calc (1+p^2)*(1+τ^2) ≤ 1.003*(1+q^2)*(1+1/2500) := by gcongr
      _ ≤ 2*(1+q^2)*0.5387 := by nlinarith [sq_nonneg q]
      _ ≤ _ := by gcongr

/-- One lane: `Y` is its tangent, `2^m` corresponds to `2^110`. -/
theorem lane_near {T m η L c1 c' err bias w1 z bud ext t : ℕ} {p τ y Y : ℝ} {G : ℤ} (m0 : 80 ≤ m) (T1 : T < 2^(m+1)) (p0 : 0 < p)
    (hp : |(T:ℝ)/2^110 - p| ≤ p/2^60) (hT : T ≤ 2^(110+η)) (hy : y = 2^η*τ) (y1 : |y| ≤ 17/64) (hη : 4 ≤ η) (yw : 2^54*|y| ≤ (w1:ℝ) + 2)
    (hc1 : c1 = (2^220+T*T)/2^54) (hz : 2^54*(17/64:ℝ)^(1+L) ≤ z) (hL : L ≤ 15)
    (hc' : ((2^220+(T:ℝ)*T)/2^54)*((T:ℝ)/2^(110+η))^L ≤ c' + ((1:ℕ) + L))
    (hG : |(G:ℝ) - (full (m+η) (T/2^(110+η)) y ((2^220+(T:ℝ)*T)/2^54) 1 - full (m+η) (T/2^(110+η)) y (((2^220+(T:ℝ)*T)/2^54)*((T:ℝ)/2^(110+η))^L) (1+L))| ≤
      (err:ℝ) + L*2^55)
    (hG2 : |(G:ℝ)| ≤ (bias:ℝ)*(2^54*|y|) + err) (hb : bias ≤ 2^58)
    (hbud : err + (c'/2^(m+η)+1)*(2*z) + (ext*c1/2^(m+53) + 2^64) ≤ bud) (ht : t = T*2^110/2^m) (hY : Y = (p+τ)/(1-p*τ)) :
    |Y*2^220/2^m - (t+G)| + (ext*(1+Y^2)+1)*2^110/2^m ≤ (bud:ℝ) ∧ |Y*2^220/2^m - t| < (bias:ℝ)*w1 + 2*bud ∧ |(G:ℝ)| ≤ (bias:ℝ)*w1 + 2*bud := by
  have M : (0:ℝ) < 2^m := by positivity
  have M80 : (2:ℝ)^80 ≤ 2^m := pow_le_pow_right₀ (by norm_num) m0
  have H : (0:ℝ) < 2^η := by positivity
  have H16 : (16:ℝ) ≤ 2^η := by
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hη
  have τ1 : |τ| ≤ 1/50 := by
    rw [hy, abs_mul, abs_of_pos H] at y1
    nlinarith [abs_nonneg τ]
  obtain ⟨q, hq⟩ : ∃ q, q = (T:ℝ)/2^110 := ⟨_, rfl⟩
  have Tq : (T:ℝ) = 2^110*q := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have ρq : (T:ℝ)/2^(110+η) = q/2^η := by rw [hq, pow_add]; field_simp
  have ρ1 : q/2^η ≤ 1 := by rw [← ρq, div_le_one (by positivity)]; exact_mod_cast hT
  have ρy : q/2^η*y = q*τ := by rw [hy]; field_simp
  have qτ : |q*τ| ≤ 17/64 := by
    rw [← ρy, abs_mul, abs_of_nonneg (by positivity)]
    calc q/2^η*|y| ≤ 1*(17/64) := by gcongr
      _ = _ := one_mul _
  have w0 : 47/64 ≤ 1-q*τ := by linarith [(abs_le.mp qτ).2]
  have Ce : (2^220+(T:ℝ)*T)/2^54 = 2^166*(1+q^2) := by rw [Tq]; ring
  have hc1' : 2^166*(1+q^2) ≤ (c1:ℝ) + 1 := by
    have := (floor_two (2^220+T*T) 54).2
    rw [← hc1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Ce] at this; exact this
  have ht' : (t:ℝ) ≤ q*2^220/2^m ∧ q*2^220/2^m ≤ t + 1 := by
    have := floor_two (T*2^110) m
    rw [← ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (T:ℝ)*2^110/2^m = q*2^220/2^m := by rw [Tq]; ring
    rwa [e] at this
  rw [← hq] at hp
  obtain ⟨s1, s2, s3⟩ := centre_shift p0 hp τ1 qτ
  rw [← hY] at s1 s2
  rw [Ce, ρq] at hc' hG
  -- the geometric series
  have f1 : full (m+η) (q/2^η) y (2^166*(1+q^2)) 1 = ((q+τ)/(1-q*τ) - q)*2^220/2^m := by
    have nz : 1-q*τ ≠ 0 := by linarith
    unfold full; rw [ρy, hy, pow_add]; field_simp; ring
  have f2 : |full (m+η) (q/2^η) y (2^166*(1+q^2)*(q/2^η)^L) (1+L)| ≤ ((c'/2^(m+η) : ℕ) + 1)*(2*z) := by
    have fl := (floor_two c' (m+η)).2
    have S16 : (2:ℝ)^8 ≤ 2^(m+η) := pow_le_pow_right₀ (by norm_num) (by omega)
    have L15 : (L:ℝ) ≤ 15 := by exact_mod_cast hL
    have F0 : (0:ℝ) ≤ ((c'/2^(m+η) : ℕ):ℝ) := Nat.cast_nonneg _
    have a1 : 2^166*(1+q^2)*(q/2^η)^L/2^(m+η) ≤ ((c'/2^(m+η) : ℕ):ℝ) + 1 + 1/16 := by
      have b1 : 2^166*(1+q^2)*(q/2^η)^L/2^(m+η) ≤ (c' + 16)/2^(m+η) := by gcongr; push_cast at hc'; linarith
      have b2 : (16:ℝ)/2^(m+η) ≤ 1/16 := by rw [div_le_iff₀ (by positivity)]; linarith
      rw [add_div] at b1; linarith
    have a2 : 2^54*|y|^(1+L) ≤ z := le_trans (by gcongr) hz
    unfold full
    rw [ρy, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2^166*(1+q^2)*(q/2^η)^L/2^(m+η)),
      abs_of_pos (by positivity : (0:ℝ) < 2^54), abs_pow, abs_of_pos (by linarith : 0 < 1-q*τ), div_le_iff₀ (by linarith)]
    have z0 : (0:ℝ) ≤ z := Nat.cast_nonneg _
    generalize ((c'/2^(m+η) : ℕ):ℝ) = F at *
    calc _ ≤ (F+1+1/16)*z := by gcongr
      _ ≤ (F+1)*(2*z)*(47/64) := by nlinarith [mul_nonneg F0 z0]
      _ ≤ _ := by gcongr
  rw [f1] at hG
  generalize full (m+η) (q/2^η) y (2^166*(1+q^2)*(q/2^η)^L) (1+L) = rem at *
  -- the errors
  have K0 : (0:ℝ) < 2^220/2^m := by positivity
  have Kq : q*2^220/2^m ≤ 2^111 := by
    rw [div_le_iff₀ M]
    have : (T:ℝ) ≤ 2^(m+1) := by exact_mod_cast T1.le
    rw [Tq, pow_succ (2:ℝ) m] at this
    linarith [show (2:ℝ)^220 = 2^110*2^110 by norm_num, show (2:ℝ)^111 = 2*2^110 by norm_num]
  have d1 : |Y*2^220/2^m - (q+τ)/(1-q*τ)*2^220/2^m| ≤ 2^54 := by
    have : Y*2^220/2^m - (q+τ)/(1-q*τ)*2^220/2^m = (Y - (q+τ)/(1-q*τ))*(2^220/2^m) := by ring
    rw [this, abs_mul, abs_of_pos K0]
    calc |Y - (q+τ)/(1-q*τ)| * (2^220/2^m) ≤ (1.01*q)/2^58*(2^220/2^m) := by gcongr; exact s1.trans (by gcongr)
      _ = 1.01/2^58*(q*2^220/2^m) := by ring
      _ ≤ 1.01/2^58*2^111 := by gcongr
      _ ≤ _ := by norm_num
  have E : 7*(ext*(1+q^2)*2^110/2^m) ≤ ((ext*c1/2^(m+53) : ℕ):ℝ) + 1 := by
    have fl := (floor_two (ext*c1) (m+53)).2
    have x0 : (0:ℝ) ≤ ext := Nat.cast_nonneg _
    have a1 : (ext:ℝ)*(2^166*(1+q^2))/2^(m+53) ≤ (ext:ℝ)*(c1+1)/2^(m+53) := by gcongr
    have a2 : (ext:ℝ)*(2^166*(1+q^2))/2^(m+53) = 8*(ext*(1+q^2)*2^110/2^m) := by rw [pow_add]; field_simp; ring
    have a3 : (ext:ℝ)/2^(m+53) ≤ ext*(1+q^2)*2^110/2^m := by
      rw [pow_add, ← div_div]
      calc (ext:ℝ)/2^m/2^53 ≤ ext/2^m := div_le_self (by positivity) (by norm_num)
        _ = ext*1*1/2^m := by ring
        _ ≤ _ := by gcongr; linarith [sq_nonneg q]; norm_num
    have a4 : (ext:ℝ)*(c1+1)/2^(m+53) = ext*c1/2^(m+53) + ext/2^(m+53) := by ring
    rw [a2, a4] at a1
    rw [Nat.cast_mul] at fl
    linarith
  have E2 : (ext*(1+Y^2)+1)*2^110/2^m ≤ 2*(ext*(1+q^2)*2^110/2^m) + 2^30 := by
    have a1 : (ext:ℝ)*(1+Y^2)*2^110/2^m ≤ ext*(2*(1+q^2))*2^110/2^m := by gcongr
    have a2 : (2:ℝ)^110/2^m ≤ 2^30 := by rw [div_le_iff₀ M]; linarith [show (2:ℝ)^110 = 2^30*2^80 by norm_num]
    have a3 : (ext*(1+Y^2)+1)*2^110/2^m = (ext:ℝ)*(1+Y^2)*2^110/2^m + 2^110/2^m := by ring
    have a4 : (ext:ℝ)*(2*(1+q^2))*2^110/2^m = 2*(ext*(1+q^2)*2^110/2^m) := by ring
    linarith
  have E0 : (0:ℝ) ≤ ext*(1+q^2)*2^110/2^m := by positivity
  have hbud' : (err:ℝ) + (((c'/2^(m+η) : ℕ):ℝ)+1)*(2*z) + (((ext*c1/2^(m+53) : ℕ):ℝ) + 2^64) ≤ bud := by exact_mod_cast hbud
  have hb' : (bias:ℝ) ≤ 2^58 := by exact_mod_cast hb
  have b0 : (0:ℝ) ≤ bias := Nat.cast_nonneg _
  have L15 : (L:ℝ) ≤ 15 := by exact_mod_cast hL
  have r0 := (abs_nonneg rem).trans f2
  have G1 : |(G:ℝ)| ≤ bias*w1 + 2^59 + err := by
    refine hG2.trans ?_
    have := mul_le_mul_of_nonneg_left yw b0
    linarith
  have e3 : ((q+τ)/(1-q*τ) - q)*2^220/2^m = (q+τ)/(1-q*τ)*2^220/2^m - q*2^220/2^m := by ring
  rw [e3] at hG
  generalize (((c'/2^(m+η) : ℕ):ℝ)+1)*(2*z) = Rz at *
  generalize ((ext*c1/2^(m+53) : ℕ):ℝ) = e1 at *
  generalize (ext:ℝ)*(1+q^2)*2^110/2^m = E' at *
  generalize (ext*(1+Y^2)+1)*2^110/2^m = E'' at *
  generalize (q+τ)/(1-q*τ)*2^220/2^m = Vq at *
  generalize q*2^220/2^m = Kq' at *
  generalize Y*2^220/2^m = V at *
  have g1 := abs_le.mp hG; have g2 := abs_le.mp f2; have g3 := abs_le.mp d1; have g4 := abs_le.mp G1
  have N : |V - (t+G)| ≤ err + Rz + 15*2^55 + 2^54 + 1 := by rw [abs_le]; constructor <;> linarith
  have err0 : (0:ℝ) ≤ err := Nat.cast_nonneg _
  have e0 : (0:ℝ) ≤ e1 + 1 := by linarith
  have N' := abs_le.mp N
  refine ⟨by linarith, ?_, by linarith⟩
  rw [abs_lt]; constructor <;> linarith

end AsIfReal.Tanf
