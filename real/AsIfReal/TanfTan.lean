import AsIfReal.TrigPi
import AsIf.MathCore.TanfTan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
The tangent of one angle in fixed point: the relative error of `tanF`.
-/

namespace AsIfReal.Tanf
open AsIf.Tanf AsIf.EFT.Lane AsIf.Trig AsIf.Sweep AsIfReal Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-- `1 - y/c1*(1 - y/c2*(...))`. -/
noncomputable def tay (y : ℝ) : List ℕ → ℝ
  | [] => 1
  | c::l => 1 - y*tay y l/c

theorem fl (a : ℕ) {b : ℕ} (h : 0 < b) : ((a/b : ℕ) : ℝ) ≤ (a:ℝ)/(b:ℝ) ∧ (a:ℝ)/(b:ℝ) ≤ ((a/b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast h), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) h).le

/-- A shifted number in units of `2^-m`. -/
theorem sh (a n m : ℕ) {x : ℝ} (hx : (a:ℝ)/2^n/2^m = x) : ((a/2^n : ℕ) : ℝ)/2^m ≤ x ∧ x ≤ ((a/2^n : ℕ) : ℝ)/2^m + 1/2^m := by
  have h := fl a (b := 2^n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← hx, ← add_div]
  exact ⟨by gcongr; exact h.1, by gcongr; exact h.2⟩

theorem one_units (m : ℕ) : ((2^m : ℕ) : ℝ)/2^m = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

theorem horn_near {y δ : ℝ} {z : ℕ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (hz : |(z:ℝ)/2^120 - y| ≤ δ) (z1 : z ≤ 2^120) (l : List ℕ) (h2 : ∀ c ∈ l, 2 ≤ c) :
    |((horn z (l.map (· * 2^120)) : ℕ) : ℝ)/2^120 - tay y l| ≤ δ + 2/2^120 ∧ 1/2 ≤ tay y l ∧ tay y l ≤ 1 ∧ horn z (l.map (· * 2^120)) ≤ 2^120 := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hz
  induction l with
  | nil =>
    change |((2^120 : ℕ) : ℝ)/2^120 - 1| ≤ _ ∧ 1/2 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 ∧ 2^120 ≤ 2^120
    refine ⟨?_, by norm_num, le_rfl, le_rfl⟩
    refine (le_of_eq ?_).trans (by positivity : (0:ℝ) ≤ _)
    rw [one_units]; norm_num
  | cons c l ih =>
    obtain ⟨n1, t0, t1, w1⟩ := ih fun c hc => h2 c (List.mem_cons_of_mem _ hc)
    have c2 : 2 ≤ c := h2 c List.mem_cons_self
    change |((2^120 - z*horn z (l.map (· * 2^120))/(c*2^120) : ℕ) : ℝ)/2^120 - (1 - y*tay y l/c)| ≤ _ ∧ 1/2 ≤ 1 - y*tay y l/c ∧ 1 - y*tay y l/c ≤ 1 ∧
      2^120 - z*horn z (l.map (· * 2^120))/(c*2^120) ≤ 2^120
    clear ih
    generalize horn z (l.map (· * 2^120)) = w at *
    generalize tay y l = t at *
    have cr : (2:ℝ) ≤ c := by exact_mod_cast c2
    have p : (0:ℝ) < c := by linarith
    have q0 : 0 ≤ y*t := mul_nonneg y0 (by linarith)
    have q1 : y*t ≤ 1 := by nlinarith
    have q2 : y*t/c ≤ 1/2 := by rw [div_le_iff₀ p]; linarith
    have q3 : 0 ≤ y*t/c := div_nonneg q0 p.le
    refine ⟨?_, by linarith, by linarith, Nat.sub_le _ _⟩
    have wr : (w:ℝ)/2^120 ≤ 1 := by rw [← one_units 120]; gcongr
    have small : z*w/(c*2^120) ≤ 2^120 := by
      refine Nat.div_le_of_le_mul ?_
      calc z*w ≤ 2^120*2^120 := Nat.mul_le_mul z1 w1
        _ ≤ c*2^120*2^120 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.cast_sub small]
    have f := fl (z*w) (b := c*2^120) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f
    generalize ((z*w/(c*2^120) : ℕ) : ℝ) = q at *
    set Z : ℝ := z/2^120 with hZ
    set W : ℝ := w/2^120 with hW
    have W0 : 0 ≤ W := by positivity
    have e : ((z:ℝ)*w/(c*2^120))/2^120 = Z*W/c := by rw [hZ, hW]; field_simp
    have g1 : q/2^120 ≤ Z*W/c := by rw [← e]; gcongr; exact f.1
    have g2 : Z*W/c ≤ q/2^120 + 1/2^120 := by rw [← e, ← add_div]; gcongr; exact f.2
    have d : |Z*W - y*t| ≤ 2*δ + 2/2^120 := by
      have : Z*W - y*t = (Z-y)*W + y*(W-t) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg W0, abs_of_nonneg y0]
      have h1 : |Z-y| * W ≤ δ*1 := mul_le_mul hz wr W0 δ0
      have h2 : y * |W-t| ≤ 1*(δ + 2/2^120) := mul_le_mul y1 n1 (abs_nonneg _) (by norm_num)
      linarith
    have d' : |Z*W/c - y*t/c| ≤ δ + 1/2^120 := by
      rw [← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p]
      have k0 : (0:ℝ) ≤ δ + 1/2^120 := by positivity
      have := mul_le_mul_of_nonneg_left cr k0
      have e2 : (δ + 1/2^120)*2 = 2*δ + 2/2^120 := by ring
      linarith
    rw [sub_div, one_units]
    have a := abs_le.mp d'
    have k : (2:ℝ)/2^120 = 1/2^120 + 1/2^120 := by ring
    rw [abs_le]; constructor <;> linarith

/-- A quotient of two numbers that are known with a relative error. -/
theorem ratio_near {a a0 b b0 α β : ℝ} (ha : |a - a0| ≤ α*a0) (hb : |b - b0| ≤ β*b0) (a0' : 0 < a0) (b0' : 0 < b0) (β1 : β ≤ 1/2^20) :
    0 < b ∧ |a/b - a0/b0| ≤ 1.01*(α+β)*(a0/b0) := by
  have α0 : 0 ≤ α := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha) a0'
  have β0 : 0 ≤ β := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) b0'
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have bl : (1-1/2^20)*b0 ≤ b := by nlinarith
  have bp : 0 < b := lt_of_lt_of_le (by positivity) bl
  refine ⟨bp, ?_⟩
  have e : a/b - a0/b0 = ((a-a0)*b0 - a0*(b-b0))/(b*b0) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos bp b0'), div_le_iff₀ (mul_pos bp b0')]
  have n : |(a-a0)*b0 - a0*(b-b0)| ≤ (α+β)*(a0*b0) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos b0', abs_of_pos a0']
    have := mul_le_mul_of_nonneg_right ha b0'.le
    have := mul_le_mul_of_nonneg_left hb a0'.le
    linarith
  refine n.trans ?_
  have e2 : 1.01*(α+β)*(a0/b0)*(b*b0) = (α+β)*a0*(1.01*b) := by field_simp
  rw [e2]
  have : b0 ≤ 1.01*b := by linarith [mul_le_mul_of_nonneg_left bl (show (0:ℝ) ≤ 1.01 by norm_num), show (1:ℝ)*b0 ≤ 1.01*((1-1/2^20)*b0) by rw [← mul_assoc]; gcongr; norm_num]
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ (α+β)*a0 by positivity)
  linarith

/-- The two lists give the cosine and the sine with the relative error `ε`. -/
structure Series (cs sn : List ℕ) (ε : ℝ) : Prop where
  cos : ∃ l : List ℕ, cs = l.map (· * 2^120) ∧ (∀ c ∈ l, 2 ≤ c) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 4/5 → |tay (x^2) l - Real.cos x| ≤ ε
  sin : ∃ l : List ℕ, sn = l.map (· * 2^120) ∧ (∀ c ∈ l, 2 ≤ c) ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 4/5 → |x*tay (x^2) l - Real.sin x| ≤ ε*x
  small : ε ≤ 1/2^30

/-- The angle whose tangent or inverse tangent is computed. -/
noncomputable def side (flip : Bool) (φ : ℕ) : ℝ := ((cond flip (P-φ) φ : ℕ) : ℝ)/2^331

/-- `tan`, or its inverse. -/
noncomputable def tanS (flip : Bool) (θ : ℝ) : ℝ := cond flip (Real.cos θ/Real.sin θ) (Real.sin θ/Real.cos θ)

theorem tanF_spec {cs sn : List ℕ} {ε : ℝ} (hs : Series cs sn ε) {flip : Bool} {φ : ℕ} {f : ℕ → Bool} (ok : tanF cs sn flip φ f = true)
    (lo : 1/2^32 ≤ side flip φ) (hi : side flip φ ≤ 4/5) :
    ∃ T : ℕ, f T = true ∧ |(T:ℝ)/2^110 - tanS flip (side flip φ)| ≤ (4*ε + 1/2^76)*tanS flip (side flip φ) := by
  unfold tanF at ok
  unfold side at *
  rw [forceNat_eq] at ok
  change forceNat (Nat.shiftRight (cond flip (P-φ) φ) 211) _ = true at ok
  generalize cond flip (P-φ) φ = t at *
  simp only [forceNat_eq] at ok
  set θ : ℝ := (t:ℝ)/2^331
  have θ0 : 0 < θ := lt_of_lt_of_le (by positivity) lo
  have u0 : (0:ℝ) < 1/2^120 := by positivity
  have ε0 : 0 ≤ ε := by
    obtain ⟨l, -, -, h⟩ := hs.cos
    exact (abs_nonneg _).trans (h 0 le_rfl (by norm_num))
  -- the angle in units of 2^-120
  have hp : Nat.shiftRight t 211 = t/2^211 := Nat.shiftRight_eq_div_pow _ _
  rw [hp] at ok
  have ps := sh t 211 120 (x := θ) (by rw [div_div, ← pow_add])
  obtain ⟨p1, p2⟩ := ps
  generalize t/2^211 = p at *
  set Pr : ℝ := (p:ℝ)/2^120
  have Pr0 : 0 ≤ Pr := by positivity
  have pn : p ≤ 2^120 := by
    have : (p:ℝ) ≤ 2^120 := by
      have : (p:ℝ)/2^120 ≤ 1 := p1.trans (hi.trans (by norm_num))
      rwa [div_le_one (by positivity)] at this
    exact_mod_cast this
  -- its square
  have hz : Nat.shiftRight (Nat.mul p p) 120 = p*p/2^120 := Nat.shiftRight_eq_div_pow _ _
  rw [hz] at ok
  have z1 : p*p/2^120 ≤ 2^120 := Nat.div_le_of_le_mul (Nat.mul_le_mul pn pn)
  have zn : |((p*p/2^120 : ℕ) : ℝ)/2^120 - θ^2| ≤ 3/2^120 := by
    obtain ⟨a1, a2⟩ := sh (p*p) 120 120 (x := Pr*Pr) (by rw [Nat.cast_mul, div_mul_div_comm, div_div])
    have a3 : θ^2 - Pr*Pr ≤ 2*(1/2^120) := by
      have h1 : θ - Pr ≤ 1/2^120 := by linarith
      have h2 : θ + Pr ≤ 2 := by linarith
      have : θ^2 - Pr*Pr = (θ+Pr)*(θ-Pr) := by ring
      rw [this]
      exact mul_le_mul h2 h1 (by linarith) (by norm_num)
    have a4 : Pr*Pr ≤ θ^2 := by rw [sq]; exact mul_le_mul p1 p1 Pr0 θ0.le
    rw [abs_le]; constructor <;> linarith [show (3:ℝ)/2^120 = 3*(1/2^120) by ring]
  generalize p*p/2^120 = z at *
  have y0 : 0 ≤ θ^2 := by positivity
  have y1 : θ^2 ≤ 1 := by nlinarith
  obtain ⟨cl, hc, c2, cn⟩ := hs.cos
  obtain ⟨sl, hs', s2, sn'⟩ := hs.sin
  obtain ⟨c3, c4, c5, c6⟩ := horn_near y0 y1 zn z1 cl c2
  obtain ⟨s3, s4, s5, s6⟩ := horn_near y0 y1 zn z1 sl s2
  rw [← hc] at c3 c6
  rw [← hs'] at s3 s6
  have cn := cn θ θ0.le hi
  have sn' := sn' θ θ0.le hi
  generalize horn z cs = c at *
  generalize horn z sn = h at *
  -- the cosine
  have cosl : 17/25 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have hC : |(c:ℝ)/2^120 - Real.cos θ| ≤ (3/2*ε + 1/2^110)*Real.cos θ := by
    have := (abs_sub_le ((c:ℝ)/2^120) (tay (θ^2) cl) (Real.cos θ)).trans (add_le_add c3 cn)
    refine this.trans ?_
    have k : (3:ℝ)/2^120 + 2/2^120 ≤ 1/2^110*(17/25) := by norm_num
    nlinarith
  -- the sine
  have sinl : 9/10*θ*(98/100) ≤ Real.sin θ := by
    have := (Real.sin_gt_sub_cube θ0).le
    have q : θ^2 ≤ 16/25 := by nlinarith
    have q2 := mul_le_mul_of_nonneg_left q θ0.le
    have q3 : θ^3 = θ*θ^2 := by ring
    linarith
  have hq : Nat.shiftRight (Nat.mul p h) 120 = p*h/2^120 := Nat.shiftRight_eq_div_pow _ _
  rw [hq] at ok
  have hS : |((p*h/2^120 : ℕ) : ℝ)/2^120 - Real.sin θ| ≤ (6/5*ε + 1/2^84)*Real.sin θ := by
    set H : ℝ := (h:ℝ)/2^120
    have H1 : H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast s6)
    have H0 : 0 ≤ H := by positivity
    obtain ⟨a1, a2⟩ := sh (p*h) 120 120 (x := Pr*H) (by rw [Nat.cast_mul, div_mul_div_comm, div_div])
    have a3 : |Pr*H - θ*tay (θ^2) sl| ≤ 6/2^120 := by
      have e : Pr*H - θ*tay (θ^2) sl = (Pr-θ)*H + θ*(H - tay (θ^2) sl) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg H0, abs_of_pos θ0]
      have b1 : |Pr-θ| ≤ 1/2^120 := abs_le.mpr ⟨by linarith, by linarith⟩
      have b2 : |Pr-θ| * H ≤ 1/2^120*1 := mul_le_mul b1 H1 H0 (by positivity)
      have b3 : θ * |H - tay (θ^2) sl| ≤ 1*(3/2^120 + 2/2^120) := mul_le_mul (hi.trans (by norm_num)) s3 (abs_nonneg _) (by norm_num)
      refine (add_le_add b2 b3).trans (le_of_eq (by ring))
    have a4 := abs_le.mp a3
    have a5 := abs_le.mp sn'
    have k : (7:ℝ)/2^120 ≤ 7/2^88*θ := by
      calc (7:ℝ)/2^120 = 7/2^88*(1/2^32) := by rw [show (2:ℝ)^120 = 2^88*2^32 by rw [← pow_add]]; field_simp
        _ ≤ _ := by gcongr
    have k2 : 7/2^88*θ + ε*θ ≤ (6/5*ε + 1/2^84)*(9/10*θ*(98/100)) := by
      have : (0:ℝ) ≤ ε*θ := by positivity
      have e : (6/5*ε + 1/2^84)*(9/10*θ*(98/100)) = 5292/5000*(ε*θ) + 882/1000/2^84*θ := by ring
      rw [e]
      have : 7/2^88*θ ≤ 882/1000/2^84*θ := by gcongr ?_*θ; norm_num
      linarith
    have k3 := mul_le_mul_of_nonneg_left sinl (show (0:ℝ) ≤ 6/5*ε + 1/2^84 by positivity)
    have k4 : (7:ℝ)/2^120 = 6/2^120 + 1/2^120 := by ring
    rw [abs_le]; constructor <;> linarith
  generalize p*h/2^120 = s at *
  have sin0 : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) sinl
  have cos0 : 0 < Real.cos θ := by linarith
  have εs := hs.small
  have e1 : 3/2*ε + 1/2^110 ≤ 1/2^20 := by linarith [show (3:ℝ)/2*(1/2^30) + 1/2^110 ≤ 1/2^20 by norm_num]
  have e2 : 6/5*ε + 1/2^84 ≤ 1/2^20 := by linarith [show (6:ℝ)/5*(1/2^30) + 1/2^84 ≤ 1/2^20 by norm_num]
  -- a quotient of integers
  have quot {a b : ℕ} {v : ℝ} (b0 : 0 < (b:ℝ)/2^120) (hv : 1/2^33 ≤ v)
      (hq : |(a:ℝ)/2^120/((b:ℝ)/2^120) - v| ≤ 1.01*(3/2*ε + 1/2^110 + (6/5*ε + 1/2^84))*v) :
      |((a*2^110/b : ℕ) : ℝ)/2^110 - v| ≤ (4*ε + 1/2^76)*v := by
    have bp : (0:ℝ) < b := by
      by_contra n
      have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (show (0:ℝ) ≤ 2^120 by positivity)
      linarith
    have bn : 0 < b := by exact_mod_cast bp
    have r : (a:ℝ)/2^120/((b:ℝ)/2^120) = a/b := by field_simp
    rw [r] at hq
    have g := fl (a*2^110) bn
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_right_comm] at g
    have f1 : ((a*2^110/b : ℕ) : ℝ)/2^110 ≤ a/b := by rw [div_le_iff₀ (by positivity)]; exact g.1
    have f2 : (a:ℝ)/b ≤ ((a*2^110/b : ℕ) : ℝ)/2^110 + 1/2^110 := by rw [← add_div, le_div_iff₀ (by positivity)]; exact g.2
    have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
    have k : (1:ℝ)/2^110 ≤ 1/2^77*v := by
      calc (1:ℝ)/2^110 = 1/2^77*(1/2^33) := by rw [show (2:ℝ)^110 = 2^77*2^33 by rw [← pow_add]]; field_simp
        _ ≤ _ := by gcongr
    have k2 : 1.01*(3/2*ε + 1/2^110 + (6/5*ε + 1/2^84))*v ≤ (4*ε + 1/2^77)*v := by
      refine mul_le_mul_of_nonneg_right ?_ v0.le
      linarith [show (1.01:ℝ)*(1/2^110 + 1/2^84) ≤ 1/2^77 by norm_num]
    have k3 : (4*ε + 1/2^76)*v = (4*ε + 1/2^77)*v + 1/2^77*v := by ring
    have a := abs_le.mp hq
    rw [k3, abs_le]; constructor <;> linarith
  cases flip with
  | false =>
    refine ⟨_, ok, ?_⟩
    obtain ⟨b0, r⟩ := ratio_near hS hC sin0 cos0 e1
    unfold tanS
    rw [Bool.cond_false, Bool.cond_false, show Nat.shiftLeft s 110 = s*2^110 from Nat.shiftLeft_eq _ _]
    refine quot b0 ?_ (by rw [add_comm (3/2*ε + 1/2^110)]; exact r)
    rw [le_div_iff₀ cos0]
    have := Real.cos_le_one θ
    have : 1/2^33*Real.cos θ ≤ 1/2^33 := by nlinarith [show (0:ℝ) < 1/2^33 by positivity]
    refine this.trans (le_trans ?_ sinl)
    calc (1:ℝ)/2^33 ≤ 9/10*(1/2^32)*(98/100) := by norm_num
      _ ≤ _ := by gcongr
  | true =>
    refine ⟨_, ok, ?_⟩
    obtain ⟨b0, r⟩ := ratio_near hC hS cos0 sin0 e2
    unfold tanS
    rw [Bool.cond_true, Bool.cond_true, show Nat.shiftLeft c 110 = c*2^110 from Nat.shiftLeft_eq _ _]
    refine quot b0 ?_ r
    rw [le_div_iff₀ sin0]
    have := Real.sin_le_one θ
    calc (1:ℝ)/2^33*Real.sin θ ≤ 1/2^33*1 := by gcongr
      _ ≤ 17/25 := by norm_num
      _ ≤ _ := cosl

/-! ### The list with ten terms -/

def cosC : List ℕ := [2, 12, 30, 56, 90, 132, 182, 240, 306, 380]
def sinC : List ℕ := [6, 20, 42, 72, 110, 156, 210, 272, 342, 420]

theorem tay_cos (x : ℝ) : tay (x^2) cosC = series true 21 x := by
  simp only [tay, cosC, series, Finset.sum_range_succ, Finset.sum_range_zero, coeff, Nat.factorial]
  norm_num
  ring

theorem tay_sin (x : ℝ) : x*tay (x^2) sinC = series false 22 x := by
  simp only [tay, sinC, series, Finset.sum_range_succ, Finset.sum_range_zero, coeff, Nat.factorial]
  norm_num
  ring

theorem lists : cosL = cosC.map (· * 2^120) ∧ sinL = sinC.map (· * 2^120) := by decide +kernel

theorem series_ok : Series cosL sinL (1/2^64) := by
  refine ⟨⟨cosC, lists.1, by decide, fun x x0 x1 => ?_⟩, ⟨sinC, lists.2, by decide, fun x x0 x1 => ?_⟩, by norm_num⟩
  · rw [tay_cos, abs_sub_comm]
    have t := trig_near true (x := x) (n := 21) (by rw [abs_of_nonneg x0, div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine t.trans ?_
    rw [abs_of_nonneg x0]
    calc x^21/((Nat.factorial 21 : ℕ) : ℝ)*2 ≤ (4/5)^21/((Nat.factorial 21 : ℕ) : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  · rw [tay_sin, abs_sub_comm]
    have t := trig_near false (x := x) (n := 22) (by rw [abs_of_nonneg x0, div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine t.trans ?_
    rw [abs_of_nonneg x0, pow_succ]
    calc x^21*x/((Nat.factorial 22 : ℕ) : ℝ)*2 = x^21/((Nat.factorial 22 : ℕ) : ℝ)*2*x := by ring
      _ ≤ (4/5)^21/((Nat.factorial 22 : ℕ) : ℝ)*2*x := by gcongr
      _ ≤ _ := by gcongr; norm_num [Nat.factorial]

end AsIfReal.Tanf
