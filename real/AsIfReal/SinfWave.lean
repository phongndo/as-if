import AsIfReal.TanfTan
import AsIfReal.BesselJScan
import AsIf.MathCore.SinfWaves

/-!
The sine and the cosine of one angle in fixed point: the errors of `wave` and `both`.
-/

namespace AsIfReal.Sinf
open AsIf.Sinf AsIf.EFT.Lane AsIf.Trig AsIf.Sweep AsIfReal AsIfReal.Tanf Real
open AsIf.Tanf (P horn cosL sinL)

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-- The numbers of `wave`. -/
noncomputable def sinN (t : ℕ) : ℕ := t/2^211*horn (t/2^211*(t/2^211)/2^120) sinL/2^120
noncomputable def cosN (t : ℕ) : ℕ := horn (t/2^211*(t/2^211)/2^120) cosL

theorem wave_eq (t : ℕ) (f : ℕ → ℕ → Bool) : wave t f = f (sinN t) (cosN t) := by
  have h (a n : ℕ) : Nat.shiftRight a n = a/2^n := Nat.shiftRight_eq_div_pow _ _
  unfold wave
  simp only [forceNat_eq, h]
  rfl

/-- The errors, from the errors `ε` of the Taylor polynomials. -/
theorem wave_near {t : ℕ} {ε : ℝ} (hi : (t:ℝ)/2^331 ≤ 4/5) (hc : |tay (((t:ℝ)/2^331)^2) cosC - cos (t/2^331)| ≤ ε)
    (hs : |(t:ℝ)/2^331*tay (((t:ℝ)/2^331)^2) sinC - sin (t/2^331)| ≤ ε*(t/2^331)) :
    |(sinN t:ℝ)/2^120 - sin (t/2^331)| ≤ ε*(t/2^331) + 7/2^120 ∧ |(cosN t:ℝ)/2^120 - cos (t/2^331)| ≤ ε + 5/2^120 ∧ sinN t ≤
        2^120 ∧ cosN t ≤ 2^120 := by
  set θ : ℝ := (t:ℝ)/2^331
  have θ0 : 0 ≤ θ := by positivity
  obtain ⟨p1, p2⟩ := sh t 211 120 (x := θ) (by rw [div_div, ← pow_add])
  unfold sinN cosN
  generalize t/2^211 = p at *
  set Pr : ℝ := (p:ℝ)/2^120
  have Pr0 : 0 ≤ Pr := by positivity
  have pn : p ≤ 2^120 := by
    have : (p:ℝ) ≤ 2^120 := by
      have : (p:ℝ)/2^120 ≤ 1 := p1.trans (hi.trans (by norm_num))
      rwa [div_le_one (by positivity)] at this
    exact_mod_cast this
  have z1 : p*p/2^120 ≤ 2^120 := Nat.div_le_of_le_mul (Nat.mul_le_mul pn pn)
  have zn : |((p*p/2^120 : ℕ) : ℝ)/2^120 - θ^2| ≤ 3/2^120 := by
    obtain ⟨a1, a2⟩ := sh (p*p) 120 120 (x := Pr*Pr) (by rw [Nat.cast_mul, div_mul_div_comm, div_div])
    have a3 : θ^2 - Pr*Pr ≤ 2*(1/2^120) := by
      have h1 : θ - Pr ≤ 1/2^120 := by linarith
      have h2 : θ + Pr ≤ 2 := by linarith
      have : θ^2 - Pr*Pr = (θ+Pr)*(θ-Pr) := by ring
      rw [this]
      exact mul_le_mul h2 h1 (by linarith) (by norm_num)
    have a4 : Pr*Pr ≤ θ^2 := by rw [sq]; exact mul_le_mul p1 p1 Pr0 θ0
    rw [abs_le]; constructor <;> linarith [show (3:ℝ)/2^120 = 3*(1/2^120) by ring]
  generalize p*p/2^120 = z at *
  have y0 : 0 ≤ θ^2 := by positivity
  have y1 : θ^2 ≤ 1 := by nlinarith
  obtain ⟨c3, c4, c5, c6⟩ := horn_near y0 y1 zn z1 cosC (by decide)
  obtain ⟨s3, s4, s5, s6⟩ := horn_near y0 y1 zn z1 sinC (by decide)
  rw [← lists.1] at c3 c6
  rw [← lists.2] at s3 s6
  generalize horn z cosL = c at *
  generalize horn z sinL = h at *
  have five : (3:ℝ)/2^120 + 2/2^120 = 5/2^120 := by ring
  rw [five] at c3 s3
  refine ⟨?_, ?_, Nat.div_le_of_le_mul (Nat.mul_le_mul pn s6), c6⟩
  · set H : ℝ := (h:ℝ)/2^120
    have H1 : H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast s6)
    have H0 : 0 ≤ H := by positivity
    obtain ⟨a1, a2⟩ := sh (p*h) 120 120 (x := Pr*H) (by rw [Nat.cast_mul, div_mul_div_comm, div_div])
    have a3 : |Pr*H - θ*tay (θ^2) sinC| ≤ 6/2^120 := by
      have e : Pr*H - θ*tay (θ^2) sinC = (Pr-θ)*H + θ*(H - tay (θ^2) sinC) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg H0, abs_of_nonneg θ0]
      have b1 : |Pr-θ| ≤ 1/2^120 := abs_le.mpr ⟨by linarith, by linarith⟩
      have b2 : |Pr-θ| * H ≤ 1/2^120*1 := mul_le_mul b1 H1 H0 (by positivity)
      have b3 : θ * |H - tay (θ^2) sinC| ≤ 1*(5/2^120) := mul_le_mul (hi.trans (by norm_num)) s3 (abs_nonneg _) (by norm_num)
      refine (add_le_add b2 b3).trans (le_of_eq (by ring))
    have a4 := abs_le.mp a3
    have a5 := abs_le.mp hs
    have k4 : (7:ℝ)/2^120 = 6/2^120 + 1/2^120 := by ring
    rw [abs_le]; constructor <;> linarith
  · refine (abs_sub_le _ (tay (θ^2) cosC) _).trans ?_
    linarith

/-- The remainders of the two polynomials. -/
theorem rest {x b : ℝ} (x0 : 0 ≤ x) (hb : x ≤ b) (b1 : b ≤ 1) : |tay (x^2) cosC - cos x| ≤ 1/2^64*b^20 ∧ |x*tay (x^2)
    sinC - sin x| ≤ 1/2^64*b^20*x := by
  have x1 : x ≤ 1 := hb.trans b1
  have b0 : 0 ≤ b := x0.trans hb
  have p20 : x^20 ≤ b^20 := by gcongr
  have k21 : 2/((Nat.factorial 21 : ℕ) : ℝ) ≤ 1/2^64 := by norm_num [Nat.factorial]
  have k22 : 2/((Nat.factorial 22 : ℕ) : ℝ) ≤ 1/2^64 := by norm_num [Nat.factorial]
  constructor
  · rw [tay_cos, abs_sub_comm]
    have t := trig_near true (x := x) (n := 21) (by rw [abs_of_nonneg x0, div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine t.trans ?_
    rw [abs_of_nonneg x0]
    calc x^21/((Nat.factorial 21 : ℕ) : ℝ)*2 = x*x^20*(2/((Nat.factorial 21 : ℕ) : ℝ)) := by ring
      _ ≤ 1*b^20*(1/2^64) := by gcongr
      _ = _ := by ring
  · rw [tay_sin, abs_sub_comm]
    have t := trig_near false (x := x) (n := 22) (by rw [abs_of_nonneg x0, div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine t.trans ?_
    rw [abs_of_nonneg x0]
    calc x^22/((Nat.factorial 22 : ℕ) : ℝ)*2 = x*x^20*(2/((Nat.factorial 22 : ℕ) : ℝ))*x := by ring
      _ ≤ 1*b^20*(1/2^64)*x := by gcongr
      _ = _ := by ring

/-- Small angles: only the rounding errors are left. -/
theorem wave_small {t : ℕ} (hi : (t:ℝ)/2^331 ≤ 1/32) : |(sinN t:ℝ)/2^120 - sin (t/2^331)| ≤ 8/2^120 ∧
    |(cosN t:ℝ)/2^120 - cos (t/2^331)| ≤ 6/2^120 ∧
    sinN t ≤ 2^120 ∧ cosN t ≤ 2^120 := by
  have θ0 : (0:ℝ) ≤ (t:ℝ)/2^331 := by positivity
  obtain ⟨c, s⟩ := rest θ0 hi (by norm_num)
  obtain ⟨a, b, d, e⟩ := wave_near (hi.trans (by norm_num)) c s
  have k : (1:ℝ)/2^64*(1/32)^20 ≤ 1/2^120 := by norm_num
  refine ⟨a.trans ?_, b.trans ?_, d, e⟩
  · have : (1:ℝ)/2^64*(1/32)^20*(t/2^331) ≤ 1/2^120*1 := by gcongr; linarith
    linarith [show (8:ℝ)/2^120 = 7/2^120 + 1/2^120 by ring]
  · linarith [show (6:ℝ)/2^120 = 5/2^120 + 1/2^120 by ring]

/-- Relative errors. -/
theorem wave_rel {t : ℕ} (lo : 1/2^31 ≤ (t:ℝ)/2^331) (hi : (t:ℝ)/2^331 ≤ 4/5) : |(sinN t:ℝ)/2^120 - sin (t/2^331)| ≤
    sin (t/2^331)/2^61 ∧
    |(cosN t:ℝ)/2^120 - cos (t/2^331)| ≤ cos (t/2^331)/2^61 ∧ 1/2^32 ≤ sin (t/2^331) ∧ 1/2^32 ≤ cos (t/2^331) := by
  have θ0 : (0:ℝ) < (t:ℝ)/2^331 := lt_of_lt_of_le (by positivity) lo
  obtain ⟨c, s⟩ := rest θ0.le hi (by norm_num)
  obtain ⟨a, b, -, -⟩ := wave_near hi c s
  generalize (t:ℝ)/2^331 = θ at *
  have cosl : 17/25 ≤ cos θ := by
    have := one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have sinl : 3/4*θ ≤ sin θ := by
    have := (sin_gt_sub_cube θ0).le
    have q : θ^2 ≤ 16/25 := by nlinarith
    have q2 := mul_le_mul_of_nonneg_left q θ0.le
    have q3 : θ^3 = θ*θ^2 := by ring
    linarith
  have k : (1:ℝ)/2^64*(4/5)^20 ≤ 1/2^70 := by norm_num
  refine ⟨a.trans ?_, b.trans ?_, ?_, ?_⟩
  · have h1 : (1:ℝ)/2^64*(4/5)^20*θ ≤ 1/2^70*θ := by gcongr
    have h2 : (7:ℝ)/2^120 ≤ 7/2^89*θ := by
      calc (7:ℝ)/2^120 = 7/2^89*(1/2^31) := by norm_num
        _ ≤ _ := by gcongr
    have h3 : 1/2^70*θ + 7/2^89*θ ≤ 3/4*θ/2^61 := by
      have : (1:ℝ)/2^70 + 7/2^89 ≤ 3/4/2^61 := by norm_num
      have := mul_le_mul_of_nonneg_right this θ0.le
      calc _ = (1/2^70 + 7/2^89)*θ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h4 : 3/4*θ/2^61 ≤ sin θ/2^61 := by gcongr
    linarith
  · have : (17/25:ℝ)/2^61 ≤ cos θ/2^61 := by gcongr
    refine (show (1:ℝ)/2^64*(4/5)^20 + 5/2^120 ≤ 17/25/2^61 by norm_num).trans this
  · refine le_trans ?_ sinl
    calc (1:ℝ)/2^32 ≤ 3/4*(1/2^31) := by norm_num
      _ ≤ _ := by gcongr
  · exact (show (1:ℝ)/2^32 ≤ 17/25 by norm_num).trans cosl

/-- The angle of a number. -/
noncomputable def angle (φ : ℤ) : ℝ := (φ:ℝ)/2^331

theorem half_near : |((P:ℕ):ℝ)/2^331 - π/2| ≤ 1/2^321 := by
  have h := Trig.pi_near
  have e : ((P:ℕ):ℝ)/2^331 = (Trig.piT:ℝ)/2 := by unfold Trig.piT P; push_cast; ring
  rw [e, show (Trig.piT:ℝ)/2 - π/2 = -(π - Trig.piT)/2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc |π - (Trig.piT:ℝ)|/2 ≤ 1/2^320/2 := by gcongr
    _ = _ := by norm_num

theorem trig_move (x y : ℝ) : |sin x - sin y| ≤ |x - y| ∧ |cos x - cos y| ≤ |x - y| := by
  constructor
  · have := abs_sin_sub_sin_le x y; exact this
  · have := abs_cos_sub_cos_le x y; exact this

theorem low_move {v w : ℝ} (d : |v - w| ≤ 1/2^321) (v0 : 1/2^32 ≤ v) : 1/2^33 ≤ w := by
  have k : (1:ℝ)/2^321 ≤ 1/2^33 := by gcongr <;> norm_num
  have e : (1:ℝ)/2^32 = 1/2^33 + 1/2^33 := by norm_num
  have := (abs_le.mp d).2
  linarith

/-- A relative error after a tiny step. -/
theorem rel_move {a v w : ℝ} (h : |a - v| ≤ v/2^61) (d : |v - w| ≤ 1/2^321) (v0 : 1/2^32 ≤ v) : |a - w| ≤ w/2^60 := by
  have k : (1:ℝ)/2^321 ≤ v/2^70 := by
    calc (1:ℝ)/2^321 ≤ 1/2^32/2^70 := by norm_num
      _ ≤ _ := by gcongr
  have d := abs_le.mp (d.trans k)
  have h := abs_le.mp h
  have v1 : 0 < v := lt_of_lt_of_le (by positivity) v0
  rw [abs_le]; constructor <;> linarith

/-- `s` and `c` are the sine and the cosine of the angle, both positive. -/
structure Near (s c : ℕ) (x : ℝ) : Prop where
  sin : |(s:ℝ)/2^120 - Real.sin x| ≤ Real.sin x/2^60
  cos : |(c:ℝ)/2^120 - Real.cos x| ≤ Real.cos x/2^60
  sin0 : 1/2^33 ≤ Real.sin x
  cos0 : 1/2^33 ≤ Real.cos x

theorem both_spec {φ : ℤ} {f : ℕ → ℕ → Bool} (ok : both φ.toNat f = true) : ∃ s c : ℕ, f s c = true ∧ Near s c (angle φ) := by
  unfold both at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  obtain ⟨⟨lo, hi⟩, ok⟩ := ok
  change 2^300 ≤ φ.toNat at lo
  change φ.toNat + 2^300 ≤ P at hi
  have φ0 : 0 ≤ φ := by by_contra c; have : φ.toNat = 0 := by omega
                        rw [this] at lo; exact absurd lo (by decide)
  have ca : angle φ = ((φ.toNat : ℕ):ℝ)/2^331 := by
    unfold angle; congr 1; exact_mod_cast (Int.toNat_of_nonneg φ0).symm
  rw [ca]
  generalize φ.toNat = n at *
  have big : 5*P ≤ 2^334 := by decide +kernel
  have low : ∀ m : ℕ, 2^300 ≤ m → (1:ℝ)/2^31 ≤ (m:ℝ)/2^331 := fun m h => by
    have : ((2^300 : ℕ):ℝ) ≤ m := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this; norm_num
  have high : ∀ m : ℕ, m + m ≤ P → (m:ℝ)/2^331 ≤ 4/5 := fun m h => by
    have : 5*m ≤ 4*2^331 := by omega
    have : (5*m:ℝ) ≤ 4*2^331 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; linarith
  by_cases c : n + n ≤ P
  · rw [show Nat.ble (Nat.add n n) P = true from Nat.ble_eq_true_of_le c, Bool.cond_true, wave_eq] at ok
    obtain ⟨a, b, a0, b0⟩ := wave_rel (low n lo) (high n c)
    refine ⟨_, _, ok, ⟨a.trans ?_, b.trans ?_, le_trans (by norm_num) a0, le_trans (by norm_num) b0⟩⟩
    · have : 0 ≤ Real.sin (n/2^331) := le_trans (by positivity) a0
      gcongr <;> norm_num
    · have : 0 ≤ Real.cos (n/2^331) := le_trans (by positivity) b0
      gcongr <;> norm_num
  · rw [show Nat.ble (Nat.add n n) P = false from AsIfReal.BesselJ.ble_false c, Bool.cond_false, forceNat_eq, wave_eq] at ok
    have hm : Nat.sub P n = P - n := rfl
    rw [hm] at ok
    have lt : n ≤ P := by omega
    obtain ⟨a, b, a0, b0⟩ := wave_rel (low (P-n) (by omega)) (high (P-n) (by omega))
    have e : ((P-n : ℕ):ℝ)/2^331 = (P:ℝ)/2^331 - n/2^331 := by rw [Nat.cast_sub lt, sub_div]
    generalize ((P-n : ℕ):ℝ)/2^331 = θ at *
    have d : |θ - (π/2 - n/2^331)| ≤ 1/2^321 := by
      rw [e, show (P:ℝ)/2^331 - n/2^331 - (π/2 - n/2^331) = (P:ℝ)/2^331 - π/2 by ring]; exact half_near
    obtain ⟨m1, m2⟩ := trig_move θ (π/2 - n/2^331)
    rw [sin_pi_div_two_sub] at m1
    rw [cos_pi_div_two_sub] at m2
    have k1 := m1.trans d
    have k2 := m2.trans d
    generalize Real.sin θ = sθ at *
    generalize Real.cos θ = cθ at *
    refine ⟨_, _, ok, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact rel_move b k2 b0
    · exact rel_move a k1 a0
    · exact low_move k2 b0
    · exact low_move k1 a0

end AsIfReal.Sinf
