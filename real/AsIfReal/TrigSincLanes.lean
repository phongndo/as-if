import AsIfReal.TrigSincTurn

/-!
The lanes of one `sincf` block hold `lv t M = 2^24*sin(πM/2^t)/(πM)` for `M = m-2^14+i`, within
`2^-45*|lv t M| + 2^-49`. The exact sum of the five terms is `lv t M*(1 - (-c/m)^5)`, `c = i-2^14`; the coefficients,
the rotor of the center and the vectors add the absolute part.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Packed Complex
open AsIf.Trig (Fits ipack)
open AsIf.TrigSinc (coefF pairF)
open AsIf.BesselJ (Vec comb pi80)
open AsIfReal.BesselJ (cx rotor rotor_norm rotor_add rotor_eq Rows Row point rowErr lane VOk LComb ones point_norm norm_le_parts
  parts_le floor_shift)
open scoped Real
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- What lane `M` of the binade `t` approximates: `2^24*sin(πM/2^t)/(πM)`, which is `2^(24-t)*sinc(M/2^t)`. -/
noncomputable def lv (t M : ℕ) : ℝ := 2^24*Real.sin (M*(π/2^t))/(π*M)

theorem pi80_near : (pi80:ℝ)/2^80 ≤ π ∧ π ≤ (pi80:ℝ)/2^80 + 1/2^79 := by
  have p := abs_le.mp AsIfReal.pi_near
  have q : (pi80:ℚ)/2^80 ≤ AsIfReal.piQ - 1/2^100 ∧ AsIfReal.piQ + 1/2^100 ≤ (pi80:ℚ)/2^80 + 1/2^79 := by decide +kernel
  have q1 : (pi80:ℝ)/2^80 ≤ (AsIfReal.piQ:ℝ) - 1/2^100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr q.1
    push_cast at h; exact h
  have q2 : (AsIfReal.piQ:ℝ) + 1/2^100 ≤ (pi80:ℝ)/2^80 + 1/2^79 := by
    have h := (Rat.cast_le (K := ℝ)).mpr q.2
    push_cast at h; exact h
  constructor <;> linarith [p.1, p.2]

/-! ### The coefficients -/

def sIter (m s : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => (sIter m s k <<< 14)/m

def coefS (m s k : ℕ) : ℤ := (-1)^k*(sIter m s k : ℤ)

def coefP (m s : ℕ) (z : ℤ × ℤ) (k : ℕ) : ℤ × ℤ := ((coefS m s k*z.2) >>> 80, (coefS m s k*z.1) >>> 80)

theorem coefF_eq {α : Type} (m s : ℕ) (z : ℤ × ℤ) (v0 v1 v2 v3 v4 : Vec × Vec) (f : List (ℤ × Vec) → α) :
    coefF m s z [v0, v1, v2, v3, v4] f = f [((coefP m s z 0).1, v0.1), ((coefP m s z 0).2, v0.2), ((coefP m s z 1).1, v1.1),
      ((coefP m s z 1).2, v1.2), ((coefP m s z 2).1, v2.1), ((coefP m s z 2).2, v2.2), ((coefP m s z 3).1, v3.1),
      ((coefP m s z 3).2, v3.2), ((coefP m s z 4).1, v4.1), ((coefP m s z 4).2, v4.2)] := by
  simp only [coefF, pairF, forceNat_eq, forceInt_eq, coefP, coefS, sIter]
  norm_num
  rfl

theorem coefF_some (m s : ℕ) (z : ℤ × ℤ) {vs : List (Vec × Vec)} (hv : vs.length = 5) :
    ∃ l, ∀ {α : Type} (f : List (ℤ × Vec) → α), coefF m s z vs f = f l := by
  match vs, hv with
  | [v0, v1, v2, v3, v4], _ => exact ⟨_, fun f => coefF_eq m s z v0 v1 v2 v3 v4 f⟩

/-- The factor `2^24/(πm)` in units of `2^-57`. -/
theorem first_near {m : ℕ} (hm : 2^23 ≤ m) : |((2^161/(pi80*m) : ℕ) : ℝ)/2^57 - 2^24/(π*m)| ≤ 1/2^56 := by
  obtain ⟨p1, p2⟩ := pi80_near
  have pp : (0:ℝ) < pi80 := Nat.cast_pos.mpr (by decide)
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) m0
  have q := Nat.lt_div_mul_add (a := 2^161) (b := pi80*m) (Nat.mul_pos (by decide) (by omega))
  have q' := Nat.div_mul_le_self (2^161) (pi80*m)
  generalize 2^161/(pi80*m) = s at q q'
  have a1 : ((s:ℝ))*(pi80*m) ≤ 2^161 := by exact_mod_cast q'
  have a2 : (2:ℝ)^161 < s*(pi80*m) + pi80*m := by exact_mod_cast q
  -- `s/2^57` against `2^104/(pi80*m)`
  have K : (0:ℝ) < pi80*m := by positivity
  have b1 : (s:ℝ)/2^57 ≤ 2^104/(pi80*m) := by
    rw [div_le_div_iff₀ (by positivity) K]; nlinarith
  have b2 : 2^104/(pi80*m) - 1/2^57 ≤ (s:ℝ)/2^57 := by
    rw [sub_le_iff_le_add, div_le_iff₀ K]
    have : (2:ℝ)^104 < ((s:ℝ)/2^57 + 1/2^57)*(pi80*m) := by
      rw [show ((s:ℝ)/2^57 + 1/2^57)*(pi80*m) = (s*(pi80*m) + pi80*m)/2^57 by ring, lt_div_iff₀ (by positivity)]
      linarith
    linarith
  -- `2^104/(pi80*m)` against `2^24/(πm)`
  have e : 2^104/((pi80:ℝ)*m) = 2^24/((pi80/2^80)*m) := by field_simp
  have P0 : (3:ℝ) ≤ pi80/2^80 := by linarith [Real.pi_gt_d2, show (1:ℝ)/2^79 < 1/10 by norm_num]
  have c1 : 2^24/(π*m) ≤ 2^24/((pi80/2^80)*m) := by gcongr
  have c2 : 2^24/((pi80/2^80)*m) - 2^24/(π*m) ≤ 1/2^60 := by
    obtain ⟨P, hP⟩ : ∃ P : ℝ, (pi80:ℝ)/2^80 = P := ⟨_, rfl⟩
    rw [hP] at P0 p1 p2 ⊢
    have Pp : 0 < P := by linarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 2^24*(π*m) - P*m*2^24 = 2^24*(m:ℝ)*(π - P) := by ring
    rw [h1]
    have d : π - P ≤ 1/2^79 := by linarith
    have h2 : 2^24*(m:ℝ)*(π - P)*2^60 ≤ 2^24*m*(1/2^79)*2^60 := by
      have : 0 ≤ 2^24*(m:ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left d this
      nlinarith
    have h3 : (2:ℝ)^24*m*(1/2^79)*2^60 = m*2^5 := by ring
    have hp : 3*(m:ℝ) ≤ π*m := by nlinarith [Real.pi_gt_three]
    have hq : 3*(m:ℝ) ≤ P*m := by nlinarith
    have h4 : (3*(m:ℝ))*(3*m) ≤ P*m*(π*m) := mul_le_mul hq hp (by positivity) (by positivity)
    nlinarith
  rw [e] at b1 b2
  rw [abs_le]; constructor <;> linarith [show (1:ℝ)/2^60 ≤ 1/2^57 by norm_num, show (1:ℝ)/2^57 ≤ 1/2^56 by norm_num]

theorem next_near {m s : ℕ} (hm : 2^23 ≤ m) {S : ℝ} (h : |(s:ℝ)/2^57 - S| ≤ 1/2^56) :
    |(((s <<< 14)/m : ℕ) : ℝ)/2^57 - S*(2^14/m)| ≤ 1/2^56 := by
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) m0
  rw [Nat.shiftLeft_eq]
  have q := Nat.lt_div_mul_add (a := s*2^14) (b := m) (by omega)
  have q' := Nat.div_mul_le_self (s*2^14) m
  generalize s*2^14/m = r at q q'
  have a1 : (r:ℝ)*m ≤ s*2^14 := by exact_mod_cast q'
  have a2 : (s:ℝ)*2^14 < r*m + m := by exact_mod_cast q
  have u : (2:ℝ)^14/m ≤ 1/2^9 := by rw [div_le_iff₀ mp]; linarith
  have d1 : |(r:ℝ)/2^57 - (s/2^57)*(2^14/m)| ≤ 1/2^57 := by
    have e : (r:ℝ)/2^57 - (s/2^57)*(2^14/m) = ((r:ℝ) - s*2^14/m)/2^57 := by ring
    have l1 : (r:ℝ) ≤ s*2^14/m := by rw [le_div_iff₀ mp]; linarith
    have l2 : (s:ℝ)*2^14/m ≤ r + 1 := by rw [div_le_iff₀ mp]; linarith
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^57)]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have d2 : |(s:ℝ)/2^57*(2^14/m) - S*(2^14/m)| ≤ 1/2^56*(1/2^9) := by
    rw [← sub_mul, abs_mul, abs_of_pos (div_pos (by positivity) mp)]
    exact mul_le_mul h u (by positivity) (by positivity)
  have := abs_sub_le ((r:ℝ)/2^57) ((s:ℝ)/2^57*(2^14/m)) (S*(2^14/m))
  have : (1:ℝ)/2^57 + 1/2^56*(1/2^9) ≤ 1/2^56 := by norm_num
  linarith

theorem iter_near {m : ℕ} (hm : 2^23 ≤ m) (k : ℕ) :
    |((sIter m (2^161/(pi80*m)) k : ℕ) : ℝ)/2^57 - 2^24/(π*m)*(2^14/m)^k| ≤ 1/2^56 := by
  induction k with
  | zero => simpa [sIter] using first_near hm
  | succ k ih =>
    have := next_near hm ih
    rw [pow_succ ((2:ℝ)^14/m) k, ← mul_assoc]
    exact this

/-- The exact coefficient `k`, turned. -/
noncomputable def coefE (t m k : ℕ) : ℂ := -I*(((-1)^k*(2^24/(π*m))*((2^14:ℝ)/m)^k : ℝ) : ℂ)*rotor (m*(π/2^t))

theorem coef_size {t m k : ℕ} (hm : 2^23 ≤ m) : ‖coefE t m k‖ ≤ 7/10*(1/2^9)^k := by
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) m0
  unfold coefE
  rw [norm_mul, norm_mul, rotor_norm, mul_one, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have s : |2^24/(π*m)| ≤ 7/10 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have u : |(2:ℝ)^14/m| ≤ 1/2^9 := by rw [abs_of_pos (by positivity), div_le_iff₀ mp]; linarith
  exact mul_le_mul s (pow_le_pow_left₀ (abs_nonneg _) u k) (by positivity) (by norm_num)

theorem coefP_near {t m : ℕ} (hm : 2^23 ≤ m) {z : ℤ × ℤ} (hz : ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ 1/2^60) (k : ℕ) :
    ‖(((coefP m (2^161/(pi80*m)) z k).1 : ℂ) - (coefP m (2^161/(pi80*m)) z k).2*I)/2^57 - coefE t m k‖ ≤ 3/2^56 := by
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) m0
  have it := iter_near hm k
  obtain ⟨s, hs⟩ : ∃ s, sIter m (2^161/(pi80*m)) k = s := ⟨_, rfl⟩
  rw [hs] at it
  have e1 : coefP m (2^161/(pi80*m)) z k = ((((-1)^k*(s:ℤ))*z.2) >>> 80, (((-1)^k*(s:ℤ))*z.1) >>> 80) := by
    unfold coefP coefS; rw [hs]
  rw [e1]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, (-1:ℤ)^k = σ := ⟨_, rfl⟩
  have sσ : |(σ:ℝ)| = 1 := by rw [← hσ]; push_cast; simp
  rw [hσ]
  have f1 := floor_shift (σ*s*z.2) 80
  have f2 := floor_shift (σ*s*z.1) 80
  generalize (σ*(s:ℤ)*z.2) >>> 80 = a at f1 ⊢
  generalize (σ*(s:ℤ)*z.1) >>> 80 = b at f2 ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, 2^24/(π*m)*((2^14:ℝ)/m)^k = S := ⟨_, rfl⟩
  rw [hS] at it
  have Ss : |S| ≤ 7/10 := by
    have := coef_size (t := t) (k := k) hm
    unfold coefE at this
    rw [norm_mul, norm_mul, rotor_norm, mul_one, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show (-1:ℝ)^k*(2^24/(π*m))*((2^14:ℝ)/m)^k = (-1)^k*S by rw [← hS]; ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul] at this
    exact this.trans (by
      have : ((1:ℝ)/2^9)^k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith)
  have eE : coefE t m k = -I*(σ:ℂ)*(S:ℂ)*rotor (m*(π/2^t)) := by
    unfold coefE; rw [← hS, ← hσ]; push_cast; ring
  have key : ((a:ℂ) - b*I)/2^57 - coefE t m k = ((((a:ℝ) - (σ*s*z.2 : ℤ)/2^80 : ℝ) : ℂ) +
      ((-((b:ℝ) - (σ*s*z.1 : ℤ)/2^80) : ℝ) : ℂ)*I)/2^57 +
      (-I*(σ:ℂ))*((((s:ℝ)/2^57 - S : ℝ) : ℂ)*cx 80 z + (S:ℂ)*(cx 80 z - rotor (m*(π/2^t)))) := by
    rw [eE]; unfold cx; push_cast
    linear_combination ((σ:ℂ)*(s:ℂ)*(z.2:ℂ)/2^137)*I_sq
  rw [key]
  have p1 : ‖((((a:ℝ) - (σ*s*z.2 : ℤ)/2^80 : ℝ) : ℂ) + ((-((b:ℝ) - (σ*s*z.1 : ℤ)/2^80) : ℝ) : ℂ)*I)/2^57‖ ≤ 2/2^57 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    gcongr
    refine (norm_le_parts _ _).trans ?_
    rw [abs_neg]; push_cast at f1 f2 ⊢; linarith
  have nC : ‖cx 80 z‖ ≤ 1 + 1/2^60 := by
    have := norm_le_norm_add_norm_sub' (cx 80 z) (rotor (m*(π/2^t)))
    rw [rotor_norm] at this; linarith
  have p2 : ‖(-I*(σ:ℂ))*((((s:ℝ)/2^57 - S : ℝ) : ℂ)*cx 80 z + (S:ℂ)*(cx 80 z - rotor (m*(π/2^t))))‖ ≤
      1/2^56*(1 + 1/2^60) + 7/10*(1/2^60) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, sσ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul it nC (norm_nonneg _) (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul Ss hz (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add p1 p2).trans ?_)
  norm_num

/-! ### The lanes -/

theorem rowErr15 (k : ℕ) : rowErr 15 k = 16*(9+2*k)*3^k/2^56 := by
  unfold rowErr; rw [show (1+2^15/2^14 : ℝ) = 3 by norm_num]; push_cast; ring

theorem term_near {A E L P : ℂ} {a d l : ℝ} (h1 : ‖A - E‖ ≤ d) (hE : ‖E‖ ≤ a) (h2 : ‖L - P‖ ≤ l) (hP : ‖P‖ ≤ 1) :
    ‖A*L - E*P‖ ≤ d*(1+l) + a*l := by
  have nL : ‖L‖ ≤ 1+l := by have := norm_le_norm_add_norm_sub' L P; linarith
  have a0 := (norm_nonneg _).trans hE
  have d0 := (norm_nonneg _).trans h1
  rw [show A*L - E*P = (A-E)*L + E*(L-P) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;> gcongr

theorem term_re (a b u w : ℤ) : ((((a:ℂ) - b*I)/2^57)*(((u:ℂ) + w*I)/2^54)).re = ((a*u + b*w : ℤ) : ℝ)/2^111 := by
  rw [div_mul_div_comm, ← pow_add, show ((a:ℂ) - b*I)*((u:ℂ) + w*I) = ((a*u + b*w : ℝ) : ℂ) + ((a*w - b*u : ℝ) : ℂ)*I by
    push_cast; linear_combination -(b:ℂ)*w*I_sq, show ((2:ℂ)^(57+54)) = ((2^111 : ℝ) : ℂ) by push_cast; norm_num, Complex.div_ofReal_re]
  simp

theorem pair_size {a b : ℤ} {E : ℂ} {d e : ℝ} (h : ‖((a:ℂ) - b*I)/2^57 - E‖ ≤ d) (hE : ‖E‖ ≤ e) :
    ((a.natAbs + b.natAbs : ℕ) : ℝ) ≤ 3/2*(e+d)*2^57 := by
  have n : ‖((a:ℂ) - b*I)/2^57‖ ≤ e+d := by have := norm_le_norm_add_norm_sub' (((a:ℂ) - b*I)/2^57) E; linarith
  have p := parts_le a (-b)
  rw [show (((a:ℝ) : ℂ) + ((-b : ℝ) : ℂ)*I) = ((a:ℂ) - b*I)/2^57*2^57 by push_cast; field_simp; ring, norm_mul,
    AsIfReal.BesselJ.norm_pow2, abs_neg] at p
  have c (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast [c]
  nlinarith [show (0:ℝ) < 2^57 by positivity]

/-- One exact term: `coefE*point` is the turn of the angle of the input, with the factor `(-c/m)^k`. -/
theorem term_exact {t m : ℕ} (hm : 0 < m) (k i : ℕ) :
    coefE t m k * point (π/2^t) k i =
      -I*(((2^24/(π*m))*(-(((i:ℝ)-2^14)/m))^k : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  unfold coefE point
  have r : (-(((i:ℝ)-2^14)/m))^k = (-1)^k*((2^14:ℝ)/m)^k*((((i:ℝ)-2^14)/2^14))^k := by
    rw [← mul_pow, ← mul_pow, show -(((i:ℝ)-2^14)/m) = -1*((2^14:ℝ)/m)*(((i:ℝ)-2^14)/2^14) by field_simp]
  rw [r, show ((m:ℝ)-2^14+i)*(π/2^t) = m*(π/2^t) + ((i:ℝ)-2^14)*(π/2^t) by ring, rotor_add]
  push_cast; ring

theorem rotor_re (x θ : ℝ) : (-I*(x:ℂ)*rotor θ).re = x*Real.sin θ := by
  have e : -I*(x:ℂ)*rotor θ = ((x*Real.sin θ : ℝ) : ℂ) + ((-(x*Real.cos θ)) : ℝ)*I := by
    rw [rotor_eq]; simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-(x:ℂ)*(Real.sin θ:ℂ))*I_sq
  rw [e]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring

/-- The exact sum of the five terms is the function up to the factor `1 - (-c/m)^5`. -/
theorem exact_sum {t m i : ℕ} (hm : 2^23+2^14 ≤ m) :
    (coefE t m 0 * point (π/2^t) 0 i + coefE t m 1 * point (π/2^t) 1 i + coefE t m 2 * point (π/2^t) 2 i +
      coefE t m 3 * point (π/2^t) 3 i + coefE t m 4 * point (π/2^t) 4 i).re =
      lv t (m-2^14+i)*(1 - (-(((i:ℝ)-2^14)/m))^5) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [term_exact (by omega), term_exact (by omega), term_exact (by omega), term_exact (by omega), term_exact (by omega)]
  generalize hr : -(((i:ℝ)-2^14)/m) = r
  rw [show -I*(((2^24/(π*m))*r^0 : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) + -I*(((2^24/(π*m))*r^1 : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) +
    -I*(((2^24/(π*m))*r^2 : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) + -I*(((2^24/(π*m))*r^3 : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) +
    -I*(((2^24/(π*m))*r^4 : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) =
    -I*(((2^24/(π*m))*(1+r+r^2+r^3+r^4) : ℝ) : ℂ)*rotor (((m:ℝ)-2^14+i)*(π/2^t)) by push_cast; ring, rotor_re]
  have cast : ((m-2^14+i : ℕ) : ℝ) = (m:ℝ)-2^14+i := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  unfold lv
  rw [cast]
  have Mp : (0:ℝ) < (m:ℝ)-2^14+i := by
    have : (2:ℝ)^23+2^14 ≤ m := by exact_mod_cast hm
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  have hr' : 1 - r = ((m:ℝ)-2^14+i)/m := by rw [← hr]; field_simp; ring
  have g : 1 - r^5 = (1+r+r^2+r^3+r^4)*(((m:ℝ)-2^14+i)/m) := by rw [← hr']; ring
  rw [g]
  field_simp

theorem lv_le {t M : ℕ} (hM : 2^23 ≤ M) : |lv t M| ≤ 1 := by
  have Mb : (2:ℝ)^23 ≤ M := by exact_mod_cast hM
  have P : (0:ℝ) < π*M := mul_pos Real.pi_pos (lt_of_lt_of_le (by positivity) Mb)
  have a : (3:ℝ)*2^23 ≤ π*M := mul_le_mul Real.pi_gt_three.le Mb (by positivity) Real.pi_pos.le
  have s := Real.abs_sin_le_one ((M:ℝ)*(π/2^t))
  unfold lv
  rw [abs_div, abs_mul, abs_of_pos P, div_le_one P, abs_of_pos (show (0:ℝ) < 2^24 by positivity)]
  calc (2:ℝ)^24*|Real.sin ((M:ℝ)*(π/2^t))| ≤ 2^24*1 := by gcongr
    _ ≤ 3*2^23 := by norm_num
    _ ≤ π*M := a

theorem lane_lt {G : ℤ} {L : ℝ} (hL : |L| ≤ 1) (h : |(G:ℝ)/2^111 - L| ≤ 1/2^45*|L| + 1/2^49) : |G| < 2^112 := by
  have n1 := abs_sub_abs_le_abs_sub ((G:ℝ)/2^111) L
  have : 1/2^45*|L| ≤ 1/2^45 := by have := abs_nonneg L; nlinarith
  have n2 : |(G:ℝ)/2^111| < 2 := by norm_num at *; linarith
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^111), div_lt_iff₀ (by positivity)] at n2
  have : |(G:ℝ)| < 2^112 := by norm_num at n2 ⊢; linarith
  exact_mod_cast this

/-- **The lanes of a block** hold `lv t M` within `2^-45*|lv t M| + 2^-49`. -/
theorem lanes_near {t m : ℕ} (hm : 2^23+2^14 ≤ m) (hm' : m + 2^14 ≤ 2^24) {z : ℤ × ℤ}
    (hz : ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ 1/2^60) {vs : List (Vec × Vec)} (hv : Rows 15 (π/2^t) vs) :
    ∃ l g B, (∀ {α : Type} (f : List (ℤ × Vec) → α), coefF m (2^161/(pi80*m)) z vs f = f l) ∧ LComb (2^15) l g B ∧
      B ≤ 2^58 ∧ ∀ i < 2^15, |g i| < 2^112 ∧ |(g i:ℝ)/2^111 - lv t (m-2^14+i)| ≤ 1/2^45*|lv t (m-2^14+i)| + 1/2^49 := by
  obtain ⟨len, rows⟩ := hv
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ : ∃ v0 v1 v2 v3 v4, vs = [v0, v1, v2, v3, v4] := by
    match vs, len with
    | [v0, v1, v2, v3, v4], _ => exact ⟨v0, v1, v2, v3, v4, rfl⟩
  obtain ⟨u0, w0, hu0, hw0, h0⟩ := rows 0 (by simp)
  obtain ⟨u1, w1, hu1, hw1, h1⟩ := rows 1 (by simp)
  obtain ⟨u2, w2, hu2, hw2, h2⟩ := rows 2 (by simp)
  obtain ⟨u3, w3, hu3, hw3, h3⟩ := rows 3 (by simp)
  obtain ⟨u4, w4, hu4, hw4, h4⟩ := rows 4 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hu0 hw0 hu1 hw1 hu2 hw2 hu3 hw3 hu4 hw4
  rw [rowErr15] at h0 h1 h2 h3 h4
  have m23 : 2^23 ≤ m := by omega
  have c0 := coefP_near m23 hz 0
  have c1 := coefP_near m23 hz 1
  have c2 := coefP_near m23 hz 2
  have c3 := coefP_near m23 hz 3
  have c4 := coefP_near m23 hz 4
  have e0 := coef_size (t := t) (k := 0) m23
  have e1 := coef_size (t := t) (k := 1) m23
  have e2 := coef_size (t := t) (k := 2) m23
  have e3 := coef_size (t := t) (k := 3) m23
  have e4 := coef_size (t := t) (k := 4) m23
  have co := fun {α : Type} (f : List (ℤ × Vec) → α) => coefF_eq m (2^161/(pi80*m)) z v0 v1 v2 v3 v4 f
  generalize coefP m (2^161/(pi80*m)) z 0 = a0 at *
  generalize coefP m (2^161/(pi80*m)) z 1 = a1 at *
  generalize coefP m (2^161/(pi80*m)) z 2 = a2 at *
  generalize coefP m (2^161/(pi80*m)) z 3 = a3 at *
  generalize coefP m (2^161/(pi80*m)) z 4 = a4 at *
  refine ⟨_, _, _, co, .cons hu0 (.cons hw0 (.cons hu1 (.cons hw1 (.cons hu2 (.cons hw2 (.cons hu3 (.cons hw3 (.cons hu4 (.cons hw4 .nil))))))))), ?_, ?_⟩
  · have b0 := pair_size c0 e0
    have b1 := pair_size c1 e1
    have b2 := pair_size c2 e2
    have b3 := pair_size c3 e3
    have b4 := pair_size c4 e4
    have : ((a0.1.natAbs + (a0.2.natAbs + (a1.1.natAbs + (a1.2.natAbs + (a2.1.natAbs + (a2.2.natAbs + (a3.1.natAbs + (a3.2.natAbs +
        (a4.1.natAbs + (a4.2.natAbs + 0))))))))) : ℕ) : ℝ) ≤ ((2^58 : ℕ) : ℝ) := by
      push_cast at b0 b1 b2 b3 b4 ⊢
      norm_num at b0 b1 b2 b3 b4 ⊢
      linarith
    exact_mod_cast this
  · intro i hi
    have t0 := term_near c0 e0 (h0 i hi) (point_norm 0 hi)
    have t1 := term_near c1 e1 (h1 i hi) (point_norm 1 hi)
    have t2 := term_near c2 e2 (h2 i hi) (point_norm 2 hi)
    have t3 := term_near c3 e3 (h3 i hi) (point_norm 3 hi)
    have t4 := term_near c4 e4 (h4 i hi) (point_norm 4 hi)
    have ex := exact_sum (t := t) (i := i) hm
    have r0 := term_re a0.1 a0.2 (u0 i) (w0 i)
    have r1 := term_re a1.1 a1.2 (u1 i) (w1 i)
    have r2 := term_re a2.1 a2.2 (u2 i) (w2 i)
    have r3 := term_re a3.1 a3.2 (u3 i) (w3 i)
    have r4 := term_re a4.1 a4.2 (u4 i) (w4 i)
    unfold lane at t0 t1 t2 t3 t4
    generalize (((a0.1:ℂ) - a0.2*I)/2^57)*(((u0 i:ℂ) + w0 i*I)/2^54) = X0 at *
    generalize (((a1.1:ℂ) - a1.2*I)/2^57)*(((u1 i:ℂ) + w1 i*I)/2^54) = X1 at *
    generalize (((a2.1:ℂ) - a2.2*I)/2^57)*(((u2 i:ℂ) + w2 i*I)/2^54) = X2 at *
    generalize (((a3.1:ℂ) - a3.2*I)/2^57)*(((u3 i:ℂ) + w3 i*I)/2^54) = X3 at *
    generalize (((a4.1:ℂ) - a4.2*I)/2^57)*(((u4 i:ℂ) + w4 i*I)/2^54) = X4 at *
    generalize coefE t m 0*point (π/2^t) 0 i = Y0 at *
    generalize coefE t m 1*point (π/2^t) 1 i = Y1 at *
    generalize coefE t m 2*point (π/2^t) 2 i = Y2 at *
    generalize coefE t m 3*point (π/2^t) 3 i = Y3 at *
    generalize coefE t m 4*point (π/2^t) 4 i = Y4 at *
    have sum : (((a0.1*u0 i + (a0.2*w0 i + (a1.1*u1 i + (a1.2*w1 i + (a2.1*u2 i + (a2.2*w2 i + (a3.1*u3 i + (a3.2*w3 i +
        (a4.1*u4 i + (a4.2*w4 i + 0))))))))) : ℤ) : ℝ))/2^111 = (X0+X1+X2+X3+X4).re := by
      simp only [Complex.add_re, r0, r1, r2, r3, r4]; push_cast; ring
    have near : ‖(X0+X1+X2+X3+X4) - (Y0+Y1+Y2+Y3+Y4)‖ ≤ 1/2^49 := by
      rw [show (X0+X1+X2+X3+X4) - (Y0+Y1+Y2+Y3+Y4) = (X0-Y0) + (X1-Y1) + (X2-Y2) + (X3-Y3) + (X4-Y4) by ring]
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add t0 t1)) t2)) t3)) t4)).trans ?_
      norm_num
    -- the factor of the tail
    have tail : |(-(((i:ℝ)-2^14)/m))^5| ≤ 1/2^45 := by
      have mp : (2:ℝ)^23 + 2^14 ≤ m := by exact_mod_cast hm
      have ip : (i:ℝ) < 2^15 := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have c : |(-(((i:ℝ)-2^14)/m))| ≤ 1/2^9 := by
        rw [abs_neg, abs_div, abs_of_pos (show (0:ℝ) < m by linarith), div_le_iff₀ (show (0:ℝ) < m by linarith), abs_le]
        constructor <;> linarith
      rw [abs_pow]
      calc |(-(((i:ℝ)-2^14)/m))|^5 ≤ (1/2^9)^5 := pow_le_pow_left₀ (abs_nonneg _) c 5
        _ = _ := by norm_num
    have lvb : |lv t (m-2^14+i)| ≤ 1 := lv_le (by omega)
    have er : |(X0+X1+X2+X3+X4).re - lv t (m-2^14+i)| ≤ 1/2^45*|lv t (m-2^14+i)| + 1/2^49 := by
      have a := (Complex.abs_re_le_norm _).trans near
      rw [Complex.sub_re, ex] at a
      have b : |lv t (m-2^14+i)*(1 - (-(((i:ℝ)-2^14)/m))^5) - lv t (m-2^14+i)| ≤ 1/2^45*|lv t (m-2^14+i)| := by
        rw [show lv t (m-2^14+i)*(1 - (-(((i:ℝ)-2^14)/m))^5) - lv t (m-2^14+i) =
          -(lv t (m-2^14+i)*(-(((i:ℝ)-2^14)/m))^5) by ring, abs_neg, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right tail (abs_nonneg _)
      have := abs_sub_le (X0+X1+X2+X3+X4).re (lv t (m-2^14+i)*(1 - (-(((i:ℝ)-2^14)/m))^5)) (lv t (m-2^14+i))
      linarith
    rw [← sum] at er
    exact ⟨lane_lt lvb er, er⟩

end AsIfReal.TrigSinc
