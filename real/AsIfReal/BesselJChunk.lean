import AsIfReal.BesselJSweep

/-!
The coefficients that the kernel computes for a block are close to the exact ones, and what a chunk that
passes says about each of its inputs.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex
open scoped Real
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The factor `1/√(πx)` -/

theorem pi80_near : (pi80:ℝ)/2^80 ≤ π ∧ π ≤ (pi80:ℝ)/2^80 + 1/2^79 := by
  have p := abs_le.mp pi_near
  have q : (pi80:ℚ)/2^80 ≤ piQ - 1/2^100 ∧ piQ + 1/2^100 ≤ (pi80:ℚ)/2^80 + 1/2^79 := by decide +kernel
  have q1 : (pi80:ℝ)/2^80 ≤ (piQ:ℝ) - 1/2^100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr q.1
    push_cast at h; exact h
  have q2 : (piQ:ℝ) + 1/2^100 ≤ (pi80:ℝ)/2^80 + 1/2^79 := by
    have h := (Rat.cast_le (K := ℝ)).mpr q.2
    push_cast at h; exact h
  constructor <;> linarith [p.1, p.2]

theorem root_ok {e m s a : ℕ} (hm : 2^23 ≤ m) (hm' : m < 2^24) (ha : a = (pi80*m*half e) >>> 23)
    (lo : 2^240 - 2^168 ≤ s*s*a) (hi : s*s*a ≤ 2^240 + 2^168) :
    |(s:ℝ)/2^80 - 1/√(π*(m*half e/2^23))| ≤ 1/2^70 := by
  obtain ⟨p1, p2⟩ := pi80_near
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have m2 : (m:ℝ) < 2^24 := by exact_mod_cast hm'
  have o1 : (1:ℝ) ≤ half e := by exact_mod_cast (half_pos e).1
  have o2 : (half e:ℝ) ≤ 2 := by exact_mod_cast (half_pos e).2
  generalize hz : (m*half e/2^23 : ℝ) = z
  have z1 : 1 ≤ z := by rw [← hz, le_div_iff₀ (by positivity)]; nlinarith
  have z4 : z ≤ 4 := by rw [← hz, div_le_iff₀ (by positivity)]; nlinarith
  have hA : |(a:ℝ)/2^80 - π*z| ≤ 1/2^76 := by
    have f := Nat.lt_div_mul_add (a := pi80*m*half e) (b := 2^23) (by positivity)
    have g := Nat.div_mul_le_self (pi80*m*half e) (2^23)
    rw [← Nat.shiftRight_eq_div_pow, ← ha] at f g
    have f : (pi80*m*half e : ℝ) < a*2^23 + 2^23 := by exact_mod_cast f
    have g : (a:ℝ)*2^23 ≤ pi80*m*half e := by exact_mod_cast g
    have e : (pi80*m*half e : ℝ) = pi80*z*2^23 := by rw [← hz]; field_simp
    rw [e] at f g
    have f : (pi80:ℝ)*z < a+1 := by nlinarith
    have g : (a:ℝ) ≤ pi80*z := by nlinarith
    have q1 := mul_le_mul_of_nonneg_right p1 (by linarith : 0 ≤ z)
    have q2 := mul_le_mul_of_nonneg_right p2 (by linarith : 0 ≤ z)
    rw [add_mul] at q2
    have a1 : (a:ℝ)/2^80 ≤ pi80/2^80*z := by rw [div_mul_eq_mul_div]; gcongr
    have a2 : (pi80:ℝ)/2^80*z ≤ a/2^80 + 1/2^80 := by rw [div_mul_eq_mul_div, ← add_div]; gcongr
    rw [abs_le]; constructor <;> linarith [show (1:ℝ)/2^79*4 + 1/2^80 ≤ 1/2^76 by norm_num]
  have pz : 3 ≤ π*z := by nlinarith [Real.pi_gt_three]
  have pz' : π*z ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have S2 : (1/√(π*z))^2*(π*z) = 1 := by rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp
  have S0 : 1/4 ≤ 1/√(π*z) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  generalize 1/√(π*z) = S at *
  generalize π*z = A at *
  have t0 : 0 ≤ (s:ℝ)/2^80 := by positivity
  have lo : (2:ℝ)^240 - 2^168 ≤ s*s*a := by
    have : (2:ℝ)^240 ≤ s*s*a + 2^168 := by exact_mod_cast (show 2^240 ≤ s*s*a + 2^168 by omega)
    linarith
  have hi : (s:ℝ)*s*a ≤ 2^240 + 2^168 := by exact_mod_cast hi
  have r1 : |((s:ℝ)/2^80)^2*(a/2^80) - 1| ≤ 1/2^72 := by
    rw [show ((s:ℝ)/2^80)^2*(a/2^80) - 1 = (s*s*a - 2^240)/2^240 by ring, abs_div, abs_of_pos (show (0:ℝ) < 2^240 by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : |(s:ℝ)*s*a - 2^240| ≤ 2^168 := by rw [abs_le]; constructor <;> linarith
    linarith [show (2:ℝ)^168*2^72 = 1*2^240 by norm_num]
  generalize (a:ℝ)/2^80 = B at *
  generalize (s:ℝ)/2^80 = t at *
  obtain ⟨b1, b2⟩ := abs_le.mp hA
  obtain ⟨c1, c2⟩ := abs_le.mp r1
  have t1 : t^2 ≤ 1 := by
    have : 2 ≤ B := by linarith [show (1:ℝ)/2^76 ≤ 1 by norm_num]
    nlinarith [show (1:ℝ)/2^72 ≤ 1 by norm_num, sq_nonneg t]
  have r2 : |t^2*A - 1| ≤ 1/2^71 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, show (1:ℝ)/2^72 + 1/2^76 ≤ 1/2^71 by norm_num]
  have r3 : |(t-S)*((t+S)*A)| ≤ 1/2^71 := by rwa [show (t-S)*((t+S)*A) = t^2*A - S^2*A by ring, S2]
  have w : 3/4 ≤ (t+S)*A := by nlinarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < (t+S)*A)] at r3
  have := abs_nonneg (t-S)
  nlinarith [show (1:ℝ)/2^71*2 = 1/2^70 by norm_num]

/-- `s*2^12/m`, rounded down. -/
def next (m s : ℕ) : ℕ := (s <<< 12)/m

theorem next_near {m s : ℕ} (hm : 2^23 ≤ m) {S : ℝ} (h : |(s:ℝ)/2^80 - S| ≤ 1/2^70) :
    |((next m s : ℕ) : ℝ)/2^80 - S*(2^12/m)| ≤ 1/2^70 := by
  have m0 : 0 < m := by omega
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have mr : (0:ℝ) < m := by positivity
  have f := Nat.lt_div_mul_add (a := s <<< 12) (b := m) m0
  have g := Nat.div_mul_le_self (s <<< 12) m
  change s <<< 12 < next m s*m + m at f
  change next m s*m ≤ s <<< 12 at g
  rw [Nat.shiftLeft_eq] at f g
  have f : (s:ℝ)*2^12 < next m s*m + m := by exact_mod_cast f
  have g : (next m s:ℝ)*m ≤ s*2^12 := by exact_mod_cast g
  generalize ((next m s : ℕ) : ℝ) = n at *
  have q0 : (0:ℝ) < 2^12/m := by positivity
  have q1 : (2:ℝ)^12/m ≤ 1/2^11 := by
    rw [div_le_div_iff₀ mr (by positivity)]; linarith [show (2:ℝ)^12*2^11 = 1*2^23 by norm_num]
  have k1 : n ≤ s*(2^12/m) := by rw [← mul_div_assoc, le_div_iff₀ mr]; exact g
  have k2 : s*(2^12/m) ≤ n+1 := by rw [← mul_div_assoc, div_le_iff₀ mr]; linarith
  have a : |n/2^80 - s/2^80*(2^12/m)| ≤ 1/2^80 := by
    rw [show n/2^80 - s/2^80*(2^12/m) = (n - s*(2^12/m))/2^80 by ring, abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr; rw [abs_le]; constructor <;> linarith
  have b : |(s/2^80 - S)*(2^12/m)| ≤ 1/2^70*(1/2^11) := by
    rw [abs_mul, abs_of_pos q0]; gcongr
  rw [show n/2^80 - S*(2^12/m) = (n/2^80 - s/2^80*(2^12/m)) + (s/2^80 - S)*(2^12/m) by ring]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by norm_num))

/-! ### The coefficients -/

/-- The pair that the kernel stores for one `k`. -/
def pairP (r : ℕ) (z : ℤ × ℤ) (x y : ℤ) : ℤ × ℤ := ((r*(x*z.1 + y*z.2)) >>> 183, (r*(y*z.1 - x*z.2)) >>> 183)

theorem pair_near (r : ℕ) (z : ℤ × ℤ) (x y : ℤ) :
    ‖(((pairP r z x y).1:ℂ) - (pairP r z x y).2*I)/2^57 - (r/2^80 : ℝ)*(((x:ℂ) - y*I)/2^80)*cx 80 z‖ ≤ 2/2^57 := by
  have h1 := floor_shift (r*(x*z.1 + y*z.2)) 183
  have h2 := floor_shift (r*(y*z.1 - x*z.2)) 183
  unfold pairP
  dsimp only
  generalize ((r*(x*z.1 + y*z.2)) >>> 183 : ℤ) = a at *
  generalize ((r*(y*z.1 - x*z.2)) >>> 183 : ℤ) = b at *
  push_cast at h1 h2
  have e : ((a:ℂ) - b*I)/2^57 - (r/2^80 : ℝ)*(((x:ℂ) - y*I)/2^80)*cx 80 z =
      (((a - r*(x*z.1 + y*z.2)/2^183 : ℝ) : ℂ) + ((-(b - r*(y*z.1 - x*z.2)/2^183) : ℝ) : ℂ)*I)/2^57 := by
    unfold cx; push_cast
    linear_combination ((r:ℂ)*y*z.2/2^240)*I_sq
  rw [e, norm_div, norm_pow2]
  gcongr
  refine (norm_le_parts _ _).trans ?_
  rw [abs_neg]; linarith

/-- The combination of `P` and `Q` for one `k`. -/
def combX (first : Bool) (p q : ℤ) : ℤ := cond first (p+q) (q-p)
def combY (first : Bool) (p q : ℤ) : ℤ := cond first (p-q) (p+q)

theorem comb_eq (first : Bool) (p q : ℤ) : ((combX first p q : ℂ) - combY first p q*I)/2^80 =
    kapP first*((p/2^80 : ℝ):ℂ) + kapQ first*((q/2^80 : ℝ):ℂ) := by
  cases first <;> simp only [combX, combY, kapP, kapQ, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

/-- One coefficient, from the errors of its factors. -/
theorem coef_err {first : Bool} {r : ℕ} {z : ℤ × ℤ} {p q σ : ℤ} {ρ P Q ε M : ℝ} {ω : ℂ} (hσ : σ = 1 ∨ σ = -1) (hω : ‖ω‖ = 1)
    (hr : |(r:ℝ)/2^80 - ρ| ≤ 1/2^70) (ρ0 : 0 ≤ ρ) (hz : ‖cx 80 z - ω‖ ≤ 1/2^71) (hp : |(p:ℝ)/2^80 - P| ≤ ε) (hq : |(q:ℝ)/2^80 - Q| ≤ ε)
    (size : ‖kapP first*(P:ℂ) + kapQ first*(Q:ℂ)‖ ≤ M) (hρ : ρ*M ≤ 2) (hε : ρ*ε ≤ 1/2^64) (hM : M+3*ε ≤ 2^10) :
    ‖(((pairP r z (σ*combX first p q) (σ*combY first p q)).1:ℂ) - (pairP r z (σ*combX first p q) (σ*combY first p q)).2*I)/2^57 -
        (σ:ℂ)*ρ*(kapP first*(P:ℂ) + kapQ first*(Q:ℂ))*ω‖ ≤ 9/4/2^57 := by
  have n := pair_near r z (σ*combX first p q) (σ*combY first p q)
  have e : (((σ*combX first p q : ℤ) : ℂ) - ((σ*combY first p q : ℤ) : ℂ)*I)/2^80 =
      σ*(kapP first*((p/2^80 : ℝ):ℂ) + kapQ first*((q/2^80 : ℝ):ℂ)) := by
    rw [← comb_eq]; push_cast; ring
  rw [e] at n
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hp
  have nσ : ‖(σ:ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have s2 : √2 ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  generalize hA : kapP first*((p/2^80 : ℝ):ℂ) + kapQ first*((q/2^80 : ℝ):ℂ) = A at n
  generalize hB : kapP first*(P:ℂ) + kapQ first*(Q:ℂ) = B at *
  have dA : ‖A - B‖ ≤ 3*ε := by
    rw [← hA, ← hB, show kapP first*((p/2^80 : ℝ):ℂ) + kapQ first*((q/2^80 : ℝ):ℂ) - (kapP first*(P:ℂ) + kapQ first*(Q:ℂ)) =
      kapP first*((p/2^80 - P : ℝ):ℂ) + kapQ first*((q/2^80 - Q : ℝ):ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, (kap_norm first).1, (kap_norm first).2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul s2 hp (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul s2 hq (abs_nonneg _) (by norm_num)
    linarith
  have nA : ‖A‖ ≤ M+3*ε := by have := norm_le_norm_add_norm_sub' A B; linarith
  have nZ : ‖cx 80 z‖ ≤ 1+1/2^71 := by have := norm_le_norm_add_norm_sub' (cx 80 z) ω; linarith
  have M0 : 0 ≤ M := (norm_nonneg _).trans size
  have split : ((r/2^80 : ℝ):ℂ)*(σ*A)*cx 80 z - σ*ρ*B*ω =
      σ*((((r/2^80 - ρ : ℝ):ℂ)*A*cx 80 z) + ((ρ:ℂ)*(A-B)*cx 80 z) + (ρ:ℂ)*B*(cx 80 z - ω)) := by push_cast; ring
  have d : ‖((r/2^80 : ℝ):ℂ)*(σ*A)*cx 80 z - σ*ρ*B*ω‖ ≤ 1/2^70*2^10*(1+1/2^71) + 3*(1/2^64)*(1+1/2^71) + 2*(1/2^71) := by
    rw [split, norm_mul, nσ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := nA.trans hM
      gcongr
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ0]
      have : ρ*‖A-B‖ ≤ 3*(1/2^64) := by have := mul_le_mul_of_nonneg_left dA ρ0; linarith
      gcongr
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ0]
      have : ρ*‖B‖ ≤ 2 := (mul_le_mul_of_nonneg_left size ρ0).trans hρ
      gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add n d).trans ?_)
  norm_num

/-! ### One block -/

/-- The kernel's factor for `k`. -/
def nextIter (m : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k+1, s => next m (nextIter m k s)

theorem nextIter_near {m s : ℕ} (hm : 2^23 ≤ m) {S : ℝ} (h : |(s:ℝ)/2^80 - S| ≤ 1/2^70) (k : ℕ) :
    |((nextIter m k s : ℕ) : ℝ)/2^80 - S*(2^12/m)^k| ≤ 1/2^70 := by
  induction k with
  | zero => simpa [nextIter] using h
  | succ k ih => have := next_near hm ih; rwa [mul_assoc, ← pow_succ] at this

/-- The coefficients `a_k`, `b_k`. -/
def coefP (first : Bool) (m s : ℕ) (z : ℤ × ℤ) (p q : Five) (k : ℕ) : ℤ × ℤ :=
  pairP (nextIter m k s) z ((-1)^k*combX first (p.get k) (q.get k)) ((-1)^k*combY first (p.get k) (q.get k))

theorem coefF_eq {α : Type} (first : Bool) (m s : ℕ) (z : ℤ × ℤ) (p q : Five) (v0 v1 v2 v3 v4 : Vec × Vec) (f : List (ℤ × Vec) → α) :
    coefF first m s z p q [v0, v1, v2, v3, v4] f =
      f [((coefP first m s z p q 0).1, v0.1), ((coefP first m s z p q 0).2, v0.2), ((coefP first m s z p q 1).1, v1.1),
        ((coefP first m s z p q 1).2, v1.2), ((coefP first m s z p q 2).1, v2.1), ((coefP first m s z p q 2).2, v2.2),
        ((coefP first m s z p q 3).1, v3.1), ((coefP first m s z p q 3).2, v3.2), ((coefP first m s z p q 4).1, v4.1),
        ((coefP first m s z p q 4).2, v4.2)] := by
  have e0 (x : ℤ) : (-1:ℤ)^0*x = x := by ring
  have e1 (x : ℤ) : (-1:ℤ)^1*x = -x := by ring
  have e2 (x : ℤ) : (-1:ℤ)^2*x = x := by ring
  have e3 (x : ℤ) : (-1:ℤ)^3*x = -x := by ring
  have e4 (x : ℤ) : (-1:ℤ)^4*x = x := by ring
  cases first <;> simp only [coefF, coefP, pairF, forceNat_eq, forceInt_eq, Bool.cond_true, Bool.cond_false, e0, e1, e2, e3, e4] <;> rfl

/-- The factor `1/√(πx)` at the center. -/
noncomputable def rootS (e m : ℕ) : ℝ := 1/√(π*(m*half e/2^23))

theorem coefP_near (first : Bool) {ds : List ℤ} (hd : Sums ds) {e m s : ℕ} {z : ℤ × ℤ} {p q : Five} (hm : 2^23 ≤ m)
    (hs : |(s:ℝ)/2^80 - rootS e m| ≤ 1/2^70) (hz : ‖cx 80 z - rotor (arg e m)‖ ≤ 1/2^71)
    (hp : ∀ k < 5, |((p.get k : ℤ) : ℝ)/2^80 - evens (fun j => (8/arg e m)^j*(five j).get k) ds 0| ≤ 24*(70*2^(7*k))/2^80)
    (hq : ∀ k < 5, |((q.get k : ℤ) : ℝ)/2^80 - odds (fun j => (8/arg e m)^j*(five j).get k) ds 0| ≤ 24*(70*2^(7*k))/2^80)
    {k : ℕ} (hk : k < 5) :
    ‖(((coefP first m s z p q k).1:ℂ) - (coefP first m s z p q k).2*I)/2^57 - coefE first ds e m k‖ ≤ 9/4/2^57 ∧
      ‖coefE first ds e m k‖ ≤ if k = 0 then 21/25 else 8/5/2^(9*k) := by
  obtain ⟨S0, S1⟩ := root_le (e := e) hm
  change 0 < rootS e m at S0
  change √2*rootS e m ≤ 4/5 at S1
  have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith [show (0:ℝ) < 2^23 by positivity]
  have q0 : (0:ℝ) ≤ 2^12/m := by positivity
  have q1 : (2:ℝ)^12/m ≤ 1/2^11 := by
    rw [div_le_div_iff₀ m0 (by positivity)]; linarith [show (2:ℝ)^12*2^11 = 1*2^23 by norm_num]
  have qk : ((2:ℝ)^12/m)^k ≤ 1/2^(11*k) := by
    calc ((2:ℝ)^12/m)^k ≤ (1/2^11)^k := by gcongr
      _ = _ := by rw [div_pow, one_pow, ← pow_mul]
  have a0 : 0 < arg e m := lt_of_lt_of_le (by norm_num) (arg_ge hm)
  have r1 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have S2 : rootS e m ≤ 4/5 := (le_mul_of_one_le_left S0.le r1).trans S1
  have cn (W : ℕ → ℚ) (hW : ∀ j, |((five j).get k : ℝ)| ≤ (W j : ℝ)) {b : ℚ} (hb : qsum W ds 0 ≤ b) :
      ‖csum (kapP first) (kapQ first) (fun j => (8/arg e m)^j*(five j).get k) ds 0‖ ≤ √2*b := by
    refine (csum_norm (kap_norm first).1 (kap_norm first).2 (W := fun j => (W j : ℝ)) (fun j => ?_) ds 0).trans ?_
    · have v1 : |(8/arg e m)^j| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) ((div_le_one a0).mpr (arg_ge hm))
      rw [abs_mul]
      exact (mul_le_mul v1 (hW j) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
    · rw [← asum_cast]; gcongr
  have fp (j : ℕ) : (0:ℝ) ≤ ((five j).get k : ℤ) := by
    have : 0 ≤ (five j).get k := by
      interval_cases k <;> simp only [five, Five.get] <;> positivity
    exact_mod_cast this
  have big := cn (fun j => (five j).get k) (fun j => by push_cast; rw [abs_of_nonneg (fp j)]) (hd.size k hk)
  have E : coefE first ds e m k = (((-1:ℤ)^k : ℤ) : ℂ)*(rootS e m*(2^12/m)^k : ℝ)*
      (kapP first*(evens (fun j => (8/arg e m)^j*(five j).get k) ds 0 : ℝ) + kapQ first*(odds (fun j => (8/arg e m)^j*(five j).get k) ds 0 : ℝ))*
        rotor (arg e m) := by
    unfold coefE rootS; rw [csum_split]; push_cast; ring
  constructor
  · rw [E]
    rw [csum_split] at big
    push_cast at big
    have ex : rootS e m*(2^12/m)^k ≤ 4/5/2^(11*k) := by
      calc rootS e m*(2^12/m)^k ≤ 4/5*(1/2^(11*k)) := by gcongr
        _ = _ := by ring
    have e1 : rootS e m*(2^12/m)^k*√2 ≤ 4/5/2^(11*k) := by
      calc rootS e m*(2^12/m)^k*√2 = (√2*rootS e m)*(2^12/m)^k := by ring
        _ ≤ 4/5*(1/2^(11*k)) := by gcongr
        _ = _ := by ring
    have s2 : √2 ≤ 283/200 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine coef_err (M := √2*2^(2*k+1)) (ε := 24*(70*2^(7*k))/2^80) ?_ (rotor_norm _) ?_ (by positivity) hz (hp k hk) (hq k hk) big ?_ ?_ ?_
    · rcases Nat.even_or_odd k with h | h
      · left; exact h.neg_one_pow
      · right; exact h.neg_one_pow
    · exact nextIter_near hm hs k
    · rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right e1 (by positivity)).trans ?_
      interval_cases k <;> norm_num
    · refine (mul_le_mul_of_nonneg_right ex (by positivity)).trans ?_
      interval_cases k <;> norm_num
    · have : √2*2^(2*k+1) ≤ 283/200*2^(2*k+1) := by gcongr
      refine (add_le_add_left this _).trans ?_
      interval_cases k <;> norm_num
  · rw [show coefE first ds e m k = (((-1)^k*(rootS e m*(2^12/m)^k) : ℝ) : ℂ)*csum (kapP first) (kapQ first)
      (fun j => (8/arg e m)^j*(five j).get k) ds 0*rotor (arg e m) from rfl, norm_mul, rotor_norm, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    split
    · next h =>
      subst h
      have b := cn (fun _ => 1) (fun j => by simp [five, Five.get]) hd.first
      rw [pow_zero, mul_one]
      calc _ ≤ rootS e m*(√2*((21/20 : ℚ) : ℝ)) := by gcongr
        _ = (√2*rootS e m)*(21/20) := by push_cast; ring
        _ ≤ 4/5*(21/20) := by gcongr
        _ = _ := by norm_num
    · push_cast at big
      calc _ ≤ rootS e m*(1/2^(11*k))*(√2*2^(2*k+1)) := by gcongr
        _ = (√2*rootS e m)*(2^(2*k+1)/2^(11*k)) := by ring
        _ ≤ 4/5*(2^(2*k+1)/2^(11*k)) := by gcongr
        _ = _ := by rw [show 11*k = 2*k+9*k by ring, pow_add, pow_add]; field_simp; ring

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
  rw [show (((a:ℝ) : ℂ) + ((-b : ℝ) : ℂ)*I) = ((a:ℂ) - b*I)/2^57*2^57 by push_cast; field_simp; ring, norm_mul, norm_pow2, abs_neg] at p
  have c (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast [c]
  nlinarith [show (0:ℝ) < 2^57 by positivity]

/-- The lanes of a block hold the function. -/
theorem lanes_near (first : Bool) {ds : List ℤ} (hd : Sums ds) {e m s : ℕ} {z : ℤ × ℤ} {p q : Five} (hm : 2^23+2^14 ≤ m)
    (hs : |(s:ℝ)/2^80 - rootS e m| ≤ 1/2^70) (hz : ‖cx 80 z - rotor (arg e m)‖ ≤ 1/2^71)
    (hp : ∀ k < 5, |((p.get k : ℤ) : ℝ)/2^80 - evens (fun j => (8/arg e m)^j*(five j).get k) ds 0| ≤ 24*(70*2^(7*k))/2^80)
    (hq : ∀ k < 5, |((q.get k : ℤ) : ℝ)/2^80 - odds (fun j => (8/arg e m)^j*(five j).get k) ds 0| ≤ 24*(70*2^(7*k))/2^80)
    {vs : List (Vec × Vec)} (hv : Rows 15 (2^e/2^20) vs) :
    ∃ l g B, (∀ {α : Type} (f : List (ℤ × Vec) → α), coefF first m s z p q vs f = f l) ∧ LComb (2^15) l g B ∧ B ≤ 2^58 ∧
      ∀ i < 2^15, |g i| < 2^112 ∧ |(g i:ℝ)/2^111 - scaled first ds e (m-2^14+i)| ≤ 27/8/2^48 := by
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
  have c0 := coefP_near first hd (p := p) (q := q) (by omega) hs hz hp hq (k := 0) (by decide)
  have c1 := coefP_near first hd (p := p) (q := q) (by omega) hs hz hp hq (k := 1) (by decide)
  have c2 := coefP_near first hd (p := p) (q := q) (by omega) hs hz hp hq (k := 2) (by decide)
  have c3 := coefP_near first hd (p := p) (q := q) (by omega) hs hz hp hq (k := 3) (by decide)
  have c4 := coefP_near first hd (p := p) (q := q) (by omega) hs hz hp hq (k := 4) (by decide)
  simp only [↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (3 = 0) by decide, show ¬ (4 = 0) by decide] at c0 c1 c2 c3 c4
  have co := fun {α : Type} (f : List (ℤ × Vec) → α) => coefF_eq first m s z p q v0 v1 v2 v3 v4 f
  generalize coefP first m s z p q 0 = a0 at *
  generalize coefP first m s z p q 1 = a1 at *
  generalize coefP first m s z p q 2 = a2 at *
  generalize coefP first m s z p q 3 = a3 at *
  generalize coefP first m s z p q 4 = a4 at *
  refine ⟨_, _, _, co, .cons hu0 (.cons hw0 (.cons hu1 (.cons hw1 (.cons hu2 (.cons hw2 (.cons hu3 (.cons hw3 (.cons hu4 (.cons hw4 .nil))))))))), ?_, ?_⟩
  · have b0 := pair_size c0.1 c0.2
    have b1 := pair_size c1.1 c1.2
    have b2 := pair_size c2.1 c2.2
    have b3 := pair_size c3.1 c3.2
    have b4 := pair_size c4.1 c4.2
    have : ((a0.1.natAbs + (a0.2.natAbs + (a1.1.natAbs + (a1.2.natAbs + (a2.1.natAbs + (a2.2.natAbs + (a3.1.natAbs + (a3.2.natAbs +
        (a4.1.natAbs + (a4.2.natAbs + 0))))))))) : ℕ) : ℝ) ≤ ((2^58 : ℕ) : ℝ) := by
      push_cast at b0 b1 b2 b3 b4 ⊢
      norm_num at b0 b1 b2 b3 b4 ⊢
      linarith
    exact_mod_cast this
  · intro i hi
    have t0 := term_near c0.1 c0.2 (h0 i hi) (point_norm 0 hi)
    have t1 := term_near c1.1 c1.2 (h1 i hi) (point_norm 1 hi)
    have t2 := term_near c2.1 c2.2 (h2 i hi) (point_norm 2 hi)
    have t3 := term_near c3.1 c3.2 (h3 i hi) (point_norm 3 hi)
    have t4 := term_near c4.1 c4.2 (h4 i hi) (point_norm 4 hi)
    have ty := taylor_block first hd (e := e) hm hi
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ty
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
    have p0 : ‖coefE first ds e m 0*point (2^e/2^20) 0 i‖ ≤ 21/25 := by
      rw [norm_mul]; exact (mul_le_mul c0.2 (point_norm 0 hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have p1 : ‖coefE first ds e m 1*point (2^e/2^20) 1 i‖ ≤ 8/5/2^(9*1) := by
      rw [norm_mul]; exact (mul_le_mul c1.2 (point_norm 1 hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have p2 : ‖coefE first ds e m 2*point (2^e/2^20) 2 i‖ ≤ 8/5/2^(9*2) := by
      rw [norm_mul]; exact (mul_le_mul c2.2 (point_norm 2 hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have p3 : ‖coefE first ds e m 3*point (2^e/2^20) 3 i‖ ≤ 8/5/2^(9*3) := by
      rw [norm_mul]; exact (mul_le_mul c3.2 (point_norm 3 hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have p4 : ‖coefE first ds e m 4*point (2^e/2^20) 4 i‖ ≤ 8/5/2^(9*4) := by
      rw [norm_mul]; exact (mul_le_mul c4.2 (point_norm 4 hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    generalize coefE first ds e m 0*point (2^e/2^20) 0 i = Y0 at *
    generalize coefE first ds e m 1*point (2^e/2^20) 1 i = Y1 at *
    generalize coefE first ds e m 2*point (2^e/2^20) 2 i = Y2 at *
    generalize coefE first ds e m 3*point (2^e/2^20) 3 i = Y3 at *
    generalize coefE first ds e m 4*point (2^e/2^20) 4 i = Y4 at *
    rw [scaled_re]
    generalize csum (kapP first) (kapQ first) (fun j => 1/√(π*((m-2^14+i : ℕ)*half e/2^23))*(8/arg e (m-2^14+i))^j) ds 0*
      rotor (arg e (m-2^14+i)) = Z at *
    have sum : (((a0.1*u0 i + (a0.2*w0 i + (a1.1*u1 i + (a1.2*w1 i + (a2.1*u2 i + (a2.2*w2 i + (a3.1*u3 i + (a3.2*w3 i +
        (a4.1*u4 i + (a4.2*w4 i + 0))))))))) : ℤ) : ℝ))/2^111 = (X0+X1+X2+X3+X4).re := by
      simp only [Complex.add_re, r0, r1, r2, r3, r4]; push_cast; ring
    have near : ‖(X0+X1+X2+X3+X4) - Z‖ ≤ 27/8/2^48 := by
      rw [show (X0+X1+X2+X3+X4) - Z = (X0-Y0) + (X1-Y1) + (X2-Y2) + (X3-Y3) + (X4-Y4) - (Z - (Y0+Y1+Y2+Y3+Y4)) by ring]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t0 t1)) t2)) t3)) t4)) ty).trans ?_)
      norm_num
    constructor
    · have nz : ‖X0+X1+X2+X3+X4‖ ≤ 1 := by
        have q0 := norm_le_norm_add_norm_sub' X0 Y0
        have q1 := norm_le_norm_add_norm_sub' X1 Y1
        have q2 := norm_le_norm_add_norm_sub' X2 Y2
        have q3 := norm_le_norm_add_norm_sub' X3 Y3
        have q4 := norm_le_norm_add_norm_sub' X4 Y4
        refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
        norm_num at t0 t1 t2 t3 t4 p0 p1 p2 p3 p4 ⊢
        linarith
      have := (Complex.abs_re_le_norm _).trans nz
      rw [← sum, abs_div, abs_of_pos (show (0:ℝ) < 2^111 by positivity), div_le_one (by positivity)] at this
      have : |a0.1*u0 i + (a0.2*w0 i + (a1.1*u1 i + (a1.2*w1 i + (a2.1*u2 i + (a2.2*w2 i + (a3.1*u3 i + (a3.2*w3 i +
        (a4.1*u4 i + (a4.2*w4 i + 0)))))))))| ≤ 2^111 := by exact_mod_cast this
      exact lt_of_le_of_lt this (by norm_num)
    · have := (Complex.abs_re_le_norm _).trans near
      rwa [Complex.sub_re, ← sum] at this

/-! ### The seed -/

theorem ones_one : ones 1 = 1 := by simp [ones, pack]

theorem seed_ok {z : ℤ × ℤ} {h : ℝ} (hz : ‖cx 80 z - rotor (2^14*h)‖ ≤ 1/2^70) :
    ∃ vs, Rows 0 h vs ∧ ∀ {α : Type} (f : List (Vec × Vec) → α), seedF z f = f vs := by
  have c := cut_near 54 26 z.1 z.2
  rw [show 54+26 = 80 by rfl] at c
  have n : ‖cx 54 (z.1 >>> 26, z.2 >>> 26) - rotor (2^14*h)‖ ≤ 17/2/2^56 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (cx 80 z) _).trans ((add_le_add c hz).trans (by norm_num))
  refine ⟨_, ?_, fun f => by simp only [seedF, forceNat_eq]; rfl⟩
  generalize z.1 >>> 26 = x at *
  generalize z.2 >>> 26 = y at *
  have sm := lane_small (rotor_norm (2^14*h)).le (by norm_num) n
  obtain ⟨x1, x2⟩ := abs_le.mp sm.1
  obtain ⟨y1, y2⟩ := abs_le.mp sm.2
  -- the vector with the one value `u`
  have ok (u : ℤ) (h1 : -2^55 ≤ u) (h2 : u ≤ 2^55) : VOk 1 (fun _ => u) ((u + 2^55).toNat, (2^55 - u).toNat) := by
    refine ⟨?_, ?_, fun i _ => abs_le.mpr ⟨h1, h2⟩⟩
    · dsimp only; rw [Int.toNat_of_nonneg (by linarith), ones_one]; simp [ipack]
    · dsimp only; rw [Int.toNat_of_nonneg (by linarith), ones_one]; simp [ipack]
  have neg (u : ℤ) (h1 : -2^55 ≤ u) (h2 : u ≤ 2^55) : VOk 1 (fun _ => -u) ((2^55 - u).toNat, (u + 2^55).toNat) := by
    have := ok (-u) (by linarith) (by linarith)
    rwa [show -u + 2^55 = 2^55 - u by ring, show 2^55 - -u = u + 2^55 by ring] at this
  have conj : ‖((x:ℂ) + ((-y : ℤ) : ℂ)*I)/2^54 - rotor (((0:ℕ)-2^14)*h)‖ ≤ 17/2/2^56 := by
    have e : ((x:ℂ) + ((-y : ℤ) : ℂ)*I)/2^54 - rotor (((0:ℕ)-2^14)*h) = (starRingEnd ℂ) (cx 54 (x, y) - rotor (2^14*h)) := by
      rw [show (((0:ℕ):ℝ)-2^14)*h = -(2^14*h) by push_cast; ring, rotor_eq, rotor_eq, Real.cos_neg, Real.sin_neg]
      unfold cx
      simp only [map_sub, map_div₀, map_add, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
      push_cast; ring
    rw [e, Complex.norm_conj]; exact n
  have er (k : ℕ) : 17/2/2^56 ≤ rowErr 0 k := by
    unfold rowErr
    have : (1:ℝ) ≤ (1+2^0/2^14)^k := one_le_pow₀ (by norm_num)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    calc (17/2/2^56 : ℝ) ≤ ((0:ℕ)+1)*(9+2*k)/2^56*1 := by
          rw [mul_one]; gcongr; push_cast; linarith
      _ ≤ _ := by gcongr
  have even (k : ℕ) (hk : (-1:ℝ)^k = 1) : Row (2^0) (point h k) (rowErr 0 k)
      (((x + 2^55).toNat, (2^55 - x).toNat), ((2^55 - y).toNat, (y + 2^55).toNat)) := by
    refine ⟨_, _, ok x x1 x2, neg y y1 y2, fun i hi => ?_⟩
    have i0 : i = 0 := by simpa using hi
    subst i0
    refine le_trans (le_of_eq ?_) (conj.trans (er k))
    unfold lane point
    rw [show ((((0:ℕ):ℝ)-2^14)/2^14)^k = 1 by rw [show (((0:ℕ):ℝ)-2^14)/2^14 = -1 by norm_num, hk]]
    simp
  have odd (k : ℕ) (hk : (-1:ℝ)^k = -1) : Row (2^0) (point h k) (rowErr 0 k)
      (((2^55 - x).toNat, (x + 2^55).toNat), ((y + 2^55).toNat, (2^55 - y).toNat)) := by
    refine ⟨_, _, neg x x1 x2, ok y y1 y2, fun i hi => ?_⟩
    have i0 : i = 0 := by simpa using hi
    subst i0
    refine le_trans (le_of_eq ?_) (conj.trans (er k))
    unfold lane point
    rw [show ((((0:ℕ):ℝ)-2^14)/2^14)^k = -1 by rw [show (((0:ℕ):ℝ)-2^14)/2^14 = -1 by norm_num, hk], ← norm_neg]
    congr 1
    push_cast; ring
  refine ⟨rfl, fun j hj => ?_⟩
  have hj : j < 5 := by simpa using hj
  interval_cases j
  · exact even 0 (by norm_num)
  · exact odd 1 (by norm_num)
  · exact even 2 (by norm_num)
  · exact odd 3 (by norm_num)
  · exact even 4 (by norm_num)

/-! ### The blocks of a chunk -/

/-- What a sweep says about the input `M`. -/
def Seen (first : Bool) (ds : List ℤ) (deep : ℕ → Bool) (e M : ℕ) : Prop :=
  ∃ V : ℤ, |(V:ℝ)/2^111 - scaled first ds e M| ≤ 27/8/2^48 ∧ (Far V.natAbs ∨ deep M = true)

theorem rowsF_eq {α : Type} (j : ℕ) (ds : List ℤ) (f : List (ℤ × Five) → α) : rowsF j ds f = f (rows j ds) := by
  induction ds generalizing j f with
  | nil => rfl
  | cons d ds ih => simp only [rowsF, forceInt_eq, Five.force, ih, rows]

/-- The constants of the tests. -/
def tests : Tests := ⟨lvl (2^15) (57*2^63) 84, lvl (2^15) (24*2^63) 79, lvl (2^15) (31*2^62) 73, sml (2^15) 108, sml (2^15) 103,
  sml (2^15) 97, 2^113*ones (2^15)⟩

/-- The same constants for any vector of ones `o`. -/
def testsOf (o : ℕ) : Tests := ⟨⟨57*2^63*o, (2^84-1)*o, (2^113+2*(57*2^63)-1)*o⟩, ⟨24*2^63*o, (2^79-1)*o, (2^113+2*(24*2^63)-1)*o⟩,
  ⟨31*2^62*o, (2^73-1)*o, (2^113+2*(31*2^62)-1)*o⟩, ⟨2^108*o, (2^113-2^(108+1))*o⟩, ⟨2^103*o, (2^113-2^(103+1))*o⟩,
  ⟨2^97*o, (2^113-2^(97+1))*o⟩, 2^113*o⟩

theorem testsF_of {α : Type} (o : ℕ) (f : Tests → α) : testsF o f = f (testsOf o) := by
  simp only [testsF, levelF, smallF, forceNat_eq, Nat.mul_eq, testsOf]

theorem testsOf_eq : testsOf (ones (2^15)) = tests := rfl

theorem testsF_eq {α : Type} (f : Tests → α) : testsF (ones (2^15)) f = f tests := by
  rw [testsF_of, testsOf_eq]

/-- The Newton steps, whatever they give. -/
theorem rootF_some {α : Type} (a n s : ℕ) : ∃ s', ∀ f : ℕ → α, rootF a n s f = f s' := by
  induction n generalizing s with
  | zero => exact ⟨s, fun f => rfl⟩
  | succ n ih =>
    obtain ⟨s', h⟩ := ih (Nat.shiftRight (Nat.mul s (Nat.sub (3*2^80) (Nat.shiftRight (Nat.mul (Nat.mul s s) a) 160))) 81)
    exact ⟨s', fun f => by simp only [rootF, forceNat_eq]; exact h f⟩

theorem gatherF_some (v : ℕ) (D : List (ℤ × Five)) (p : ℕ) (x y : Five) :
    ∃ x' y', ∀ {α : Type} (f : Five → Five → α), gatherF v D p x y f = f x' y' := by
  induction D generalizing p x y with
  | nil => exact ⟨x, y, fun f => rfl⟩
  | cons d D ih =>
    obtain ⟨d, B⟩ := d
    generalize ht : ((d*(p:ℤ)) >>> 80 : ℤ) = t
    obtain ⟨x', y', h⟩ := ih (Nat.shiftRight (Nat.mul p v) 80) y ⟨x.a + t*B.a, x.b + t*B.b, x.c + t*B.c, x.d + t*B.d, x.e + t*B.e⟩
    exact ⟨x', y', fun f => by simp only [gatherF, forceInt_eq, forceNat_eq, Five.force, ht]; exact h f⟩

theorem coefF_some (first : Bool) (m s : ℕ) (z : ℤ × ℤ) (p q : Five) {vs : List (Vec × Vec)} (hv : vs.length = 5) :
    ∃ l, ∀ {α : Type} (f : List (ℤ × Vec) → α), coefF first m s z p q vs f = f l := by
  match vs, hv with
  | [v0, v1, v2, v3, v4], _ => exact ⟨_, fun f => coefF_eq first m s z p q v0 v1 v2 v3 v4 f⟩

theorem comb_some (l : List (ℤ × Vec)) (a b : ℕ) : ∃ a' b', ∀ {α : Type} (f : ℕ → ℕ → α), comb l a b f = f a' b' := by
  induction l generalizing a b with
  | nil => exact ⟨a, b, fun f => rfl⟩
  | cons c l ih =>
    obtain ⟨c, v⟩ := c
    rcases c with c | c
    · obtain ⟨a', b', h⟩ := ih (Nat.add a (Nat.mul c v.1)) (Nat.add b c)
      exact ⟨a', b', fun f => h f⟩
    · obtain ⟨a', b', h⟩ := ih (Nat.add a (Nat.mul (Nat.succ c) v.2)) (Nat.add b (Nat.succ c))
      exact ⟨a', b', fun f => h f⟩

theorem ratio_near {e m : ℕ} (hm : 2^23 ≤ m) : |(((2^103 >>> e)/m : ℕ) : ℝ)/2^80 - 8/arg e m| ≤ 2/2^80 ∧ (2^103 >>> e)/m ≤ 2^80 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have p : 0 < 2^e*m := by positivity
  have f := Nat.lt_div_mul_add (a := 2^103) (b := 2^e*m) p
  have g := Nat.div_mul_le_self (2^103) (2^e*m)
  constructor
  · have e1 : 8/arg e m = 2^103/(2^e*m)/2^80 := by
      unfold arg; field_simp; norm_num
    generalize 2^103/(2^e*m) = q at f g
    have p' : (0:ℝ) < 2^e*m := by positivity
    have f : (2:ℝ)^103 < q*(2^e*m) + 2^e*m := by exact_mod_cast f
    have g : (q:ℝ)*(2^e*m) ≤ 2^103 := by exact_mod_cast g
    have h1 : (q:ℝ) ≤ 2^103/(2^e*m) := by rwa [le_div_iff₀ p']
    have h2 : (2:ℝ)^103/(2^e*m) ≤ q+1 := by rw [div_le_iff₀ p']; linarith
    rw [e1, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr
    rw [abs_le]; constructor <;> linarith
  · refine Nat.div_le_of_le_mul ?_
    have : 1 ≤ 2^e := Nat.one_le_two_pow
    calc 2^103 = 1*2^23*2^80 := by norm_num
      _ ≤ 2^e*m*2^80 := by gcongr

end AsIfReal.BesselJ
