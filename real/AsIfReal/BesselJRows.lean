import AsIfReal.BesselJPack

/-!
The doublings: after `m` of them, row `k` holds `(c/2^14)^k*e^(i*c*h)` for `c = -2^14+i`, `i < 2^m`, with the
error `(m+1)*(9+2k)*(1+2^m/2^14)^k/2^56`.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex

open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- The complex number in lane `i`. -/
noncomputable def lane (u w : ℕ → ℤ) (i : ℕ) : ℂ := ((u i : ℂ) + w i*I)/2^54

/-- `v` holds the real and the imaginary parts of `f`, up to `e`. -/
def Row (n : ℕ) (f : ℕ → ℂ) (e : ℝ) (v : Vec × Vec) : Prop :=
  ∃ u w : ℕ → ℤ, VOk n u v.1 ∧ VOk n w v.2 ∧ ∀ i < n, ‖lane u w i - f i‖ ≤ e

/-! ### The sum of a row -/

/-- `Σ_l b_l*2^(-d*(k-l))*F_l`. -/
noncomputable def sumF (d : ℕ) (F : ℕ → ℂ) : List ℕ → ℕ → ℕ → ℂ
  | [], _, _ => 0
  | b::bs, k, l => (b/2^(d*k) : ℝ)*F l + sumF d F bs (k-1) (l+1)

noncomputable def sumG (d : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | b::bs, k => b/2^(d*k) + sumG d bs (k-1)

noncomputable def sumE (d : ℕ) (e : ℕ → ℝ) : List ℕ → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | b::bs, k, l => (2 + 9/4*(b/2^(d*k)))/2^56*(1+1/2^30) + b/2^(d*k)*e l + sumE d e bs (k-1) (l+1)

theorem sumG_nonneg (d : ℕ) (bs : List ℕ) (k : ℕ) : 0 ≤ sumG d bs k := by
  induction bs generalizing k with
  | nil => exact le_rfl
  | cons b bs ih => rw [sumG]; exact add_nonneg (by positivity) (ih _)

theorem parts_le (a b : ℝ) : |a| + |b| ≤ 3/2*‖(a:ℂ) + b*I‖ := by
  have h : ‖(a:ℂ) + b*I‖ = √(a^2+b^2) := Complex.norm_add_mul_I a b
  rw [h]
  have s := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have s0 := Real.sqrt_nonneg (a^2+b^2)
  have t := sq_abs a
  have t' := sq_abs b
  by_contra c
  have c := not_le.mp c
  nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg (|a|-|b|)]

/-- One coefficient `b*(c, s)/2^(d*k)`. -/
theorem coef_near {z : ℤ × ℤ} {ω : ℂ} (hz : ‖cx 56 z - ω‖ ≤ 9/4/2^56) (b r : ℕ) :
    ‖cx 56 ((b*z.1) >>> r, (b*z.2) >>> r) - (b/2^r : ℝ)*ω‖ ≤ (2 + 9/4*(b/2^r))/2^56 := by
  have c := cut_near 56 r (b*z.1) (b*z.2)
  have e : cx (56+r) ((b*z.1 : ℤ), (b*z.2 : ℤ)) = (b/2^r : ℝ)*cx 56 z := by
    unfold cx; push_cast; rw [pow_add]; field_simp
  rw [e] at c
  have g0 : (0:ℝ) ≤ b/2^r := by positivity
  have m : ‖((b/2^r : ℝ):ℂ)*(cx 56 z - ω)‖ ≤ b/2^r*(9/4/2^56) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g0]; gcongr
  rw [show cx 56 ((b*z.1) >>> r, (b*z.2) >>> r) - (b/2^r : ℝ)*ω =
    (cx 56 ((b*z.1) >>> r, (b*z.2) >>> r) - (b/2^r : ℝ)*cx 56 z) + (b/2^r : ℝ)*(cx 56 z - ω) by ring]
  refine (norm_add_le _ _).trans ((add_le_add c m).trans (le_of_eq ?_))
  ring

theorem termsF_spec {n d : ℕ} {z : ℤ × ℤ} {ω : ℂ} {F : ℕ → ℕ → ℂ} {e : ℕ → ℝ} (hω : ‖ω‖ = 1)
    (hz : ‖cx 56 z - ω‖ ≤ 9/4/2^56) (hF : ∀ l, ∀ i < n, ‖F l i‖ ≤ 1) (he : ∀ l, e l ≤ 1/2^30) :
    ∀ (bs : List ℕ) (k l : ℕ) (vs : List (Vec × Vec)), bs.length ≤ vs.length →
    (∀ j (hj : j < vs.length), Row n (F (l+j)) (e (l+j)) vs[j]) →
    ∃ x y gx gy B, (∀ {α : Type} (f : List (ℤ × Vec) → List (ℤ × Vec) → α), termsF d z bs k vs f = f x y) ∧
      LComb n x gx B ∧ LComb n y gy B ∧ (B:ℝ) ≤ 3/2*(2^56*sumG d bs k + 5*(bs.length + sumG d bs k)) ∧
      ∀ i < n, ‖((gx i : ℂ) + gy i*I)/2^110 - ω*sumF d (F · i) bs k l‖ ≤ sumE d e bs k l
  | [], k, l, vs, _, _ => by
    refine ⟨[], [], _, _, 0, fun f => by cases vs <;> rfl, .nil, .nil, by simp [sumG], fun i _ => ?_⟩
    simp [sumF, sumE]
  | b::bs, k, l, [], h, _ => by simp at h
  | b::bs, k, l, v::vs, h, rows => by
    obtain ⟨x, y, gx, gy, B, ef, hx, hy, hB, near⟩ := termsF_spec (d := d) hω hz hF he bs (k-1) (l+1) vs (by simpa using h)
      (fun j hj => by
        have := rows (j+1) (by simpa using hj)
        rwa [show l+(j+1) = l+1+j by omega] at this)
    obtain ⟨u, w, hu, hw, hv⟩ := rows 0 (by simp)
    rw [Nat.add_zero] at hv
    simp only [List.getElem_cons_zero] at hu hw
    generalize hc : ((b*z.1) >>> (d*k) : ℤ) = c
    generalize hs : ((b*z.2) >>> (d*k) : ℤ) = s
    have co := coef_near hz b (d*k)
    rw [hc, hs] at co
    generalize hg : (b/2^(d*k) : ℝ) = g at co
    have g0 : 0 ≤ g := by rw [← hg]; positivity
    refine ⟨(c, v.1)::(-s, v.2)::x, (c, v.2)::(s, v.1)::y, _, _, _, fun f => ?_, .cons hu (.cons hw hx),
      by simpa only [Int.natAbs_neg] using LComb.cons hw (.cons hu hy), ?_, fun i hi => ?_⟩
    · simp only [termsF, forceInt_eq, ef, hc, hs]
    · have t : |(c:ℝ)| + |(s:ℝ)| ≤ 3/2*((g + (2 + 9/4*g)/2^56)*2^56) := by
        have n1 : ‖cx 56 (c, s)‖ ≤ g + (2 + 9/4*g)/2^56 := by
          have : ‖(g:ℂ)*ω‖ = g := by rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_of_nonneg g0]
          have := norm_le_norm_add_norm_sub' (cx 56 (c, s)) (g*ω)
          linarith
        have n2 := parts_le (c:ℝ) (s:ℝ)
        have n3 : ‖((c:ℝ):ℂ) + ((s:ℝ):ℂ)*I‖ = ‖cx 56 (c, s)‖*2^56 := by
          unfold cx; rw [norm_div, norm_pow2]; push_cast; field_simp
        rw [n3] at n2
        have := mul_le_mul_of_nonneg_right n1 (show (0:ℝ) ≤ 2^56 by positivity)
        linarith
      have cc : ((c.natAbs : ℕ) : ℝ) = |(c:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have cs : (((-s).natAbs : ℕ) : ℝ) = |(s:ℝ)| := by rw [Int.natAbs_neg, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast [cc, cs, List.length_cons, sumG]
      rw [hg]
      have : (g + (2 + 9/4*g)/2^56)*2^56 = 2^56*g + (2 + 9/4*g) := by field_simp
      rw [this] at t
      have := sumG_nonneg d bs (k-1)
      have : (0:ℝ) ≤ bs.length := Nat.cast_nonneg _
      linarith
    · have a := near i hi
      have b1 := hv i hi
      simp only [sumF, sumE, hg]
      have split : ((((c*u i + (-s*w i + gx i) : ℤ)) : ℂ) + ((c*w i + (s*u i + gy i) : ℤ) : ℂ)*I)/2^110 -
          ω*((g:ℂ)*F l i + sumF d (F · i) bs (k-1) (l+1)) =
          (cx 56 (c, s) - g*ω)*lane u w i + (g*ω)*(lane u w i - F l i) +
          (((gx i : ℂ) + gy i*I)/2^110 - ω*sumF d (F · i) bs (k-1) (l+1)) := by
        have : (2:ℂ)^110 = 2^56*2^54 := by norm_num
        unfold cx lane; push_cast; rw [this]; field_simp
        linear_combination (-(s:ℂ)*w i)*I_sq
      have lb : ‖lane u w i‖ ≤ 1 + 1/2^30 := by
        have h1 := norm_le_norm_add_norm_sub' (lane u w i) (F l i)
        have := hF l i hi
        have := he l
        linarith
      have p1 : ‖(cx 56 (c, s) - g*ω)*lane u w i‖ ≤ (2 + 9/4*g)/2^56*(1+1/2^30) := by
        rw [norm_mul]; gcongr
      have p2 : ‖((g:ℂ)*ω)*(lane u w i - F l i)‖ ≤ g*e l := by
        rw [norm_mul, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_of_nonneg g0]; gcongr
      show ‖((((c*u i + (-s*w i + gx i) : ℤ)) : ℂ) + ((c*w i + (s*u i + gy i) : ℤ) : ℂ)*I)/2^110 - _‖ ≤ _
      rw [split]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) a)

/-! ### One row of a doubling -/

/-- The new half of a row: the rounded sums. -/
theorem half_near {gx gy : ℤ} {f : ℂ} {e : ℝ} (h : ‖((gx:ℂ) + gy*I)/2^110 - f‖ ≤ e) :
    ‖((near56 gx : ℂ) + near56 gy*I)/2^54 - f‖ ≤ e + 4/2^56 := by
  have h1 := near56_near gx
  have h2 := near56_near gy
  have : ((near56 gx : ℂ) + near56 gy*I)/2^54 - f = ((((near56 gx : ℝ) - gx/2^56 : ℝ) : ℂ) +
      ((near56 gy : ℝ) - gy/2^56 : ℝ)*I)/2^54 + (((gx:ℂ) + gy*I)/2^110 - f) := by
    have : (2:ℂ)^110 = 2^56*2^54 := by norm_num
    push_cast; rw [this]; field_simp; ring
  rw [this, add_comm e]
  refine (norm_add_le _ _).trans (add_le_add ?_ h)
  rw [norm_div, norm_pow2, div_le_div_iff₀ (by positivity) (by positivity)]
  have := (norm_le_parts _ _).trans (add_le_add h1 h2)
  linarith [show (1/2+1/2:ℝ)*2^56 = 4*2^54 by norm_num]

theorem lane_small {a b : ℤ} {f : ℂ} {e : ℝ} (hf : ‖f‖ ≤ 1) (he : e ≤ 1) (h : ‖((a:ℂ) + b*I)/2^54 - f‖ ≤ e) :
    |a| ≤ 2^55 ∧ |b| ≤ 2^55 := by
  have n : ‖((a:ℂ) + b*I)/2^54‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (((a:ℂ) + b*I)/2^54) f
    linarith
  rw [norm_div, norm_pow2, div_le_iff₀ (by positivity)] at n
  have r : |(((a:ℂ) + b*I).re)| = |(a:ℝ)| := by simp
  have i : |(((a:ℂ) + b*I).im)| = |(b:ℝ)| := by simp
  have r1 := (Complex.abs_re_le_norm ((a:ℂ) + b*I)).trans n
  have i1 := (Complex.abs_im_le_norm ((a:ℂ) + b*I)).trans n
  rw [r] at r1
  rw [i] at i1
  rw [show (2:ℝ)*2^54 = 2^55 by norm_num] at r1 i1
  exact ⟨by exact_mod_cast r1, by exact_mod_cast i1⟩

/-- What one doubling needs from the numbers `binom(k,l)*2^(-d*(k-l))`. -/
structure StepOk (d n : ℕ) (ω : ℂ) (F G : ℕ → ℕ → ℂ) (e e' : ℕ → ℝ) (bs : List ℕ) (k : ℕ) : Prop where
  value : ∀ i < n, ω*sumF d (F · i) bs k 0 = G k i
  size : ∀ i < n, ‖G k i‖ ≤ 1
  error : sumE d e bs k 0 + 4/2^56 ≤ e' k
  weight : sumG d bs k ≤ 16
  short : bs.length ≤ 5
  old : e k ≤ e' k
  fine : e' k ≤ 1

theorem doubleF_spec {n d : ℕ} {z : ℤ × ℤ} {ω : ℂ} {F G : ℕ → ℕ → ℂ} {e e' : ℕ → ℝ} (hω : ‖ω‖ = 1)
    (hz : ‖cx 56 z - ω‖ ≤ 9/4/2^56) (hF : ∀ l, ∀ i < n, ‖F l i‖ ≤ 1) (he : ∀ l, e l ≤ 1/2^30)
    {vs : List (Vec × Vec)} (rows : ∀ j (hj : j < vs.length), Row n (F j) (e j) vs[j]) :
    ∀ (bss : List (List ℕ)) (k : ℕ) (rest : List (Vec × Vec)), bss.length = rest.length →
    (∀ j (hj : j < rest.length), Row n (F (k+j)) (e (k+j)) rest[j]) →
    (∀ j (hj : j < bss.length), StepOk d n ω F G e e' bss[j] (k+j) ∧ bss[j].length ≤ vs.length) →
    ∃ out : List (Vec × Vec), out.length = rest.length ∧
      (∀ {α : Type} (f : List (Vec × Vec) → α),
        doubleF (ones n) (ones (n+n)) ((2^57-1)*ones n) (2^(118*n)) d z vs bss k rest f = f out) ∧
      ∀ j (hj : j < out.length), Row (n+n) (fun i => if i < n then F (k+j) i else G (k+j) (i-n)) (e' (k+j)) out[j]
  | [], k, [], _, _, _ => ⟨[], rfl, fun f => rfl, fun j hj => by simp at hj⟩
  | [], k, _::_, h, _, _ => by simp at h
  | _::_, k, [], h, _, _ => by simp at h
  | b::bss, k, v::rest, hl, hr, hs => by
    obtain ⟨out, len, eo, ho⟩ := doubleF_spec hω hz hF he rows bss (k+1) rest (by simpa using hl)
      (fun j hj => by
        have := hr (j+1) (by simpa using hj)
        rwa [show k+(j+1) = k+1+j by omega] at this)
      (fun j hj => by
        have := hs (j+1) (by simpa using hj)
        rwa [show k+(j+1) = k+1+j by omega] at this)
    obtain ⟨st, sl⟩ := hs 0 (by simp)
    change StepOk d n ω F G e e' b k at st
    change b.length ≤ vs.length at sl
    obtain ⟨x, y, gx, gy, B, ef, hx, hy, hB, near⟩ := termsF_spec (d := d) hω hz hF he b k 0 vs sl
      (fun j hj => by rw [Nat.zero_add]; exact rows j hj)
    have B61 : B ≤ 2^61 := by
      have h1 := st.weight
      have h2 : (b.length : ℝ) ≤ 5 := by exact_mod_cast st.short
      have : (B:ℝ) ≤ 2^61 := hB.trans (by linarith [show (3/2*(2^56*16 + 5*(5+16)) : ℝ) ≤ 2^61 by norm_num])
      exact_mod_cast this
    have hn : ∀ i < n, ‖((near56 (gx i) : ℂ) + near56 (gy i)*I)/2^54 - G k i‖ ≤ e' k := fun i hi => by
      have := near i hi
      rw [st.value i hi] at this
      exact (half_near this).trans st.error
    have sm : ∀ i < n, |near56 (gx i)| ≤ 2^55 ∧ |near56 (gy i)| ≤ 2^55 := fun i hi =>
      lane_small (st.size i hi) st.fine (hn i hi)
    obtain ⟨C, hC, ec⟩ := lineF_spec hx B61 fun i hi => (sm i hi).1
    obtain ⟨S, hS, es⟩ := lineF_spec hy B61 fun i hi => (sm i hi).2
    obtain ⟨u, w, hu, hw, hv⟩ := hr 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hu hw hv
    have U := hu.append hC fun i hi => (sm i hi).1
    have W := hw.append hS fun i hi => (sm i hi).2
    refine ⟨((v.1.1 + C*2^(118*n), 2^56*ones (n+n) - (v.1.1 + C*2^(118*n))),
      (v.2.1 + S*2^(118*n), 2^56*ones (n+n) - (v.2.1 + S*2^(118*n)))) :: out, by simp [len], fun f => ?_, fun j hj => ?_⟩
    · simp only [doubleF, ef, ec, es, forceNat_eq, eo]
      rfl
    · rcases j with _ | j
      · refine ⟨_, _, U, W, fun i hi => ?_⟩
        rw [Nat.add_zero]
        unfold lane
        by_cases c : i < n
        · simp only [c, ↓reduceIte]; exact (hv i c).trans st.old
        · simp only [c, ↓reduceIte]; exact hn (i-n) (by omega)
      · have := ho j (by simpa using hj)
        rw [show k+(j+1) = k+1+j by omega]
        exact this

/-! ### All doublings -/

/-- The number in lane `i` of row `k`. -/
noncomputable def point (h : ℝ) (k i : ℕ) : ℂ := ((((i:ℝ)-2^14)/2^14)^k : ℝ)*rotor (((i:ℝ)-2^14)*h)

noncomputable def rowErr (m k : ℕ) : ℝ := (m+1)*(9+2*k)/2^56*(1+2^m/2^14)^k

theorem point_norm {h : ℝ} (k : ℕ) {i : ℕ} (hi : i < 2^15) : ‖point h k i‖ ≤ 1 := by
  unfold point
  rw [norm_mul, rotor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  refine pow_le_one₀ (abs_nonneg _) ?_
  have : (i:ℝ) ≤ 2^15 := by exact_mod_cast hi.le
  have : (0:ℝ) ≤ i := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2^14 by positivity), div_le_one (by positivity), abs_le]
  constructor <;> linarith [show (2:ℝ)^15 = 2^14+2^14 by norm_num]

theorem point_shift (h : ℝ) (k n i : ℕ) :
    point h k (i+n) = rotor (n*h)*((((i:ℝ)-2^14)/2^14 + n/2^14)^k : ℝ)*rotor (((i:ℝ)-2^14)*h) := by
  unfold point
  rw [show (((i+n:ℕ):ℝ)-2^14)*h = n*h + ((i:ℝ)-2^14)*h by push_cast; ring, rotor_add,
    show (((i+n:ℕ):ℝ)-2^14)/2^14 = ((i:ℝ)-2^14)/2^14 + n/2^14 by push_cast; ring]
  ring

theorem rowErr_small {m k : ℕ} (hm : m ≤ 15) (hk : k ≤ 4) : 0 ≤ rowErr m k ∧ rowErr m k ≤ 1/2^30 := by
  unfold rowErr
  refine ⟨by positivity, ?_⟩
  have h1 : (m:ℝ) ≤ 15 := by exact_mod_cast hm
  have h2 : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have h3 : (1+2^m/2^14:ℝ)^k ≤ 3^4 := by
    have a : (1+2^m/2^14:ℝ) ≤ 3 := by
      have : (2:ℝ)^m ≤ 2^15 := pow_le_pow_right₀ (by norm_num) hm
      have : (2:ℝ)^m/2^14 ≤ 2^15/2^14 := by gcongr
      linarith [show (2:ℝ)^15/2^14 = 2 by norm_num]
    calc (1+2^m/2^14:ℝ)^k ≤ 3^k := by gcongr
      _ ≤ 3^4 := pow_le_pow_right₀ (by norm_num) hk
  calc (m+1)*(9+2*k)/2^56*(1+2^m/2^14)^k ≤ (15+1)*(9+2*4)/2^56*(3^4:ℝ) := by gcongr
    _ ≤ _ := by norm_num

theorem rowErr_mono (m k : ℕ) : rowErr m k ≤ rowErr (m+1) k := by
  unfold rowErr
  have : (2:ℝ)^m ≤ 2^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  gcongr; linarith

/-- The binomials do what the doublings need. -/
theorem step_ok {m : ℕ} (hm : m < 15) (h : ℝ) {k : ℕ} (hk : k < 5) :
    StepOk (14-m) (2^m) (rotor (2^m*h)) (point h) (fun k i => point h k (i+2^m)) (fun k => rowErr m (min k 4)) (rowErr (m+1))
      (binoms[k]'(by simpa [binoms] using hk)) k := by
  have p : (1:ℝ)/2^(14-m) = 2^m/2^14 := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
  generalize ht : (2:ℝ)^m/2^14 = t at p
  have t0 : 0 ≤ t := by rw [← ht]; positivity
  have t1 : t ≤ 1 := by
    rw [← ht, div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have pw (j : ℕ) : (1:ℝ)/2^((14-m)*j) = t^j := by rw [pow_mul, ← p, div_pow, one_pow]
  have q (b j : ℕ) : (b:ℝ)/2^((14-m)*j) = b*t^j := by rw [← pw]; ring
  have y1 : (2:ℝ)^(m+1)/2^14 = 2*t := by rw [← ht, pow_succ]; ring
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have ps (i : ℕ) : point h k (i+2^m) = rotor (2^m*h)*(((((i:ℝ)-2^14)/2^14 + t)^k : ℝ)*rotor (((i:ℝ)-2^14)*h)) := by
    have := point_shift h k (2^m) i
    push_cast at this
    rw [this, ← ht]; push_cast; ring
  have err : ∀ (c : ℝ), 0 ≤ c → sumG (14-m) (binoms[k]'(by simpa [binoms] using hk)) k = (1+t)^k →
      sumE (14-m) (fun k => rowErr m (min k 4)) (binoms[k]'(by simpa [binoms] using hk)) k 0 ≤
        ((k+1)*2 + 9/4*(1+t)^k)/2^56*(1+1/2^30) + (m+1)*(9+2*k)/2^56*(1+2*t)^k →
      sumE (14-m) (fun k => rowErr m (min k 4)) (binoms[k]'(by simpa [binoms] using hk)) k 0 + 4/2^56 ≤ rowErr (m+1) k := by
    intro c _ _ h
    refine (add_le_add_left h _).trans ?_
    unfold rowErr
    rw [y1]
    push_cast
    have a1 : (1+t)^k ≤ (1+2*t)^k := by gcongr; linarith
    have a2 : 1 ≤ (1+2*t)^k := one_le_pow₀ (by linarith)
    have k4 : (k:ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    generalize (1+2*t)^k = Y at *
    generalize (1+t)^k = X at *
    rw [show ((m:ℝ)+1+1)*(9+2*k)/2^56*Y = (m+1)*(9+2*k)/2^56*Y + (9+2*k)/2^56*Y by ring]
    have : ((k+1)*2 + 9/4*X)/2^56*(1+1/2^30) + 4/2^56 ≤ (9+2*k)/2^56*Y := by
      rw [show ((k+1)*2 + 9/4*X)/2^56*(1+1/2^30) + 4/2^56 = (((k+1)*2 + 9/4*X)*(1+1/2^30) + 4)/2^56 by ring,
        show (9+2*k)/2^56*Y = (9+2*k)*Y/2^56 by ring]
      gcongr
      nlinarith [mul_nonneg k0 (sub_nonneg.mpr a2)]
    linarith
  have key : ∀ i < 2^m, rotor (2^m*h)*sumF (14-m) (point h · i) (binoms[k]'(by simpa [binoms] using hk)) k 0 = point h k (i+2^m) := by
    intro i _
    rw [ps]
    congr 1
    interval_cases k <;> simp only [binoms, List.getElem_cons_zero, List.getElem_cons_succ, sumF, q, point] <;> push_cast <;> ring
  have wt : sumG (14-m) (binoms[k]'(by simpa [binoms] using hk)) k = (1+t)^k := by
    interval_cases k <;> simp only [binoms, List.getElem_cons_zero, List.getElem_cons_succ, sumG, q] <;> push_cast <;> ring
  refine ⟨key, fun i hi => point_norm k (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m+1 ≤ 15 by omega)
      rw [pow_succ] at this; omega), err 1 (by norm_num) wt ?_, ?_, ?_, ?_, ?_⟩
  · have mono : ∀ l ≤ k, rowErr m (min l 4) ≤ (m+1)*(9+2*k)/2^56*(1+t)^l := by
      intro l hl
      rw [min_eq_left (by omega)]
      unfold rowErr
      rw [ht]
      have : (l:ℝ) ≤ k := by exact_mod_cast hl
      gcongr
    generalize hE : (fun k => rowErr m (min k 4)) = E
    have mono : ∀ l ≤ k, E l ≤ (m+1)*(9+2*k)/2^56*(1+t)^l := by rw [← hE]; exact mono
    generalize hA : ((m:ℝ)+1)*(9+2*k)/2^56 = A at *
    clear key wt err ps hE
    have e0 := mono 0 (by omega)
    interval_cases k <;> simp only [binoms, List.getElem_cons_zero, List.getElem_cons_succ, sumE, q] <;> push_cast
    · linarith
    · have e1 := mono 1 (by omega)
      have := mul_le_mul_of_nonneg_left e0 t0
      nlinarith
    · have e1 := mul_le_mul_of_nonneg_left (mono 1 (by omega)) t0
      have e2 := mono 2 (by omega)
      have := mul_le_mul_of_nonneg_left e0 (pow_nonneg t0 2)
      nlinarith
    · have e1 := mul_le_mul_of_nonneg_left (mono 1 (by omega)) (pow_nonneg t0 2)
      have e2 := mul_le_mul_of_nonneg_left (mono 2 (by omega)) t0
      have e3 := mono 3 (by omega)
      have := mul_le_mul_of_nonneg_left e0 (pow_nonneg t0 3)
      nlinarith
    · have e1 := mul_le_mul_of_nonneg_left (mono 1 (by omega)) (pow_nonneg t0 3)
      have e2 := mul_le_mul_of_nonneg_left (mono 2 (by omega)) (pow_nonneg t0 2)
      have e3 := mul_le_mul_of_nonneg_left (mono 3 (by omega)) t0
      have e4 := mono 4 (by omega)
      have := mul_le_mul_of_nonneg_left e0 (pow_nonneg t0 4)
      nlinarith
  · rw [wt]
    calc (1+t)^k ≤ (1+1)^k := by gcongr
      _ ≤ (1+1)^4 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 := by norm_num
  · interval_cases k <;> simp [binoms]
  · simp only [show min k 4 = k by omega]; exact rowErr_mono m k
  · exact (rowErr_small (by omega) (by omega)).2.trans (by norm_num)

/-- The five rows after `m` doublings. -/
def Rows (m : ℕ) (h : ℝ) (vs : List (Vec × Vec)) : Prop :=
  vs.length = 5 ∧ ∀ j (hj : j < vs.length), Row (2^m) (point h j) (rowErr m j) vs[j]

theorem buildF_spec {h : ℝ} : ∀ (zs : List (ℤ × ℤ)) (m : ℕ) (vs : List (Vec × Vec)), m + zs.length = 15 →
    (∀ j (hj : j < zs.length), ‖cx 56 zs[j] - rotor (2^(m+j)*h)‖ ≤ 9/4/2^56) → Rows m h vs →
    ∃ vs', Rows 15 h vs' ∧ ∀ {α : Type} (f : ℕ → List (Vec × Vec) → α), buildF zs (2^m) (ones (2^m)) vs f = f (ones (2^15)) vs'
  | [], m, vs, hl, _, hr => by
    have : m = 15 := by simpa using hl
    subst this
    exact ⟨vs, hr, fun f => rfl⟩
  | z::zs, m, vs, hl, hz, hr => by
    have hm : m < 15 := by simp at hl; omega
    have d : zs.length = 14-m := by simp at hl; omega
    have h0 := hz 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    have n2 : 2^m+2^m = 2^(m+1) := by rw [pow_succ]; omega
    have row' : ∀ j (hj : j < vs.length), Row (2^m) (point h j) (rowErr m (min j 4)) vs[j] := fun j hj => by
      rw [min_eq_left (by have := hr.1; omega)]; exact hr.2 j hj
    obtain ⟨out, len, eo, ho⟩ := doubleF_spec (n := 2^m) (d := 14-m) (z := z) (ω := rotor (2^m*h)) (F := point h)
      (G := fun k i => point h k (i+2^m)) (e := fun k => rowErr m (min k 4)) (e' := rowErr (m+1)) (rotor_norm _) h0
      (fun l i hi => point_norm l (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun l => (rowErr_small (by omega) (by omega)).2) (vs := vs) row' binoms 0 vs (by rw [hr.1]; rfl)
      (fun j hj => by rw [Nat.zero_add]; exact row' j hj)
      (fun j hj => ⟨by rw [Nat.zero_add]; exact step_ok hm h (by simpa [binoms] using hj), by
        have : j < 5 := by simpa [binoms] using hj
        rw [hr.1]; interval_cases j <;> simp [binoms]⟩)
    have next : Rows (m+1) h out := by
      refine ⟨len.trans hr.1, fun j hj => ?_⟩
      obtain ⟨u, w, hu, hw, hv⟩ := ho j hj
      rw [n2] at hu hw hv
      refine ⟨u, w, hu, hw, fun i hi => ?_⟩
      have := hv i hi
      rw [Nat.zero_add] at this
      by_cases c : i < 2^m
      · simpa only [c, ↓reduceIte] using this
      · simp only [c, ↓reduceIte] at this
        rwa [show i - 2^m + 2^m = i by omega] at this
    obtain ⟨vs', hv', ev⟩ := buildF_spec zs (m+1) out (by simp at hl; omega)
      (fun j hj => by
        have := hz (j+1) (by simpa using hj)
        rwa [show m+(j+1) = m+1+j by omega] at this) next
    refine ⟨vs', hv', fun f => ?_⟩
    simp only [buildF, forceNat_eq]
    have e1 : Nat.add (ones (2^m)) (Nat.mul (ones (2^m)) (Nat.pow 2 (Nat.mul 118 (2^m)))) = ones (2^(m+1)) := by
      rw [← n2, ones_double]; rfl
    rw [e1, d, ← n2]
    have := eo (fun vs => buildF zs (2^m+2^m) (ones (2^m+2^m)) vs f)
    rw [n2] at this ⊢
    rw [← ev f]
    exact this

end AsIfReal.BesselJ
