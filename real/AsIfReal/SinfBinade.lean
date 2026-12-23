import AsIf.MathCore.SinfPoint
import AsIfReal.SinfArc
import AsIfReal.SinfSmall
import AsIfReal.TanfExact
import AsIfReal.TrigReduce

/-!
A swept binade gives the correctly rounded sines and cosines of all its inputs.
-/

namespace AsIfReal.Sinf
open AsIf AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Sinf AsIf.Trig AsIfReal Real Softsign
open AsIf.Tanf (P codeOf cellR)
open AsIf.Trig.Reduce (sinPair cosPair sinBody cosBody)
open AsIfReal.Trig.Reduce

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The angle -/

theorem angle_near {z K : ℤ} {t : ℕ} (hK : |(K:ℝ)| ≤ 2^129) : |angle (z*2^(296+t) - K*(2*P)) - (z*(2^t/2^35) - K*π)| ≤
    1/2^190 := by
  have h := half_near
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ((P:ℕ):ℝ)/2^331 - π/2 := ⟨_, rfl⟩
  rw [← hδ] at h
  have e : angle (z*2^(296+t) - K*(2*P)) - (z*(2^t/2^35) - K*π) = 2*K*(-δ) := by
    unfold angle; rw [hδ, pow_add]; push_cast; ring
  rw [e, abs_mul, abs_mul, abs_two, abs_neg]
  calc 2*|(K:ℝ)| * |δ| ≤ 2*2^129*(1/2^321) := by gcongr
    _ ≤ _ := by norm_num

/-- The sine and the cosine of `x - Kπ`, with the signs of `K`. -/
theorem shift_pi (x : ℝ) (K : ℤ) : (sin (x - K*π) = cond (decide (K%2 = 1)) (-sin x) (sin x)) ∧ (cos (x - K*π)
    = cond (decide (K%2 = 1)) (-cos x) (cos x)) := by
  rw [sin_sub_int_mul_pi, cos_sub_int_mul_pi]
  by_cases o : K%2 = 1
  · rw [decide_eq_true o, Bool.cond_true, Bool.cond_true, Odd.neg_one_zpow (Int.odd_iff.mpr o)]; simp
  · rw [decide_eq_false o, Bool.cond_false, Bool.cond_false, Even.neg_one_zpow (Int.even_iff.mpr (by omega))]; simp

/-- Every input is one of the points of the sweep. -/
theorem find {x : W} {t : ℕ} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t) :
    ∃ z K : ℤ, z.natAbs = 2^23 + x.toNat%2^23 ∧ ((2^300 : ℕ):ℤ) ≤ z*2^(296+t) - K*(2*P) ∧ z*2^(296+t) - K*(2*P) ≤
        (P - 2^300 : ℕ) ∧
      abs (sin (angle (z*2^(296+t) - K*(2*P))) - abs (sin (real x))) ≤ 1/2^190 ∧ abs (cos (angle (z*2^(296+t) - K*(2*P)))
          - abs (cos (real x))) ≤ 1/2^190 ∧
      1/2^32 ≤ sin (angle (z*2^(296+t) - K*(2*P))) ∧ 1/2^32 ≤ cos (angle (z*2^(296+t) - K*(2*P))) := by
  have rx := Tanf.input_real ht hi
  obtain ⟨X, hX⟩ : ∃ X, X = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have X1 : X < 2^24 := by omega
  rw [← hX] at rx ⊢
  have p0 := pi_pos
  have p3 := pi_gt_three
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (real x/π) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = real x - n*π := ⟨_, rfl⟩
  have τ1 : |τ| ≤ π/2 := by
    have := abs_sub_round (real x/π)
    rw [← hn] at this
    have e : τ = (real x/π - n)*π := by rw [hτ]; field_simp
    rw [e, abs_mul, abs_of_pos p0]
    calc _ ≤ 1/2*π := by gcongr
      _ = _ := by ring
  have τ0 : 1/2^30 ≤ |τ| := by
    have := far_from_multiples lo hi (2*n)
    rw [hτ]; push_cast at this
    rwa [show (2*(n:ℝ))*(π/2) = n*π by ring] at this
  have τ2 : |τ| ≤ π/2 - 1/2^30 := by
    rcases le_total 0 τ with s | s
    · have := far_from_multiples lo hi (2*n+1)
      push_cast at this
      rw [show real x - (2*(n:ℝ)+1)*(π/2) = -(π/2 - τ) by rw [hτ]; ring, abs_neg,
          abs_of_nonneg (by linarith [abs_of_nonneg s])] at this
      rw [abs_of_nonneg s]; linarith
    · have := far_from_multiples lo hi (2*n-1)
      push_cast at this
      rw [show real x - (2*(n:ℝ)-1)*(π/2) = π/2 + τ by rw [hτ]; ring, abs_of_nonneg (by linarith [abs_of_nonpos s])] at this
      rw [abs_of_nonpos s]; linarith
  have two : (1:ℝ) ≤ 2 := by norm_num
  have x0 : 0 ≤ real x := by rw [rx]; positivity
  have x1 : real x ≤ 2^128 := by
    have : (X:ℝ) ≤ 2^24 := by exact_mod_cast X1.le
    have : (2:ℝ)^t ≤ 2^139 := pow_le_pow_right₀ two (by omega)
    rw [rx]
    calc (X:ℝ)*(2^t/2^35) ≤ 2^24*(2^139/2^35) := by gcongr
      _ = _ := by norm_num
  have n1 : |(n:ℝ)| ≤ 2^129 := by
    have : |(n:ℝ)*π| ≤ 2^128 + 2 := by
      rw [show (n:ℝ)*π = real x - τ by rw [hτ]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg x0]; linarith [pi_lt_four]
    rw [abs_mul, abs_of_pos p0] at this
    have : |(n:ℝ)| * 3 ≤ |(n:ℝ)| * π := mul_le_mul_of_nonneg_left p3.le (abs_nonneg _)
    linarith [show (2:ℝ)^129 = 2*2^128 by norm_num, show (2:ℝ) ≤ 2^128 by norm_num]
  -- the sign of the input
  obtain ⟨z, K, hz, hK, e⟩ : ∃ z K : ℤ, z.natAbs = X ∧ |(K:ℝ)| ≤ 2^129 ∧ z*(2^t/2^35) - K*π = |τ| := by
    rcases le_total 0 τ with s | s
    · refine ⟨X, n, Int.natAbs_natCast _, n1, ?_⟩
      rw [abs_of_nonneg s, hτ, rx]; push_cast; ring
    · refine ⟨-X, -n, by rw [Int.natAbs_neg]; exact Int.natAbs_natCast _, by push_cast; rwa [abs_neg], ?_⟩
      rw [abs_of_nonpos s, hτ, rx]; push_cast; ring
  have near := angle_near (z := z) (K := K) (t := t) hK
  rw [e] at near
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ, φ = z*2^(296+t) - K*(2*P) := ⟨_, rfl⟩
  rw [← hφ] at near
  have sx : |sin (real x)| = sin |τ| := by
    have h := (shift_pi (real x) n).1
    rw [← hτ] at h
    have a : |sin τ| = |sin (real x)| := by rw [h]; cases decide (n%2 = 1) <;> simp
    rw [← a, abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  have cx : |cos (real x)| = cos |τ| := by
    have h := (shift_pi (real x) n).2
    rw [← hτ] at h
    have a : |cos τ| = |cos (real x)| := by rw [h]; cases decide (n%2 = 1) <;> simp
    rw [← a, cos_abs, abs_of_nonneg (cos_nonneg_of_mem_Icc (abs_le.mp τ1))]
  obtain ⟨ds, dc⟩ := trig_move (angle φ) |τ|
  have ds := ds.trans near
  have dc := dc.trans near
  have h2 : 1/2 ≤ 2/π := by rw [div_le_div_iff₀ (by norm_num) p0]; linarith [pi_lt_four]
  have s1 : 1/2^31 ≤ sin |τ| := by
    have := mul_le_sin (abs_nonneg τ) τ1
    have : 1/2*(1/2^30) ≤ 2/π*|τ| := mul_le_mul h2 τ0 (by positivity) (by positivity)
    linarith
  have c1 : 1/2^31 ≤ cos |τ| := by
    have := mul_le_sin (x := π/2 - |τ|) (by linarith) (by linarith [abs_nonneg τ])
    rw [sin_pi_div_two_sub] at this
    have : 1/2*(1/2^30) ≤ 2/π*(π/2 - |τ|) := mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    linarith
  have hp := abs_le.mp half_near
  have a := abs_le.mp near
  have ang : angle φ = (φ:ℝ)/2^331 := rfl
  refine ⟨z, K, hz, ?_⟩
  rw [← hφ, sx, cx]
  refine ⟨?_, ?_, ds, dc, by linarith [(abs_le.mp ds).1], by linarith [(abs_le.mp dc).1]⟩
  · have : (((2^300 : ℕ):ℤ):ℝ) ≤ φ := by
      have : (1:ℝ)/2^31 ≤ φ/2^331 := by rw [← ang]; linarith
      rw [le_div_iff₀ (by positivity)] at this
      push_cast; linarith
    exact_mod_cast this
  · have P1 : 2^300 ≤ P := by decide +kernel
    have : (φ:ℝ) ≤ (((P - 2^300 : ℕ):ℤ):ℝ) := by
      have : (φ:ℝ)/2^331 ≤ ((P:ℕ):ℝ)/2^331 - 1/2^31 := by rw [← ang]; linarith
      have : (φ:ℝ)/2^331 ≤ (((P:ℕ):ℝ) - 2^300)/2^331 := by rw [sub_div]; refine this.trans (le_of_eq ?_); norm_num
      rw [div_le_div_iff_of_pos_right (by positivity)] at this
      rw [Int.cast_natCast, Nat.cast_sub P1, Nat.cast_pow, Nat.cast_ofNat]; exact this
    exact_mod_cast this

/-! ### Rounding -/

/-- The bound of the analysis is below the bound of the sweep. -/
theorem err_move {x : W} {t : ℕ} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t)
    {y s : ℝ} (d : |y - s| ≤ 1/2^190)
    (s0 : 0 ≤ s) : waveErr x s ≤ errW (boundOf t) y + 1/2^150 := by
  have hr := usual t
  -- the constants
  obtain ⟨g, hg⟩ : ∃ g, g = argRel x := ⟨_, rfl⟩
  have K : (80+g)*1.001 ≤ ((boundOf t).c0:ℝ)/10000 ∧ 30.1+g ≤ ((boundOf t).c1:ℝ)/10000 ∧ 3.4 ≤ ((boundOf t).d:ℝ)/10000 ∧
      29.02+0.5625*g ≤ ((boundOf t).e:ℝ)/10000 ∧ argAbs x ≤ ((boundOf t).ext:ℝ)/2^120 := by
    rw [hg]
    unfold argRel argAbs boundOf
    have n1 : ¬ x.toNat < 0x3f490fdb := by omega
    rw [ite_eq_right n1, ite_eq_right n1]
    by_cases c : t < 27
    · have n2 : x.toNat < 0x47000000 := by omega
      rw [ite_eq_left n2, ite_eq_left n2, Nat.blt_eq.mpr c, Bool.cond_true]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      have X1 : ((2^23 + x.toNat%2^23 : ℕ):ℝ) ≤ 2^24 := by exact_mod_cast (by omega : 2^23 + x.toNat%2^23 ≤ 2^24)
      rw [Tanf.input_real ht hi]
      push_cast at X1 ⊢
      calc _ ≤ 2^24*((2:ℝ)^t/2^35)/2^72 := by gcongr
        _ = _ := by rw [pow_add]; ring
    · have n2 : ¬ x.toNat < 0x47000000 := by omega
      rw [ite_eq_right n2, ite_eq_right n2, show Nat.blt t 27 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c,
          Bool.cond_false]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      push_cast; norm_num
  obtain ⟨k0, k1, k2, k3, k4⟩ := K
  have c0 : ((boundOf t).c0:ℝ) ≤ 910000 := by exact_mod_cast hr.c0
  have c1 : ((boundOf t).c1:ℝ) ≤ 405000 := by exact_mod_cast hr.c1
  have low : ((boundOf t).c0:ℝ) ≤ (boundOf t).c1 + 42*(boundOf t).d := by exact_mod_cast hr.low
  have high : 7*((boundOf t).c1:ℝ) + 10*(boundOf t).d ≤ 10*(boundOf t).e := by exact_mod_cast hr.high
  have c00 : (0:ℝ) ≤ (boundOf t).c0 := Nat.cast_nonneg _
  have c10 : (0:ℝ) ≤ (boundOf t).c1 := Nat.cast_nonneg _
  have d0 : (0:ℝ) ≤ (boundOf t).d := Nat.cast_nonneg _
  unfold waveErr errW
  rw [← hg]
  generalize ((boundOf t).c0:ℝ) = C0 at *
  generalize ((boundOf t).c1:ℝ) = C1 at *
  generalize ((boundOf t).d:ℝ) = D at *
  generalize ((boundOf t).e:ℝ) = E at *
  generalize ((boundOf t).ext:ℝ) = X at *
  generalize argAbs x = A at *
  have d := abs_le.mp d
  have t1 : s ≤ 1/42 → C0*s ≤ C1*s + D := fun h => by
    have h2 := mul_le_mul_of_nonneg_right low s0
    have h3 := mul_le_mul_of_nonneg_left h d0
    linarith
  have t2 : s ≤ 0.7 → C1*s + D ≤ E := fun h => by
    have h2 := mul_le_mul_of_nonneg_left h c10
    linarith
  have m0 : C0*s ≤ C0*y + 910000/2^190 := by
    have a := mul_le_mul_of_nonneg_left (show s ≤ y + 1/2^190 by linarith) c00
    have b := mul_le_mul_of_nonneg_right c0 (show (0:ℝ) ≤ 1/2^190 by positivity)
    linarith
  have m1 : C1*s ≤ C1*y + 910000/2^190 := by
    have a := mul_le_mul_of_nonneg_left (show s ≤ y + 1/2^190 by linarith) c10
    have b := mul_le_mul_of_nonneg_right c1 (show (0:ℝ) ≤ 1/2^190 by positivity)
    linarith
  have left : (if s ≤ 1/42 then (80+g)*1.001*s else if s ≤ 0.7 then (30.1+g)*s + 3.4 else 29.02 + 0.5625*g) ≤
      (if s ≤ 1/42 then C0*s else if s ≤ 0.7 then C1*s + D else E)/10000 := by
    split_ifs
    · have := mul_le_mul_of_nonneg_right k0 s0; linarith
    · have := mul_le_mul_of_nonneg_right k1 s0; linarith
    · exact k3
  have mid : (if s ≤ 1/42 then C0*s else if s ≤ 0.7 then C1*s + D else E) ≤
      (if y + 1/2^100 ≤ 1/42 then C0*y else if y + 1/2^100 ≤ 7/10 then C1*y + D else E) + 910000/2^190 := by
    have q : (0:ℝ) < 910000/2^190 := by positivity
    by_cases a : y + 1/2^100 ≤ 1/42
    · rw [ite_eq_left a, ite_eq_left (by linarith)]; exact m0
    rw [ite_eq_right a]
    by_cases b : y + 1/2^100 ≤ 7/10
    · rw [ite_eq_left b]
      split_ifs with p r
      · linarith [t1 p]
      · linarith
      · exact absurd (by linarith) r
    · rw [ite_eq_right b]
      split_ifs with p r
      · linarith [t1 p, t2 (by linarith)]
      · linarith [t2 r]
      · linarith
  generalize (if s ≤ 1/42 then (80+g)*1.001*s else if s ≤ 0.7 then (30.1+g)*s + 3.4 else 29.02 + 0.5625*g) = W1 at *
  generalize (if s ≤ 1/42 then C0*s else if s ≤ 0.7 then C1*s + D else E) = W2 at *
  generalize (if y + 1/2^100 ≤ 1/42 then C0*y else if y + 1/2^100 ≤ 7/10 then C1*y + D else E) = W3 at *
  linarith

/-- The word that the C code rounds last is the nearest one. -/
theorem far_rounds {x : W} {t : ℕ} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t)
    {y S : ℝ} (d : abs (y - abs S) ≤ 1/2^190)
    (y0 : 1/2^32 ≤ y) (far : FarW (boundOf t) y) {r : DF} (g : Good r S (waveErr x |S|)) : Rounds S r.hi := by
  have e := err_move lo hi ht d (abs_nonneg _)
  obtain ⟨v, hv⟩ : ∃ v, v = 2^110*y := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2^110*errW (boundOf t) y + 1/2^10 := ⟨_, rfl⟩
  have F : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → A ≤ |v - (2*q+1)*2^h| ∧ 2*A ≤ 2^h := fun h q l u => by
    have p1 : (2:ℝ)^(h+10+24) = 2^10*2^(h+24) := by rw [← pow_add]; congr 1; omega
    have p2 : (2:ℝ)^(h+10+25) = 2^10*2^(h+25) := by rw [← pow_add]; congr 1; omega
    have p3 : (2:ℝ)^(h+10) = 2^10*2^h := by rw [← pow_add]; congr 1; omega
    obtain ⟨f1, f2⟩ := far (h+10) q (by rw [p1]; linarith) (by rw [p2]; linarith)
    rw [p3] at f1 f2
    have e : 2^120*y - (2*q+1)*(2^10*2^h) = 2^10*(v - (2*q+1)*2^h) := by rw [hv]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^10)] at f1
    constructor <;> linarith
  have v0 : 2^78 ≤ v := by linarith
  obtain ⟨neg, hn⟩ : ∃ neg : Bool, cond neg (-S) S = |S| := by
    rcases le_total 0 S with s | s
    · exact ⟨false, (abs_of_nonneg s).symm⟩
    · exact ⟨true, (abs_of_nonpos s).symm⟩
  have d := abs_le.mp d
  have near := abs_le.mp g.near
  have w0 : 0 ≤ waveErr x |S| := (abs_nonneg _).trans g.near
  have a1 : |cond neg (-dv r) (dv r)*2^110 - v| < A := by
    have : abs (cond neg (-dv r) (dv r) - abs S) ≤ waveErr x |S| := by
      have e : cond neg (-dv r) (dv r) - cond neg (-S) S = cond neg (-(dv r - S)) (dv r - S) := by
        cases neg
        · rfl
        · rw [Bool.cond_true, Bool.cond_true, Bool.cond_true]; ring
      rw [hn] at e
      rw [e]
      refine le_trans (le_of_eq ?_) g.near
      cases neg <;> simp only [Bool.cond_true, Bool.cond_false, abs_neg]
    have := abs_le.mp this
    rw [abs_lt]; constructor <;> linarith
  have a2 : |cond neg (-S) S*2^110 - v| < A := by
    rw [hn, abs_lt]; constructor <;> linarith
  have ne : real r.hi + real r.lo ≠ 0 := by
    change dv r ≠ 0
    intro h
    rw [h] at a1
    have sm := (Tanf.far_clear F v0).1
    have : |cond neg (-(0:ℝ)) 0*2^110 - v| = v := by
      cases neg <;> simp only [Bool.cond_true, Bool.cond_false, neg_zero, zero_mul, zero_sub,
          abs_neg] <;> exact abs_of_nonneg (by linarith)
    rw [this] at a1
    linarith
  have sum := nearest_sum g.ok.hi g.ok.lo ne
  rw [g.normal] at sum
  exact Tanf.same_rounds F v0 neg a1 a2 sum

/-- A swept binade. -/
def Swept (t : ℕ) (sS sC : List ℕ) : Prop := Clear t (2^300) (P - 2^300) sS sC

theorem swept_rounds {t : ℕ} {sS sC : List ℕ} (h : Swept t sS sC) {x : W} (lo : 0x3f490fdb ≤ x.toNat)
    (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t) :
    (2^23 + x.toNat%2^23 ∈ sS ∨ Rounds (sin (real x)) (sinBody x)) ∧ (2^23 + x.toNat%2^23 ∈ sC ∨ Rounds (cos (real x))
        (cosBody x)) := by
  obtain ⟨z, K, hz, φ0, φ1, ds, dc, s0, c0⟩ := find (by omega) hi ht
  obtain ⟨a, b⟩ := h z K (by omega) (by omega) φ0 φ1
  rw [hz] at a b
  obtain ⟨gs, es⟩ := sin_near (x := x) (by omega) hi
  obtain ⟨gc, ec⟩ := cos_near (x := x) (by omega) hi
  rw [es, ec]
  exact ⟨a.imp_right fun f => far_rounds lo hi ht ds s0 f gs, b.imp_right fun f => far_rounds lo hi ht dc c0 f gc⟩

/-! ### Single inputs -/

/-- The cut value of a wave near `V`. -/
theorem cut_near {Y : ℕ} {W V : ℝ} (h : |(Y:ℝ)/2^120 - W| ≤ W/2^60) (W0 : 1/2^33 ≤ W) (d : |W - V| ≤ 1/2^189) :
    0 < V ∧ |((Y/2^10 : ℕ):ℝ)/2^110 - V| ≤ V/2^59 := by
  have f := Tanf.floor_two Y 10
  have h := abs_le.mp h
  have d := abs_le.mp d
  have e : (Y:ℝ)/2^10/2^110 = Y/2^120 := by rw [div_div, ← pow_add]
  have f1 : ((Y/2^10 : ℕ):ℝ)/2^110 ≤ (Y:ℝ)/2^10/2^110 := by gcongr; exact f.1
  have f2 : (Y:ℝ)/2^10/2^110 ≤ ((Y/2^10 : ℕ):ℝ)/2^110 + 1/2^110 := by rw [← add_div]; gcongr; exact f.2
  rw [e] at f1 f2
  constructor
  · linarith
  · rw [abs_le]; constructor <;> linarith

theorem exact_spec {cos : Bool} {t X : ℕ} {x : ℝ} (hx : x = (X:ℝ)*(2^t/2^35)) (ht : t < 140) (hX : X < 2^24) {k : Bool →
    ℕ → Bool} (ok : exactR cos t X k = true) :
    ∃ (neg : Bool) (Y : ℕ), k neg Y = true ∧ 0 < cond neg (-fn cos x) (fn cos x) ∧
      |((Y/2^10 : ℕ):ℝ)/2^110 - cond neg (-fn cos x) (fn cos x)| ≤ cond neg (-fn cos x) (fn cos x)/2^59 := by
  unfold exactR at ok
  simp only [forceNat_eq] at ok
  change cond (Nat.blt P (X*2^(296+t) % (2*P))) (both (2*P - X*2^(296+t) % (2*P))
      fun s c => cond cos (k (not (Nat.beq (X*2^(296+t)/(2*P) % 2) 1)) c)
    (k (Nat.beq (X*2^(296+t)/(2*P) % 2) 1) s)) (both (X*2^(296+t) % (2*P)) fun s c => k (Nat.beq (X*2^(296+t)/(2*P) % 2) 1)
        (cond cos c s)) = true at ok
  have P0 : 0 < 2*P := by decide +kernel
  obtain ⟨A, hA⟩ : ∃ A, A = X*2^(296+t) := ⟨_, rfl⟩
  rw [← hA] at ok
  have dm := Nat.div_add_mod A (2*P)
  have lt := Nat.mod_lt A P0
  have Kb : A/(2*P) + 1 ≤ 2^129 := by
    have a1 : A ≤ 2^24*2^435 := by
      rw [hA]; exact Nat.mul_le_mul hX.le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.succ_le_succ (Nat.div_le_div_right a1)).trans (by decide +kernel)
  generalize A/(2*P) = K at *
  generalize A%(2*P) = F at *
  have Kr : (K:ℝ) + 1 ≤ 2^129 := by exact_mod_cast Kb
  have dmZ : (2*(P:ℤ))*K + F = X*2^(296+t) := by rw [hA] at dm; exact_mod_cast dm
  obtain ⟨S, C⟩ := shift_pi x K
  have odd : decide ((K:ℤ)%2 = 1) = Nat.beq (K%2) 1 := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]; omega
  rw [odd] at S C
  generalize Nat.beq (K%2) 1 = o at *
  have near := angle_near (z := (X:ℤ)) (K := (K:ℤ)) (t := t) (by push_cast; rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  rw [← dmZ, show 2*(P:ℤ)*K + F - K*(2*P) = F by ring] at near
  have ex : ((X:ℤ):ℝ)*(2^t/2^35) - ((K:ℤ):ℝ)*π = x - ((K:ℤ):ℝ)*π := by rw [hx]; push_cast; ring
  rw [ex] at near
  by_cases c : P < F
  · rw [Nat.blt_eq.mpr c, Bool.cond_true] at ok
    have ok' : both ((2*P - F : ℕ):ℤ).toNat _ = true := ok
    obtain ⟨s, c', ok, n⟩ := both_spec ok'
    have near : |angle ((2*P - F : ℕ):ℤ) - (π - (x - ((K:ℤ):ℝ)*π))| ≤ 1/2^189 := by
      have h := abs_le.mp half_near
      have near := abs_le.mp near
      have e : angle ((2*P - F : ℕ):ℤ) = 2*(((P:ℕ):ℝ)/2^331) - angle F := by
        unfold angle; rw [Nat.cast_sub lt.le]; push_cast; ring
      rw [e, abs_le]; constructor <;> linarith
    obtain ⟨ds, dc⟩ := trig_move (angle ((2*P - F : ℕ):ℤ)) (π - (x - ((K:ℤ):ℝ)*π))
    rw [sin_pi_sub, S] at ds
    rw [cos_pi_sub, C] at dc
    cases cos with
    | false =>
      exact ⟨o, s, ok, cut_near n.sin n.sin0 (ds.trans near)⟩
    | true =>
      refine ⟨!o, c', ok, cut_near n.cos n.cos0 (le_trans (le_of_eq ?_) (dc.trans near))⟩
      congr 2
      cases o
      · rfl
      · exact (neg_neg _).symm
  · rw [show Nat.blt P F = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c, Bool.cond_false] at ok
    have ok' : both ((F : ℕ):ℤ).toNat _ = true := ok
    obtain ⟨s, c', ok, n⟩ := both_spec ok'
    have near := near.trans (show (1:ℝ)/2^190 ≤ 1/2^189 by norm_num)
    obtain ⟨ds, dc⟩ := trig_move (angle (F:ℤ)) (x - ((K:ℤ):ℝ)*π)
    rw [S] at ds
    rw [C] at dc
    cases cos with
    | false => exact ⟨o, s, ok, cut_near n.sin n.sin0 (ds.trans near)⟩
    | true => exact ⟨o, c', ok, cut_near n.cos n.cos0 (dc.trans near)⟩

theorem code_word {x : W} {t : ℕ} (ht : x.toNat/2^23 = 115+t) : codeOf t (2^23 + x.toNat%2^23) = x.toNat := by
  unfold codeOf
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  omega

/-- An input on which the code runs. -/
theorem run_rounds {cos : Bool} {x : W} {t : ℕ} (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t)
    (ok : runOk cos t (2^23 + x.toNat%2^23) = true) :
    Rounds (fn cos (real x)) (body cos x) := by
  unfold runOk at ok
  have e : BitVec.ofNat 32 (codeOf t (2^23 + x.toNat%2^23)) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rw [code_word ht]; omega
  rw [e] at ok
  obtain ⟨neg, Y, h, v0, near⟩ := exact_spec (Tanf.input_real ht hi) (by omega) (by omega) ok
  obtain ⟨p, hp, c⟩ := runR_sound h
  rw [show Nat.shiftRight Y 10 = Y/2^10 from Nat.shiftRight_eq_div_pow _ _] at c
  exact Tanf.cell_rounds c hp.eq v0 near

/-- What the checks of one binade give. -/
def Done (t : ℕ) : Prop := ∀ {x : W}, 0x3f490fdb ≤ x.toNat → x.toNat < 0x7f800000 → x.toNat/2^23 = 115+t →
  (x ∈ sinHard ∨ Rounds (sin (real x)) (sinBody x)) ∧ (x ∈ cosHard ∨ Rounds (cos (real x)) (cosBody x))

theorem skip_spec {cos : Bool} {t : ℕ} {l : List ℕ} (ok : skipOk cos t l = true) {x : W} (lo : 0x3f490fdb ≤ x.toNat)
    (hi : x.toNat < 0x7f800000)
    (ht : x.toNat/2^23 = 115+t) (m : 2^23 + x.toNat%2^23 ∈ l) : x ∈ cond cos cosHard sinHard ∨ Rounds (fn cos (real x))
        (body cos x) := by
  have code := code_word ht
  have r := List.all_eq_true.mp ok _ m
  rw [Bool.or_eq_true, Bool.or_eq_true, code, Nat.blt_eq] at r
  rcases r with r | r | r
  · omega
  · left
    obtain ⟨n, hn, e⟩ := List.any_eq_true.mp r
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    rw [Nat.beq_eq] at e
    rwa [← BitVec.eq_of_toNat_eq e]
  · exact .inr (run_rounds hi ht r)

theorem binade {t : ℕ} {sS sC : List ℕ} (h : Swept t sS sC) (hs : skipOk false t sS = true)
    (hc : skipOk true t sC = true) : Done t := by
  intro x lo hi ht
  obtain ⟨a, b⟩ := swept_rounds h lo hi ht
  exact ⟨a.elim (skip_spec hs lo hi ht) .inr, b.elim (skip_spec hc lo hi ht) .inr⟩

end AsIfReal.Sinf
