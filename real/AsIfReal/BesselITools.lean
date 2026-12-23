import AsIfReal.BesselI
import AsIfReal.ErfTools
import AsIf.MathCore.BesselITools
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The real numbers behind the integer polynomials of `AsIf/MathCore/BesselITools.lean`: the power
series of `I_0` and `I_1`, their Taylor polynomials on `[n, n+1]`, and polynomials in `1/x` for
`√(2πx)*e^(-x)*I_n x`.
-/

namespace AsIfReal.BesselI
open Real Set
open AsIf AsIf.Erf AsIf.BesselI AsIf.Poly AsIfReal.Erf
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Lists -/

theorem ev_add (l r : List ℤ) (x : ℝ) : ev (add l r) x = ev l x + ev r x := by
  induction l generalizing r with
  | nil => simp [add, ev]
  | cons a l ih =>
    cases r with
    | nil => simp [add, ev]
    | cons b r => simp only [add, ev, ih]; push_cast; ring

theorem ev_scale (a : ℤ) (l : List ℤ) (x : ℝ) : ev (scale a l) x = a*ev l x := by
  induction l with
  | nil => simp [scale, ev]
  | cons b l ih => simp only [scale, ev, ih]; push_cast; ring

theorem ev_times (a : ℤ) (l : List ℤ) (x : ℝ) : ev (times a l) x = (a+x)*ev l x := by
  rw [times, ev_add, ev_scale, ev]; push_cast; ring

theorem ev_even (l : List ℤ) (x : ℝ) : ev (even l) x = ev l (x^2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [even, ev, ih]; push_cast; ring

theorem ev_derFrom (k : ℕ) (l : List ℤ) (x : ℝ) : ev (derFrom (k+1) l) x = ev (derFrom 1 l) x + k*ev l x := by
  induction l generalizing k with
  | nil => simp [derFrom, ev]
  | cons a l ih => simp only [derFrom, ev, ih (k+1), ih 1]; push_cast; ring

theorem hasDerivAt_ev (l : List ℤ) (x : ℝ) : HasDerivAt (ev l) (ev (der l) x) x := by
  induction l with
  | nil => exact hasDerivAt_const x _
  | cons a l ih =>
    refine (((hasDerivAt_id x).mul ih).const_add (a:ℝ)).congr_deriv ?_
    cases l with
    | nil => simp [der, derFrom, ev]
    | cons b l => simp only [der, derFrom, ev, ev_derFrom 1 l, id]; push_cast; ring

/-! ### The power series -/

theorem besFrom_near (n N k : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    |ev (besFrom n N k (k.factorial*(k+n).factorial)) w -
      ∑ i ∈ Finset.range N, 2^130*16^(k+i)*w^i/((k+i).factorial*(k+i+n).factorial)| ≤ N := by
  induction N generalizing k with
  | zero => simp [besFrom, ev]
  | succ N ih =>
    have h1 := fact_pos k
    have h2 := fact_pos (k+n)
    have t : |(((2^(130+4*k)/(k.factorial*(k+n).factorial) : ℕ) : ℤ) : ℝ) -
        2^130*16^(k+0)*w^0/((k+0).factorial*(k+0+n).factorial)| ≤ 1 := by
      have := floor_near ((2^(130+4*k) : ℕ) : ℤ) (Nat.mul_pos k.factorial_pos (k+n).factorial_pos)
      rw [← Int.natCast_div] at this
      push_cast at this ⊢
      rw [pow_zero, mul_one, add_zero, show (2:ℝ)^130*16^k = 2^(130+4*k) by rw [pow_add, pow_mul]; norm_num]
      exact this
    have r := ih (k+1)
    rw [show (k+1).factorial*(k+1+n).factorial = k.factorial*(k+n).factorial*((k+1)*(k+1+n)) by
      rw [show k+1+n = (k+n)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring] at r
    have m := unit_mul hw r
    rw [besFrom, ev, Finset.sum_range_succ', add_comm (Finset.sum _ _)]
    have e : w*∑ i ∈ Finset.range N, 2^130*16^(k+1+i)*w^i/((k+1+i).factorial*(k+1+i+n).factorial) =
        ∑ i ∈ Finset.range N, 2^130*16^(k+(i+1))*w^(i+1)/((k+(i+1)).factorial*(k+(i+1)+n).factorial) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k+1+i = k+(i+1) by omega, pow_succ w i]; ring
    rw [mul_sub, e] at m
    have := abs_add_le _ _ |>.trans (add_le_add t m)
    rw [Nat.cast_succ]
    refine le_trans (le_of_eq ?_) (this.trans (by linarith))
    congr 1; ring

/-- The list holds the power series on `[-1, 1]`. -/
theorem besList_near {n : ℕ} (hn : n ≤ 1) {w : ℝ} (hw : |w| ≤ 1) :
    |ev (besList n) w/2^130 - F n (16*w)| ≤ 1/2^124 := by
  have z : |16*w| ≤ 16 := by rw [abs_mul]; norm_num; linarith
  have a := besFrom_near n 36 0 hw
  have b := F_near n 36 (z := 16*w) (by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    push_cast; nlinarith)
  have one : (0:ℕ).factorial*(0+n).factorial = 1 := by interval_cases n <;> decide
  rw [one] at a
  change |ev (besList n) w - _| ≤ _ at a
  have e : ∑ i ∈ Finset.range 36, 2^130*16^(0+i)*w^i/((0+i).factorial*(0+i+n).factorial : ℝ) =
      2^130*∑ i ∈ Finset.range 36, (16*w)^i/(i.factorial*(i+n).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.zero_add, mul_pow]; ring
  rw [e] at a
  have t : 2*(|16*w|^36/((36:ℕ).factorial*(36+n).factorial : ℝ)) ≤ 1/2^130 := by
    have h1 : |16*w|^36 ≤ 16^36 := pow_le_pow_left₀ (abs_nonneg _) z 36
    have h2 : (2^138 : ℝ) ≤ (36:ℕ).factorial := by exact_mod_cast (by decide +kernel : 2^138 ≤ (36:ℕ).factorial)
    have h3 : (2^138 : ℝ) ≤ (36+n).factorial := h2.trans (by exact_mod_cast Nat.factorial_le (by omega))
    calc 2*(|16*w|^36/((36:ℕ).factorial*(36+n).factorial : ℝ)) ≤ 2*(16^36/(2^138*2^138)) := by gcongr
      _ ≤ _ := by norm_num
  have b' := b.trans t
  generalize ∑ i ∈ Finset.range 36, (16*w)^i/(i.factorial*(i+n).factorial : ℝ) = S at *
  have s : |ev (besList n) w/2^130 - S| ≤ 36/2^130 := by
    rw [show ev (besList n) w/2^130 - S = (ev (besList n) w - 2^130*S)/2^130 by field_simp, abs_div,
      abs_of_pos (show (0:ℝ) < 2^130 by positivity)]
    gcongr; exact_mod_cast a
  rw [abs_sub_comm] at b'
  have := abs_sub_le (ev (besList n) w/2^130) S (F n (16*w))
  refine this.trans ((add_le_add s b').trans (by norm_num))

theorem I0_series {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : |ev (besList 0) (v^2)/2^130 - besselI 0 (8*v)| ≤ 1/2^124 := by
  have := besList_near (n := 0) (by omega) (w := v^2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)
  rwa [besselI_eq, pow_zero, one_mul, show (8*v)^2/4 = 16*v^2 by ring]

theorem I1_series {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |4*v*(ev (besList 1) (v^2)/2^130) - besselI 1 (8*v)| ≤ v/2^122 := by
  have := besList_near (n := 1) (by omega) (w := v^2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)
  rw [besselI_eq, show (8*v)^2/4 = 16*v^2 by ring, show (8*v/2)^1*F 1 (16*v^2) = 4*v*F 1 (16*v^2) by ring, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity)]
  calc 4*v * |ev (besList 1) (v^2)/2^130 - F 1 (16*v^2)| ≤ 4*v*(1/2^124) := by gcongr
    _ = _ := by ring

/-! ### Taylor polynomials -/

theorem sqrt_shift (x y u v : ℝ) : √((x+u)^2+(y+v)^2) ≤ √(x^2+y^2) + |u| + |v| := by
  have S := sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
  have S0 := sqrt_nonneg (x^2+y^2)
  have hx : |x| ≤ √(x^2+y^2) := abs_le_sqrt (by nlinarith [sq_nonneg y])
  have hy : |y| ≤ √(x^2+y^2) := abs_le_sqrt (by nlinarith [sq_nonneg x])
  rw [sqrt_le_left (by positivity)]
  have h1 : x*u ≤ √(x^2+y^2) * |u| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h2 : y*v ≤ √(x^2+y^2) * |v| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  nlinarith [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]

theorem abs_le_pair (x y : ℝ) : |x| ≤ √(x^2+y^2) ∧ |y| ≤ √(x^2+y^2) :=
  ⟨abs_le_sqrt (by nlinarith [sq_nonneg y]), abs_le_sqrt (by nlinarith [sq_nonneg x])⟩

theorem cellRes_eq (a : ℤ) (p : List ℤ) (t : ℝ) : ev (cellRes a p (der p) (der (der p))) t =
    4*(a+t)*ev (der (der p)) t + 4*ev (der p) t - (a+t)*ev p t := by
  rw [cellRes, ev_sub, ev_add, ev_scale, ev_scale, ev_times, ev_times]; push_cast; ring

/-- The error of `p` on `[n, n+1]`, where `p` belongs to `x = (2n+1+t)/2`. -/
theorem cell_near {n R : ℕ} (hn : 1 ≤ n) {p : List ℤ} (hR : total (cellRes (2*n+1 : ℕ) p (der p) (der (der p))) ≤ R)
    {s : ℝ} (start : √((ev p (-1) - 2^90*besselI 0 n)^2 + (2*ev (der p) (-1) - 2^90*besselI 1 n)^2) ≤ s)
    {x : ℝ} (hx : x ∈ Icc (n:ℝ) (n+1)) :
    √((ev p (2*x-(2*n+1)) - 2^90*besselI 0 x)^2 + (2*ev (der p) (2*x-(2*n+1)) - 2^90*besselI 1 x)^2) ≤
      2.719*(s + R/(2*n)) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : ∀ y ∈ Icc (n:ℝ) (n+1), 0 < y := fun y hy => by linarith [hy.1]
  have lin : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2*y-(2*n+1)) 2 y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul 2).sub_const (2*(n:ℝ)+1)
  have S := system (β := 1) (ρ := R/(2*n)) (a := n) (b := n+1)
    (d := fun y => ev p (2*y-(2*n+1)) - 2^90*besselI 0 y) (e := fun y => 2*ev (der p) (2*y-(2*n+1)) - 2^90*besselI 1 y)
    (d' := fun y => ev (der p) (2*y-(2*n+1))*2 - 2^90*besselI 1 y)
    (e' := fun y => 2*(ev (der (der p)) (2*y-(2*n+1))*2) - 2^90*(besselI 0 y - besselI 1 y/y))
    (fun y hy => ((hasDerivAt_ev p _).comp y (lin y)).sub ((hasDerivAt_I0 y).const_mul _))
    (fun y hy => (((hasDerivAt_ev (der p) _).comp y (lin y)).const_mul 2).sub ((hasDerivAt_I1 (pos y hy).ne').const_mul _))
    zero_le_one (by positivity) (fun y hy => ?_) hx
  · rw [show 2*(n:ℝ)-(2*n+1) = -1 by ring, one_mul] at S
    have e1 : exp (x-n) ≤ 2.719 := by
      have := exp_one_lt_d9
      exact (exp_le_exp.mpr (show x - n ≤ 1 by linarith [hx.2])).trans (by linarith)
    have s0 := (sqrt_nonneg _).trans start
    refine S.trans ?_
    have h1 : (R:ℝ)/(2*n)*(x-n) ≤ R/(2*n) := mul_le_of_le_one_right (by positivity) (by linarith [hx.2])
    have h2 : 0 ≤ (R:ℝ)/(2*n)*(x-n) := mul_nonneg (by positivity) (by linarith [hx.1])
    exact mul_le_mul e1 (add_le_add start h1) (by positivity) (by norm_num)
  · have y0 := pos y hy
    obtain ⟨t, ht⟩ : ∃ t, t = 2*y-(2*n+1) := ⟨_, rfl⟩
    have r := (ev_total (cellRes (2*n+1 : ℕ) p (der p) (der (der p))) (x := t) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans
      (Nat.cast_le.mpr hR)
    rw [cellRes_eq] at r
    push_cast at r
    rw [show 2*(n:ℝ)+1+t = 2*y by rw [ht]; ring] at r
    simp only [← ht]
    generalize ev p t = P at *
    generalize ev (der p) t = Q at *
    generalize ev (der (der p)) t = T at *
    generalize besselI 0 y = A
    generalize besselI 1 y = C
    obtain ⟨D, hD⟩ : ∃ D, D = P - 2^90*A := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = 2*Q - 2^90*C := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = 4*(2*y)*T + 4*Q - 2*y*P := ⟨_, rfl⟩
    rw [← hW] at r
    have e : 2*(T*2) - 2^90*(A - C/y) = D - G/y + W/(2*y) := by rw [hD, hG, hW]; field_simp; ring
    rw [← hD, ← hG, e, show Q*2 - 2^90*C = G by rw [hG]; ring]
    have w : G*(W/(2*y)) ≤ R/(2*n)*√(D^2+G^2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm, abs_div, abs_of_pos (show 0 < 2*y by positivity)]
      have := hy.1
      exact mul_le_mul (by gcongr) (abs_le_pair D G).2 (abs_nonneg _) (by positivity)
    have g : 0 ≤ G^2/y := by positivity
    have e2 : D*G + G*(D - G/y + W/(2*y)) = 2*(D*G) - G^2/y + G*(W/(2*y)) := by ring
    rw [e2]
    nlinarith [sq_nonneg (D-G)]

/-- What the chain of cells proves about the cell `[n, n+1]` with the center `u`. -/
def CellOk (n : ℕ) (u : ℤ × ℤ) : Prop := ∀ x ∈ Icc (n:ℝ) (n+1),
  |ev (taylor n u) (2*x-(2*n+1)) - 2^90*besselI 0 x| ≤ 2^90*besselI 1 x/2^79 ∧
  |2*ev (der (taylor n u)) (2*x-(2*n+1)) - 2^90*besselI 1 x| ≤ 2^90*besselI 1 x/2^79

theorem cells_sound {l : List (ℤ × ℤ)} {n E : ℕ} {P Q : ℤ} (h : cells n l P Q E = true) (hn : 1 ≤ n)
    (start : √((P - 2^90*besselI 0 n)^2 + (Q - 2^90*besselI 1 n)^2) ≤ E) {i : ℕ} {u : ℤ × ℤ} (hu : l[i]? = some u) :
    CellOk (n+i) u := by
  induction l generalizing n P Q E i with
  | nil => simp at hu
  | cons w l ih =>
    simp only [cells, taylorI_eq, forceInts_eq, totalN_eq, Arc.evalI_eq, AsIf.Sweep.forceNat_eq, AsIf.EFT.Lane.forceInt_eq,
      add_zero, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    generalize hp : taylor n w = p at *
    generalize hR : total (cellRes (2*n+1 : ℕ) p (der p) (der (der p))) = R at *
    generalize hE : (E + (P - eval p (-1)).natAbs + (Q - 2*eval (der p) (-1)).natAbs + R/(2*n) + 1)*2719/1000 + 1 = E' at *
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have a1 : ev p (-1) = (eval p (-1) : ℤ) := by rw [← ev_int]; norm_num
    have b1 : ev (der p) (-1) = (eval (der p) (-1) : ℤ) := by rw [← ev_int]; norm_num
    have a2 : ev p 1 = (eval p 1 : ℤ) := by rw [← ev_int]; norm_num
    have b2 : ev (der p) 1 = (eval (der p) 1 : ℤ) := by rw [← ev_int]; norm_num
    generalize eval p (-1) = a at *
    generalize eval (der p) (-1) = b at *
    have s := sqrt_shift (P - 2^90*besselI 0 n) (Q - 2^90*besselI 1 n) (a - P) (2*b - Q)
    rw [show (P:ℝ) - 2^90*besselI 0 n + (a - P) = ev p (-1) - 2^90*besselI 0 n by rw [a1]; ring,
      show (Q:ℝ) - 2^90*besselI 1 n + (2*b - Q) = 2*ev (der p) (-1) - 2^90*besselI 1 n by rw [b1]; ring] at s
    have c {x : ℝ} (hx : x ∈ Icc (n:ℝ) (n+1)) := cell_near hn hR.le (s.trans (add_le_add (add_le_add start le_rfl) le_rfl)) hx
    have big : 2.719*((E:ℝ) + |(a:ℝ) - P| + |2*(b:ℝ) - Q| + R/(2*n)) ≤ E' := by
      have f : (R:ℝ)/(2*n) ≤ (R/(2*n) : ℕ) + 1 := by
        have := (Nat.div_lt_iff_lt_mul (show 0 < 2*n by omega)).mp (Nat.lt_succ_self (R/(2*n)))
        have : (R:ℝ) < ((R/(2*n) : ℕ) + 1)*(2*n) := by exact_mod_cast this
        rw [div_le_iff₀ (by positivity)]; exact this.le
      have g1 : ((P - a).natAbs : ℝ) = |(a:ℝ) - P| := by rw [abs_sub_comm, Nat.cast_natAbs]; push_cast; rfl
      have g2 : ((Q - 2*b).natAbs : ℝ) = |2*(b:ℝ) - Q| := by rw [abs_sub_comm, Nat.cast_natAbs]; push_cast; rfl
      rw [← g1, ← g2]
      have q := Nat.lt_div_mul_add (a := (E + (P-a).natAbs + (Q-2*b).natAbs + R/(2*n) + 1)*2719) (show 0 < 1000 by decide)
      have : (E + (P-a).natAbs + (Q-2*b).natAbs + R/(2*n) + 1)*2719 ≤ 1000*E' := by omega
      have : ((E:ℝ) + (P-a).natAbs + (Q-2*b).natAbs + (R/(2*n) : ℕ) + 1)*2719 ≤ 1000*E' := by exact_mod_cast this
      linarith
    have at' (x : ℝ) (hx : x ∈ Icc (n:ℝ) (n+1)) := (c hx).trans big
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [Nat.add_zero, CellOk, hp]
      intro x hx
      have here := at' x hx
      have left := at' n ⟨le_rfl, by linarith⟩
      rw [show 2*(n:ℝ)-(2*n+1) = -1 by ring, b1] at left
      have l2 := (abs_le.mp ((abs_le_pair _ _).2.trans left)).2
      have h1 : (E':ℝ)*2^80 ≤ 2*b := by exact_mod_cast h1
      have m := besselI_mono 1 (mem_Ici.mpr n0.le) (mem_Ici.mpr (n0.le.trans hx.1)) hx.1
      have E0 : (0:ℝ) ≤ E' := Nat.cast_nonneg _
      have k : (E':ℝ) ≤ 2^90*besselI 1 x/2^79 := by
        rw [le_div_iff₀ (by positivity)]
        have : (E':ℝ)*2^80 ≤ 2^90*besselI 1 x + E' := by linarith
        nlinarith
      exact ⟨((abs_le_pair _ _).1.trans here).trans k, ((abs_le_pair _ _).2.trans here).trans k⟩
    · rw [List.getElem?_cons_succ] at hu
      have right := at' (n+1) ⟨by linarith, le_rfl⟩
      rw [show 2*((n:ℝ)+1)-(2*n+1) = 1 by ring, a2, b2] at right
      have := ih h3 (by omega) (by push_cast; exact right) hu
      rwa [show n+1+i = n+(i+1) by omega] at this

end AsIfReal.BesselI
