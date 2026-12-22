import AsIfReal.Exp
import AsIf.MathCore.Expm1Far
import AsIf.MathCore.Expm1Branch
import AsIf.MathCore.Expm1Table
import AsIf.MathCore.ExpGridSweep1
import AsIf.MathCore.ExpGridSweep2

/-!
**The C function `as_if_expm1f_cr` rounds `e^x - 1` correctly for every binary32 input.**

The first half holds for every `a*e^x + b*e^-x + c`, and `sinhf` and `coshf` use it too: the
distance between the polynomials of `AsIf.MathCore.Expm1Grid` and the real function.
-/

namespace AsIfReal.Expm1
open AsIf AsIf.Hyp AsIf.Expm1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp (LN LN2 taylor offset inCell units gapOf wordOf)
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- The real function of a mix. -/
noncomputable def mixAt (m : Mix) (X : ℝ) : ℝ := m.a*exp X + m.b*exp (-X) + m.c

/-! One rounding decides both the computed value and the exact one. -/

theorem half_normal {K : ℤ} (h : -126 ≤ K) : half K = 1/2^24 := by
  unfold half gapOf
  rw [show (-126 - K).toNat = 0 by omega]
  norm_num [zpow_neg]

/-- `P` is far from every midpoint, and near the exact value `F` and the computed value `W`. The
function is `F/2^j`. -/
theorem transfer {K : ℤ} {j : ℕ} {F W P D e1 e2 : ℝ} {y : BitVec 32} (hj : j ≤ 1) (K0 : -125 ≤ K)
    (r1 : 2^K*(1 - 1/2^27) ≤ F) (r2 : F ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40)) (hP : |P - F| ≤ e1)
    (hW : |W - F| ≤ e2) (far : ∀ z : ℤ, z % 2 = 1 → D ≤ |P - z*(2^K/2^24)|) (room : e1 + e2 < D)
    (small : e2 ≤ 2^K/2^28) (N : Nearest (W/2^j) y) : Nearest (F/2^j) y := by
  have K1 : (0:ℝ) < 2^K := by positivity
  have split (v : ℝ) : v/2^j = 2^(K-j)*(v/2^K) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
  rw [split] at N ⊢
  have hW' := abs_le.mp hW
  have hP' := abs_le.mp hP
  have q1 : (1:ℝ) - 1/2^27 ≤ F/2^K := by rw [le_div_iff₀ K1]; linarith
  have q2 : F/2^K ≤ 2*(1 + 1/2^27) + 1/2^40 := by rw [div_le_iff₀ K1]; linarith
  have d1 : -(1/2^28) ≤ W/2^K - F/2^K := by
    rw [← sub_div, le_div_iff₀ K1]; linarith
  have d2 : W/2^K - F/2^K ≤ 1/2^28 := by
    rw [← sub_div, div_le_iff₀ K1]; linarith
  have n1 : (1:ℝ) - 1/2^26 ≤ 1 - 1/2^27 - 1/2^28 := by norm_num
  have n2 : (2:ℝ)*(1 + 1/2^27) + 1/2^40 + 1/2^28 ≤ 2*(1 + 1/2^26) := by norm_num
  have n3 : (0:ℝ) < 1/2^28 := by positivity
  refine nearest_of_sides N (by linarith) (by linarith) (by linarith) (by linarith) fun z hz => ?_
  rw [half_normal (by omega)]
  have f := far z hz
  have e : (z:ℝ)*(1/2^24) = z*(2^K/2^24)/2^K := by field_simp
  rw [e]
  rcases le_total 0 (P - z*(2^K/2^24)) with pos | neg
  · rw [abs_of_nonneg pos] at f
    left
    constructor <;> apply div_lt_div_of_pos_right _ K1 <;> linarith
  · rw [abs_of_nonpos neg] at f
    right; left
    constructor <;> apply div_lt_div_of_pos_right _ K1 <;> linarith

/-! The polynomial of a cell. -/

theorem weight_real {c : ℤ} (h : -64 ≤ c/32) :
    ((weight c : ℤ) : ℝ) = (entry (2*(c%32).toNat+1) : ℝ)/2^100*2^(c/32)*2^164 := by
  unfold weight
  push_cast
  rw [split_power (E := 64 + c/32) (m := 64) (F := c/32) (by push_cast; ring) (by omega),
    show (2:ℝ)^164 = 2^100*2^64 by rw [← pow_add]]
  field_simp

/-- The table entry times the polynomial, against `e^X / 2^(c/32)`. -/
theorem cell_near {c Y : ℤ} {X : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56) :
    |fraction c X - (entry (2*(c%32).toNat+1) : ℝ)/2^100*((Poly.eval taylor Y : ℝ)/2^448)| ≤
        (entry (2*(c%32).toNat+1) : ℝ)/2^100*(1.1*(0.75/2^48)) ∧
      fraction c X ≤ 1.0114*((entry (2*(c%32).toNat+1) : ℝ)/2^100) ∧
      0.9887*((entry (2*(c%32).toNat+1) : ℝ)/2^100) ≤ fraction c X := by
  have Tn := taylor_near rfl hY
  have C := exp_close inside near (by norm_num)
  have both : |(Poly.eval taylor Y : ℝ)/2^448 - exp (X - (2*c+1)*(log 2/64))| ≤ 0.75/2^48 :=
    join_near Tn C (by norm_num)
  have F' := fraction_near inside (by norm_num) both
  have F := abs_le.mp F'
  obtain ⟨-, l2, l3⟩ := lead_near c
  have s := exp_inside inside
  have t := abs_le.mp both
  refine ⟨F', ?_⟩
  clear F' Tn C
  generalize (Poly.eval taylor Y : ℝ)/2^448 = T at *
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  generalize fraction c X = V at *
  generalize exp (X - (2*c+1)*(log 2/64)) = d at *
  have E0 : 0 < E := by linarith
  have n : (0.75:ℝ)/2^48 ≤ 0.0001 := by norm_num
  have m : (1.1:ℝ)*(0.75/2^48) ≤ 0.0002 := by norm_num
  have a1 := mul_le_mul_of_nonneg_left (show T ≤ 1.0112 by linarith) E0.le
  have a2 := mul_le_mul_of_nonneg_left (show (0.9889:ℝ) ≤ T by linarith) E0.le
  have a3 := mul_le_mul_of_nonneg_left m E0.le
  constructor <;> linarith [F.1, F.2]

/-- One exponential of a cell, and its weight. -/
theorem term_near {c Y : ℤ} {X : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (h : -64 ≤ c/32) :
    |((weight c : ℤ) : ℝ)/2^164*((Poly.eval taylor Y : ℤ)/2^448) - exp X| ≤ 0.9/2^48*exp X ∧
      0.988*exp X ≤ ((weight c : ℤ) : ℝ)/2^164 := by
  obtain ⟨F, up, dn⟩ := cell_near inside hY near
  obtain ⟨-, l2, l3⟩ := lead_near c
  rw [weight_real h, exp_split c X, mul_div_cancel_right₀ _ (by positivity)]
  generalize (Poly.eval taylor Y : ℝ)/2^448 = T at *
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  generalize fraction c X = V at *
  have Q0 : (0:ℝ) < 2^(c/32) := by positivity
  generalize (2:ℝ)^(c/32) = Q at *
  have E0 : 0 < E := by linarith
  constructor
  · rw [show E*Q*T - Q*V = -(Q*(V - E*T)) by ring, abs_neg, abs_mul, abs_of_pos Q0]
    calc Q*|V - E*T| ≤ Q*(E*(1.1*(0.75/2^48))) := by gcongr
      _ ≤ Q*(V/0.9887*(1.1*(0.75/2^48))) := by gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      _ = (1.1*0.75/0.9887)/2^48*(Q*V) := by ring
      _ ≤ _ := by
        have V0 : 0 ≤ V := le_trans (by positivity) dn
        gcongr; norm_num
  · rw [show 0.988*(Q*V) = Q*(0.988*V) by ring, mul_comm E Q]
    gcongr; linarith

/-- An input lies in the cell that a sweep gives for it. -/
theorem cell_at {st : ℕ} {s c : ℤ} {X : ℝ} (hX : |X| ≤ 128) (step : (st:ℝ)*s/2^80 = X)
    (c1 : 2*c*LN ≤ st*s) (c2 : st*s < 2*(c+1)*LN) : Inside (X - (2*c+1)*(log 2/64)) ∧
      |((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ 0.010832 ∧
      |((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 := by
  obtain ⟨L1, L2, L3⟩ := LN_near
  have l := ln2_bounds
  have Y : ((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80 = X - (2*c+1)*((LN:ℝ)/2^80) := by
    rw [← step]; push_cast; ring
  have size : |((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ (LN:ℝ)/2^80 := by
    have a : |st*s - (2*c+1)*LN| ≤ (LN : ℤ) := by rw [abs_le]; constructor <;> linarith
    have a : |((st*s - (2*c+1)*LN : ℤ) : ℝ)| ≤ (LN : ℝ) := by exact_mod_cast a
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr
  have n1 : (1:ℝ)/2^80 ≤ 1/2^30 := by norm_num
  have n2 : (0.6932:ℝ)/64 + 1/2^30 ≤ 0.010832 := by norm_num
  have size' : |((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ 0.010832 := by linarith [l.2]
  have near := centre (c := c) (T := X) (a := 0) hX (by simp) (by norm_num) L1 L2 (by rw [← Y]; linarith)
  rw [← Y] at near
  have near : |((st*s - (2*c+1)*LN : ℤ) : ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 :=
    near.trans (by norm_num)
  refine ⟨?_, size', near⟩
  have n3 : (1:ℝ)/2^56 + 1/2^80 ≤ 1/2^29 := by norm_num
  unfold Inside
  rw [abs_le] at *
  constructor <;> linarith [near.1, near.2, size.1, size.2]

/-- The centre of the mirrored cell. -/
theorem mirror (c : ℤ) (X : ℝ) : -X - (2*((-c-1 : ℤ):ℝ)+1)*(log 2/64) = -(X - (2*c+1)*(log 2/64)) := by
  push_cast; ring

theorem line_near {m : Mix} {c Y : ℤ} {X : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (h1 : -64 ≤ c/32) (h2 : c/32 ≤ 63) :
    |((Poly.eval (m.line c) Y : ℤ) : ℝ)/2^612 - mixAt m X| ≤
      0.9/2^48*(|(m.a:ℝ)| * exp X + |(m.b:ℝ)| * exp (-X)) := by
  have A := (term_near inside hY near h1).1
  have B := (term_near (c := -c-1) (Y := -Y) (X := -X) (by rw [mirror]; unfold Inside at *; rwa [abs_neg])
    (by push_cast; rwa [neg_div, abs_neg])
    (by rw [mirror]; push_cast; rw [neg_div, ← neg_sub', abs_neg]; exact near) (by omega)).1
  have e : ((Poly.eval (m.line c) Y : ℤ) : ℝ)/2^612 =
      m.a*(((weight c : ℤ) : ℝ)/2^164*((Poly.eval taylor Y : ℤ)/2^448)) +
      m.b*(((weight (-c-1) : ℤ) : ℝ)/2^164*((Poly.eval taylor (-Y) : ℤ)/2^448)) + m.c := by
    rw [Mix.eval_line]
    generalize weight c = w1
    generalize weight (-c-1) = w2
    generalize Poly.eval taylor Y = p1
    generalize Poly.eval taylor (-Y) = p2
    have s : (2:ℝ)^612 = 2^164*2^448 := by rw [← pow_add]
    have n : (((2^612 : ℕ) : ℤ) : ℝ) = 2^612 := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    simp only [Int.cast_add, Int.cast_mul, n]
    rw [s]; field_simp
  rw [e]
  unfold mixAt
  generalize ((weight c : ℤ) : ℝ)/2^164*((Poly.eval taylor Y : ℤ)/2^448) = p at *
  generalize ((weight (-c-1) : ℤ) : ℝ)/2^164*((Poly.eval taylor (-Y) : ℤ)/2^448) = q at *
  rw [show m.a*p + m.b*q + m.c - (m.a*exp X + m.b*exp (-X) + m.c) = m.a*(p - exp X) + m.b*(q - exp (-X)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ |(m.a:ℝ)| * (0.9/2^48*exp X) + |(m.b:ℝ)| * (0.9/2^48*exp (-X)) := by gcongr
    _ = _ := by ring

set_option exponentiation.threshold 400 in
theorem gap_real (r : Span) (c : ℤ) :
    ((r.gap c : ℕ) : ℝ) = (((weight c : ℤ) : ℝ)*r.r1 + 2^164*r.r2)*2^398 := by
  unfold Span.gap weight; push_cast; ring

/-- **An input that the sweep of a span clears.** `W` is the computed value. -/
theorem span_nearest {r : Span} {s : ℤ} {j : ℕ} {X W e2 : ℝ} {y : BitVec 32} (hX : |X| ≤ 40)
    (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) (step : (r.step:ℝ)*s/2^80 = X) (hj : j ≤ 1) (K0 : -125 ≤ r.K)
    (r1 : 2^r.K*(1 - 1/2^27) ≤ mixAt r.mix X) (r2 : mixAt r.mix X ≤ 2^r.K*(2*(1 + 1/2^27) + 1/2^40))
    (hW : |W - mixAt r.mix X| ≤ e2)
    (room : 0.9/2^48*(|(r.mix.a:ℝ)| * exp X + |(r.mix.b:ℝ)| * exp (-X)) + e2 <
      (0.988*r.r1*exp X + r.r2)/2^50)
    (small : e2 ≤ 2^r.K/2^28) (N : Nearest (W/2^j) y) : Nearest (mixAt r.mix X/2^j) y := by
  obtain ⟨c, c1, c2, far⟩ := Span.clear ok swept lo hi soft
  have l := ln2_bounds
  have hK : 0 ≤ 588 + r.K := by omega
  obtain ⟨inside, size', near⟩ := cell_at (hX.trans (by norm_num)) step c1 c2
  -- The tables of weights cover the cell.
  have cell : -64 ≤ c/32 ∧ c/32 ≤ 63 := by
    have b := abs_le.mp (inside_bound inside)
    have x := abs_le.mp hX
    have c3 : (-4000:ℝ) < 2*c+1 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c4 : (2*c+1 : ℝ) < 4000 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c3 : (-4000:ℤ) < 2*c+1 := by exact_mod_cast c3
    have c4 : (2*c+1 : ℤ) < 4000 := by exact_mod_cast c4
    omega
  have T := (term_near inside size' near cell.1).2
  refine transfer (D := (0.988*r.r1*exp X + r.r2)/2^50) hj K0 r1 r2 (line_near inside size' near cell.1 cell.2)
    hW (fun z hz => ?_) room small N
  have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
  rw [Nat.cast_natAbs, Int.cast_abs, gap_real] at f
  have h1 : (2:ℝ)^(588 + r.K).toNat = 2^588*2^r.K := split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^612 = 2^164*(2^398*2^50) := by rw [← pow_add, ← pow_add]
  have h3 : (2:ℝ)^588 = 2^164*(2^398*2^26) := by rw [← pow_add, ← pow_add]
  have h4 : (((2:ℤ)^(588 + r.K).toNat : ℤ) : ℝ) = 2^588*2^r.K := by rw [Int.cast_pow, Int.cast_ofNat, h1]
  rw [Int.cast_sub, Int.cast_mul, h4, h3] at f
  rw [h2]
  generalize ((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
  generalize ((weight c : ℤ) : ℝ) = w at *
  have A0 : (0:ℝ) < 2^164 := by positivity
  have B0 : (0:ℝ) < 2^398 := by positivity
  generalize (2:ℝ)^164 = A at *
  generalize (2:ℝ)^398 = B at *
  have e : P/(A*(B*2^50)) - z*(2^r.K/2^24) = (P - z*(A*(B*2^26)*2^r.K))/(A*(B*2^50)) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show 0 < A*(B*2^50) by positivity), le_div_iff₀ (by positivity)]
  refine le_trans ?_ f
  have T' : 0.988*exp X*A ≤ w := by rwa [le_div_iff₀ A0] at T
  have : 0.988*exp X*A*r.r1 ≤ w*r.r1 := by gcongr
  calc (0.988*r.r1*exp X + r.r2)/2^50*(A*(B*2^50)) = (0.988*exp X*A*r.r1 + A*r.r2)*B := by
        field_simp
    _ ≤ _ := by gcongr

/-! The polynomial of a patch. -/

/-- The Maclaurin polynomial of a mix, times `2^100`. -/
noncomputable def macl (m : Mix) (X : ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | i, f::l => m.sign i*f + X*macl m X (i+1) l

theorem series_real {m : Mix} {g : ℕ} {s : ℤ} {X : ℝ} (hX : X*2^g = s) (l : List ℕ) (i : ℕ) :
    ((Poly.eval (m.series g i l) s : ℤ) : ℝ)*2^g = 2^(g*l.length)*macl m X i l := by
  induction l generalizing i with
  | nil => simp [Mix.series, Poly.eval, macl]
  | cons f l ih =>
    have h := ih (i+1)
    simp only [Mix.series, Poly.eval, macl, List.length_cons]
    push_cast
    rw [mul_add g, pow_add, mul_one]
    linear_combination (s:ℝ)*h - 2^(g*l.length)*macl m X (i+1) l*hX

theorem macl_split (m : Mix) (X : ℝ) : macl m X 0 inverse/2^100 =
    m.a*(macl ⟨1, 0, 0⟩ X 0 inverse/2^100) + m.b*(macl ⟨1, 0, 0⟩ (-X) 0 inverse/2^100) + m.c := by
  simp only [inverse, macl, Mix.sign, Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, Bool.cond_true, Bool.cond_false,
    Nat.zero_mod]
  push_cast
  ring

theorem macl_near {X : ℝ} (h : |X| ≤ 1/4) :
    |macl ⟨1, 0, 0⟩ X 0 inverse/2^100 - exp X| ≤ |X|^3/2^63 := by
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 15 by norm_num)
  have t : |X|^15*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ) ≤ |X|^3*(1/2^64) := by
    calc _ = |X|^3*(|X|^12*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by ring
      _ ≤ |X|^3*((1/4)^12*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := by gcongr; norm_num [Nat.factorial]
  have b := abs_le.mp (b.trans t)
  have pw (i : ℕ) (hi : 3 ≤ i) : |X^i| ≤ |X|^3 := by
    rw [abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg _) (h.trans (by norm_num)) hi
  have term {a b : ℝ} (i : ℕ) (hi : 3 ≤ i) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*|X|^3) ≤ (a - b)*X^i ∧ (a - b)*X^i ≤ 1/2^100*|X|^3 := by
    rw [← abs_le, abs_mul]; gcongr; exact pw i hi
  have t3 := term 3 (by norm_num) (a := 211275100038038233582783867563/2^100) (b := 1/6) (by norm_num [abs_le])
  have t4 := term 4 (by norm_num) (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t5 := term 5 (by norm_num) (a := 10563755001901911679139193378/2^100) (b := 1/120) (by norm_num [abs_le])
  have t6 := term 6 (by norm_num) (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t7 := term 7 (by norm_num) (a := 251517976235759801884266509/2^100) (b := 1/5040) (by norm_num [abs_le])
  have t8 := term 8 (by norm_num) (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t9 := term 9 (by norm_num) (a := 3493305225496663915059257/2^100) (b := 1/362880) (by norm_num [abs_le])
  have t10 := term 10 (by norm_num) (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have t11 := term 11 (by norm_num) (a := 31757320231787853773266/2^100) (b := 1/39916800) (by norm_num [abs_le])
  have t12 := term 12 (by norm_num) (a := 2646443352648987814439/2^100) (b := 1/479001600) (by norm_num [abs_le])
  have t13 := term 13 (by norm_num) (a := 203572565588383678034/2^100) (b := 1/6227020800) (by norm_num [abs_le])
  have t14 := term 14 (by norm_num) (a := 14540897542027405574/2^100) (b := 1/87178291200) (by norm_num [abs_le])
  have e : macl ⟨1, 0, 0⟩ X 0 inverse/2^100 = ∑ m ∈ Finset.range 15, X^m/(m.factorial : ℝ) + (
      (211275100038038233582783867563/2^100 - 1/6)*X^3 +
      (52818775009509558395695966891/2^100 - 1/24)*X^4 +
      (10563755001901911679139193378/2^100 - 1/120)*X^5 +
      (1760625833650318613189865563/2^100 - 1/720)*X^6 +
      (251517976235759801884266509/2^100 - 1/5040)*X^7 +
      (31439747029469975235533314/2^100 - 1/40320)*X^8 +
      (3493305225496663915059257/2^100 - 1/362880)*X^9 +
      (349330522549666391505926/2^100 - 1/3628800)*X^10 +
      (31757320231787853773266/2^100 - 1/39916800)*X^11 +
      (2646443352648987814439/2^100 - 1/479001600)*X^12 +
      (203572565588383678034/2^100 - 1/6227020800)*X^13 +
      (14540897542027405574/2^100 - 1/87178291200)*X^14) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, inverse, macl, Mix.sign,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, Bool.cond_true, Bool.cond_false, Nat.zero_mod]
    push_cast; ring
  have n : 12*(1/2^100*|X|^3) ≤ |X|^3*(1/2^64) := by
    have : (12:ℝ)*(1/2^100) ≤ 1/2^64 := by norm_num
    calc _ = |X|^3*(12*(1/2^100)) := by ring
      _ ≤ _ := by gcongr
  have n' : |X|^3/2^63 = |X|^3*(1/2^64) + |X|^3*(1/2^64) := by norm_num; ring
  rw [e, abs_le, n']
  constructor <;> linarith [b.1, b.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2,
    t11.1, t11.2, t12.1, t12.2, t13.1, t13.2, t14.1, t14.2]

/-- **An input that the sweep of a patch clears.** -/
theorem patch_nearest {r : Patch} {s : ℤ} {j : ℕ} {X W e2 : ℝ} {y : BitVec 32} (h : |X| ≤ 1/4)
    (hX : X*2^r.g = s) (ok : r.sound = true) (hd : r.d ≤ 14) (swept : r.swept = true) (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) (hj : j ≤ 1) (K0 : -125 ≤ r.K)
    (r1 : 2^r.K*(1 - 1/2^27) ≤ mixAt r.mix X) (r2 : mixAt r.mix X ≤ 2^r.K*(2*(1 + 1/2^27) + 1/2^40))
    (hW : |W - mixAt r.mix X| ≤ e2)
    (room : (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X|^3/2^63) + e2 < r.rel*(2^24/2^r.g)^r.d/2^50)
    (small : e2 ≤ 2^r.K/2^28) (N : Nearest (W/2^j) y) : Nearest (mixAt r.mix X/2^j) y := by
  have G0 : (0:ℝ) < 2^r.g := by positivity
  have len : inverse.length = 15 := rfl
  have val : ((Poly.eval (r.mix.series r.g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) =
      macl r.mix X 0 inverse/2^100 := by
    have h := series_real (m := r.mix) hX inverse 0
    rw [len, show r.g*15 = 14*r.g + r.g by ring, pow_add] at h
    have h : ((Poly.eval (r.mix.series r.g 0 inverse) s : ℤ) : ℝ) = 2^(14*r.g)*macl r.mix X 0 inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h]; ring
    rw [h, pow_add]; field_simp
  have near : |((Poly.eval (r.mix.series r.g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) - mixAt r.mix X| ≤
      (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X|^3/2^63) := by
    rw [val, macl_split]
    have p := macl_near h
    have q := macl_near (X := -X) (by rwa [abs_neg])
    rw [abs_neg] at q
    unfold mixAt
    generalize macl ⟨1, 0, 0⟩ X 0 inverse/2^100 = u at *
    generalize macl ⟨1, 0, 0⟩ (-X) 0 inverse/2^100 = v at *
    rw [show r.mix.a*u + r.mix.b*v + r.mix.c - (r.mix.a*exp X + r.mix.b*exp (-X) + r.mix.c) =
      r.mix.a*(u - exp X) + r.mix.b*(v - exp (-X)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    gcongr
  have ht : 0 ≤ 76 + 14*(r.g:ℤ) + r.K := by
    have := of_decide_eq_true ok; omega
  refine transfer (D := r.rel*(2^24/2^r.g)^r.d/2^50) hj K0 r1 r2 near hW (fun z hz => ?_) room small N
  have f := (Nat.cast_le (α := ℝ)).mpr (Patch.clear ok swept lo hi soft hz)
  rw [Nat.cast_natAbs, Int.cast_abs] at f
  have h1 : (2:ℝ)^(76 + 14*(r.g:ℤ) + r.K).toNat = 2^(76 + 14*r.g)*2^r.K :=
    split_power (by push_cast; ring) ht
  have h4 : (((2:ℤ)^(76 + 14*(r.g:ℤ) + r.K).toNat : ℤ) : ℝ) = 2^(76 + 14*r.g)*2^r.K := by
    rw [Int.cast_pow, Int.cast_ofNat, h1]
  have h5 : ((r.rel*2^(50 + 24*r.d + (14-r.d)*r.g) : ℕ) : ℝ) = r.rel*(2^24/2^r.g)^r.d/2^50*2^(100 + 14*r.g) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd
    rw [show 14 - r.d = a by omega, show 100 + 14*r.g = 100 + (r.d*r.g + a*r.g) by rw [ha]; ring]
    push_cast
    rw [div_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_add, pow_add, mul_comm r.g r.d]
    field_simp
  rw [Int.cast_sub, Int.cast_mul, h4, h5] at f
  have S : (0:ℝ) < 2^(100 + 14*r.g) := by positivity
  have e (P : ℝ) : P/2^(100 + 14*r.g) - z*(2^r.K/2^24) = (P - z*(2^(76 + 14*r.g)*2^r.K))/2^(100 + 14*r.g) := by
    rw [show 100 + 14*r.g = 24 + (76 + 14*r.g) by ring, pow_add 2 24]; field_simp
  rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
  exact f

/-! Single points. -/

theorem point_term {g : ℕ} {s c : ℤ} {X : ℝ} (hg : g ≤ 60) (hX : X*2^g = s) (h : |X| ≤ 128)
    (cell : inCell (offset (2^100) g s c) = true) (c1 : -256 ≤ c/32) :
    |((Exp.precise (2^100) g s c*((2^(256 + c/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) - exp X*(3628800*2^1956)| ≤
      3628800*2^1615*(2^256*2^(c/32)) := by
  have scale : |X - s*(2^100*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
    have : X - s*(2^100*2^(60-g) : ℕ)/2^160 = 0 := by
      rw [← hX, show (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
      push_cast; field_simp; ring
    rw [this, abs_zero]; positivity
  have p := (point_near h scale cell).2.2
  have h1 : (((2^(256 + c/32).toNat : ℕ) : ℤ) : ℝ) = 2^256*2^(c/32) := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^1956 = 2^1700*2^256 := by rw [← pow_add]
  have h3 : (2:ℝ)^1615*2^85 = 2^1700 := by rw [← pow_add]
  rw [Int.cast_mul, h1, exp_split c X, h2]
  generalize ((Exp.precise (2^100) g s c : ℤ) : ℝ) = P at *
  generalize fraction c X = f at *
  have Q0 : (0:ℝ) < 2^256*2^(c/32) := by positivity
  have e (A B Q : ℝ) (hA : 0 < A) (hB : 0 < B) (hQ : 0 < Q) : |P*(B*Q) - Q*f*(3628800*(A*B))| =
      |P/(3628800*A) - f| * (3628800*A*(B*Q)) := by
    rw [show P*(B*Q) - Q*f*(3628800*(A*B)) = (P/(3628800*A) - f)*(3628800*A*(B*Q)) by field_simp, abs_mul,
      abs_of_pos (show 0 < 3628800*A*(B*Q) by positivity)]
  rewrite [e _ _ _ (by positivity) (by positivity) (by positivity)]
  calc |P/(3628800*2^1700) - f| * (3628800*2^1700*(2^256*2^(c/32))) ≤
        1/2^85*(3628800*2^1700*(2^256*2^(c/32))) := by
        gcongr; exact p.trans (by norm_num)
    _ = 1/2^85*(3628800*(2^1615*2^85)*(2^256*2^(c/32))) := by rw [h3]
    _ = _ := by field_simp

set_option exponentiation.threshold 2000 in
theorem slack_real (m : Mix) {c : ℤ} (c1 : -256 ≤ c/32) (c2 : c/32 ≤ 255) : ((m.slack c : ℤ) : ℝ) =
    |(m.a:ℝ)| * (3628800*2^1615*(2^256*2^(c/32))) + |(m.b:ℝ)| * (3628800*2^1615*(2^256*2^((-c-1)/32))) := by
  have h1 : (2:ℝ)^(256 + c/32).toNat = 2^256*2^(c/32) := split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^(256 + (-c-1)/32).toNat = 2^256*2^((-c-1)/32) := split_power (by push_cast; ring) (by omega)
  unfold Mix.slack
  rw [Int.cast_mul, units_real, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, h1, h2, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  ring

/-- The kernel's value of a mix, within its slack. -/
theorem mix_point {m : Mix} {g : ℕ} {s c : ℤ} {X : ℝ} (hg : g ≤ 60) (hX : X*2^g = s) (h : |X| ≤ 128)
    (cell : inCell (offset (2^100) g s c) = true) (c1 : -256 ≤ c/32) (c2 : c/32 ≤ 255) :
    |((m.precise g s c : ℤ) : ℝ) - mixAt m X*(3628800*2^1956)| ≤ ((m.slack c : ℤ) : ℝ) := by
  have p := point_term hg hX h cell c1
  have q := point_term (X := -X) (s := -s) (c := -c-1) hg (by rw [neg_mul, hX, Int.cast_neg]) (le_of_eq_of_le (abs_neg X) h)
    (by
      have e : offset (2^100) g (-s) (-c-1) = -offset (2^100) g s c := by unfold offset; ring
      unfold inCell at *
      rwa [e, Int.natAbs_neg]) (by omega)
  rw [slack_real m c1 c2]
  unfold Mix.precise mixAt
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul m.b, Int.cast_mul m.c, units_real]
  generalize ((Exp.precise (2^100) g s c*((2^(256 + c/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) = u at *
  generalize ((Exp.precise (2^100) g (-s) (-c-1)*((2^(256 + (-c-1)/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) = v at *
  generalize (3628800:ℝ)*2^1956 = U at *
  rw [show m.a*u + m.b*v + m.c*U - (m.a*exp X + m.b*exp (-X) + m.c)*U =
    m.a*(u - exp X*U) + m.b*(v - exp (-X)*U) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

/-- **A single input**: the exact value lies between the midpoints next to `y`. -/
theorem nearest_of_between {m : Mix} {den g : ℕ} {s : ℤ} {X : ℝ} {y : BitVec 32} (hd : 0 < den)
    (hX : X*2^g = s) (h : |X| ≤ 128) (ok : between m den g s y.toNat = true) :
    Nearest (mixAt m X/den) y := by
  unfold between at ok
  extract_lets c P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hg, cell⟩, c1⟩, c2⟩, pos⟩, top⟩, lo⟩, hi⟩ := ok
  have near := abs_le.mp (mix_point (m := m) hg hX h cell c1 c2)
  change -((d:ℤ):ℝ) ≤ (P:ℝ) - _ ∧ (P:ℝ) - _ ≤ (d:ℝ) at near
  have lo := (Int.cast_lt (R := ℝ)).mpr lo
  have hi := (Int.cast_lt (R := ℝ)).mpr hi
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, units_real, Int.cast_natCast, Int.cast_natCast] at lo hi
  have D0 : (0:ℝ) < den := by exact_mod_cast hd
  have e (i : ℕ) : (mid i : ℝ)*(den*(3628800*2^1806)) = cut i*den*(3628800*2^1956) := by
    unfold cut
    rw [show (2:ℝ)^1956 = 2^1806*2^150 by rw [← pow_add]]; field_simp
  rw [e] at lo hi
  have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
  generalize (3628800:ℝ)*2^1956 = U at *
  refine nearest_between top pos ?_ ?_
  · rw [lt_div_iff₀ D0]; exact lt_of_mul_lt_mul_right (by linarith [near.2]) U0.le
  · rw [div_lt_iff₀ D0]; exact lt_of_mul_lt_mul_right (by linarith [near.1]) U0.le

set_option exponentiation.threshold 2000 in
theorem sits_real {m : Mix} {g : ℕ} {s K : ℤ} {X : ℝ} (hX : X*2^g = s) (h : |X| ≤ 128)
    (ok : m.sits g s K = true) : -125 ≤ K ∧ 2^K*(1 - 1/2^28) ≤ mixAt m X ∧ mixAt m X ≤ 2^K*(2*(1 + 1/2^28)) := by
  unfold Mix.sits at ok
  extract_lets c P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hg, cell⟩, c1⟩, c2⟩, hK⟩, lo⟩, hi⟩ := ok
  have near := abs_le.mp (mix_point (m := m) hg hX h cell c1 c2)
  change -((d:ℤ):ℝ) ≤ (P:ℝ) - _ ∧ (P:ℝ) - _ ≤ (d:ℝ) at near
  have lo := (Int.cast_le (R := ℝ)).mpr lo
  have hi := (Int.cast_le (R := ℝ)).mpr hi
  have h1 : (2:ℝ)^(1928+K).toNat = 2^1928*2^K := split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^(1929+K).toNat = 2^1929*2^K := split_power (by push_cast; ring) (by omega)
  rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast, h1] at lo
  rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast, h2] at hi
  have a : (3628800:ℝ)*(2^1928*2^K)*((2^28-1 : ℕ) : ℝ) = 2^K*(1 - 1/2^28)*(3628800*2^1956) := by
    rw [show (2:ℝ)^1956 = 2^1928*2^28 by rw [← pow_add]]; push_cast; ring
  have b : (3628800:ℝ)*(2^1929*2^K)*((2^28+1 : ℕ) : ℝ) = 2^K*(2*(1 + 1/2^28))*(3628800*2^1956) := by
    rw [show (2:ℝ)^1956 = 2^1928*2^28 by rw [← pow_add], show (2:ℝ)^1929 = 2^1928*2 by rw [← pow_succ]]
    push_cast; ring
  rw [a] at lo
  rw [b] at hi
  have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
  generalize (3628800:ℝ)*2^1956 = U at *
  exact ⟨hK, le_of_mul_le_mul_right (by linarith [near.2]) U0, le_of_mul_le_mul_right (by linarith [near.1]) U0⟩

/-- The mix is monotone between `A` and `B`. -/
def Straight (m : Mix) (A B : ℝ) : Prop :=
  (∀ u v, A ≤ u → u ≤ v → v ≤ B → mixAt m u ≤ mixAt m v) ∨
  (∀ u v, A ≤ u → u ≤ v → v ≤ B → mixAt m v ≤ mixAt m u)

/-- A range whose ends lie in a binade. -/
theorem range_of_ends {m : Mix} {g : ℕ} {lo hi s K : ℤ} {X : ℝ} (hX : X*2^g = s) (h1 : lo ≤ s)
    (h2 : s < hi) (a : m.sits g lo K = true) (b : m.sits g (hi-1) K = true)
    (la : |(lo:ℝ)/2^g| ≤ 128) (lb : |((hi-1 : ℤ) : ℝ)/2^g| ≤ 128)
    (mono : Straight m ((lo:ℝ)/2^g) (((hi-1 : ℤ) : ℝ)/2^g)) : -125 ≤ K ∧
      2^K*(1 - 1/2^27) ≤ mixAt m X ∧ mixAt m X ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by
  have G0 : (0:ℝ) < 2^g := by positivity
  obtain ⟨hK, a1, a2⟩ := sits_real (by field_simp) la a
  obtain ⟨-, b1, b2⟩ := sits_real (by field_simp) lb b
  have x1 : (lo:ℝ)/2^g ≤ X := by rw [div_le_iff₀ G0, hX]; exact_mod_cast h1
  have x2 : X ≤ ((hi-1 : ℤ) : ℝ)/2^g := by rw [le_div_iff₀ G0, hX]; exact_mod_cast (by omega : s ≤ hi-1)
  have K1 : (0:ℝ) < 2^K := by positivity
  have n1 : (2:ℝ)^K*(1 - 1/2^27) ≤ 2^K*(1 - 1/2^28) := by gcongr <;> norm_num
  have n2 : (2:ℝ)^K*(2*(1 + 1/2^28)) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by gcongr 2^K*?_; norm_num
  refine ⟨hK, ?_⟩
  rcases mono with mono | mono
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith

/-! The word of a sum. -/

theorem nearest_code {S p q : ℕ} {y : BitVec 32} (h : y.toNat = round F (2^q) (S*2^p)) :
    Nearest ((S:ℝ)/2^149*(2^p/2^q)) y := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [h, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  · rw [round_cut (g := 0) h hi]
    have T : (0:ℝ) < 2^200*2^q := by positivity
    have a : cut i = ((mid i*2^(q+50+8*0) : ℕ) : ℝ)/(2^200*2^q) := by
      unfold cut; push_cast
      rw [show q+50+8*0 = q+50 by omega, pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
      field_simp
    have b : (S:ℝ)/2^149*(2^p/2^q) = ((S*2^(51+8*0)*2^p : ℕ) : ℝ)/(2^200*2^q) := by
      push_cast
      rw [show (2:ℝ)^200 = 2^149*2251799813685248 by norm_num]
      field_simp
    rw [a, b, div_lt_div_iff_of_pos_right T, div_left_inj₀ T.ne', Nat.cast_lt, Nat.cast_inj]

/-- A rounded sum of either sign. -/
theorem rounds_code {S : ℤ} {p q : ℕ} {y : BitVec 32} (ne : S ≠ 0)
    (h : y.toNat = round F (2^q) (S.natAbs*2^p) + (if S < 0 then 2^31 else 0)) :
    Rounds ((S:ℝ)/2^149*(2^p/2^q)) y := by
  have P : (0:ℝ) < 2^p/2^q := by positivity
  have T : (0:ℝ) < 2^149 := by positivity
  have c : ((S.natAbs : ℕ) : ℝ) = |(S:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have top : round F (2^q) (S.natAbs*2^p) ≤ 0x7f800000 := by
    rw [← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  rcases lt_or_gt_of_ne ne with s | s
  · have s' : (S:ℝ) < 0 := by exact_mod_cast s
    rw [ite_eq_left s] at h
    right
    refine ⟨by have := div_neg_of_neg_of_pos s' T; exact mul_neg_of_neg_of_pos this P, by omega, ?_⟩
    have N := nearest_code (y := y &&& 0x7fffffff#32) (S := S.natAbs) (p := p) (q := q) (by
      rw [mag_eq]; omega)
    rwa [c, abs_of_neg s', neg_div, neg_mul] at N
  · have s' : (0:ℝ) < S := by exact_mod_cast s
    rw [ite_eq_right (by omega), Nat.add_zero] at h
    left
    refine ⟨by positivity, ?_⟩
    have N := nearest_code h
    rwa [c, abs_of_pos s'] at N

/-- The exact value `F` in place of the computed one. -/
theorem rounds_map {V F : ℝ} {y : BitVec 32} (h : Rounds V y) (same : (0 < V ∧ 0 < F) ∨ (V < 0 ∧ F < 0))
    (t : ∀ w, Nearest |V| w → Nearest |F| w) : Rounds F y := by
  rcases same with ⟨a, b⟩ | ⟨a, b⟩
  · rcases h with h | h
    · left; have := t y; rw [abs_of_pos a, abs_of_pos b] at this; exact ⟨b, this h.2⟩
    · linarith [h.1]
  · rcases h with h | h
    · linarith [h.1]
    · right; have := t (y &&& 0x7fffffff#32); rw [abs_of_neg a, abs_of_neg b] at this
      exact ⟨b, h.2.1, this h.2.2⟩

/-! The sizes of `e^x - 1`. -/

theorem mix_pos (X : ℝ) : mixAt (mixOf false) X = exp X - 1 := by
  unfold mixAt mixOf; simp only [Bool.cond_false]; push_cast; ring
theorem mix_neg (X : ℝ) : mixAt (mixOf true) X = 1 - exp X := by
  unfold mixAt mixOf; simp only [Bool.cond_true]; push_cast; ring

theorem straight (neg : Bool) (A B : ℝ) : Straight (mixOf neg) A B := by
  cases neg
  · left; intro u v _ h _; rw [mix_pos, mix_pos]; linarith [exp_le_exp.mpr h]
  · right; intro u v _ h _; rw [mix_neg, mix_neg]; linarith [exp_le_exp.mpr h]

theorem exp_below {X : ℝ} (h : X < 0) : exp X < 1 := by
  have := exp_lt_exp.mpr h; rwa [exp_zero] at this

theorem below_quarter {X : ℝ} (away : 1/4 ≤ -X) : exp X ≤ 0.8 := by
  have a := add_one_le_exp (-X)
  have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
  have p := exp_pos X
  by_contra m
  have m := mul_lt_mul_of_pos_right (not_le.mp m) (exp_pos (-X))
  rw [b] at m
  linarith

theorem above_line (X : ℝ) : X ≤ exp X - 1 := by linarith [add_one_le_exp X]

theorem below_line {X : ℝ} (h : X < 0) (h1 : -1 ≤ X) : -X/2 ≤ 1 - exp X := by
  have a := add_one_le_exp (-X)
  have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
  have p := exp_pos X
  have c : exp X*(1 - X) ≤ 1 := by rw [← b]; gcongr; linarith
  by_contra n
  have n : 1 + X/2 < exp X := by linarith
  have : (1 + X/2)*(1 - X) < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right n (by linarith)) c
  nlinarith

/-- A computed value `V` near `e^X - 1`, with the sign and the size of the exact one. -/
theorem settle {X V e2 : ℝ} {y : BitVec 32} {neg : Bool} (sign : neg = decide (X < 0)) (ne : X ≠ 0)
    (N : Rounds V y) (near : |V - (exp X - 1)| ≤ e2) (small : e2 < |exp X - 1|)
    (step : ∀ w : BitVec 32, ∀ W : ℝ, |W - mixAt (mixOf neg) X| ≤ e2 → Nearest W w →
      Nearest (mixAt (mixOf neg) X) w) : Rounds (exp X - 1) y := by
  have a := abs_le.mp near
  rcases lt_or_gt_of_ne ne with n | p
  · rw [decide_eq_true n] at sign
    subst sign
    have f : exp X - 1 < 0 := by linarith [exp_below n]
    rw [abs_of_neg f] at small
    have v : V < 0 := by linarith [a.2]
    refine rounds_map N (.inr ⟨v, f⟩) fun w h => ?_
    rw [abs_of_neg v] at h
    have := step w (-V) (by rw [mix_neg, show -V - (1 - exp X) = -(V - (exp X - 1)) by ring, abs_neg]; exact near) h
    rw [abs_of_neg f, neg_sub]; rwa [mix_neg] at this
  · rw [decide_eq_false (not_lt.mpr p.le)] at sign
    subst sign
    have f : 0 < exp X - 1 := by linarith [above_line X]
    rw [abs_of_pos f] at small
    have v : 0 < V := by linarith [a.1]
    refine rounds_map N (.inl ⟨v, f⟩) fun w h => ?_
    rw [abs_of_pos v] at h
    have := step w V (by rw [mix_pos]; exact near) h
    rw [abs_of_pos f]; rwa [mix_pos] at this

/-- **A single input**: the exact value lies between the midpoints next to the result `y`, which has
the sign of the input. -/
theorem settle_signed {X : ℝ} {g : ℕ} {s : ℤ} {y : BitVec 32} {neg : Bool} (hX : X*2^g = s) (h : |X| ≤ 128)
    (sign : neg = decide (X < 0)) (ne : X ≠ 0) (sy : 2^31 ≤ y.toNat ↔ X < 0)
    (ok : between (mixOf neg) 1 g s (y.toNat % 2^31) = true) : Rounds (exp X - 1) y := by
  have b := nearest_of_between (den := 1) (y := y &&& 0x7fffffff#32) one_pos hX h (by rw [mag_eq]; exact ok)
  rw [Nat.cast_one, div_one] at b
  rcases lt_or_gt_of_ne ne with n | p
  · rw [decide_eq_true n] at sign
    subst sign
    right; refine ⟨by linarith [exp_below n], sy.mpr n, ?_⟩; rw [neg_sub]; rwa [mix_neg] at b
  · rw [decide_eq_false (not_lt.mpr p.le)] at sign
    subst sign
    left; refine ⟨by linarith [above_line X], ?_⟩
    have e : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq; rw [mag_eq]
      have : ¬ 2^31 ≤ y.toNat := fun h => absurd (sy.mp h) (not_lt.mpr p.le)
      omega
    rwa [mix_pos, e] at b

/-- A skipped input: the computed value gives the sign. -/
theorem settle_point {X V : ℝ} {g : ℕ} {s : ℤ} {y : BitVec 32} {neg : Bool} (hX : X*2^g = s) (h : |X| ≤ 128)
    (sign : neg = decide (X < 0)) (ne : X ≠ 0) (N : Rounds V y) (same : |V - (exp X - 1)| < |exp X - 1|)
    (ok : between (mixOf neg) 1 g s (y.toNat % 2^31) = true) : Rounds (exp X - 1) y := by
  refine settle_signed hX h sign ne ?_ ok
  have a := abs_lt.mp same
  rcases lt_or_gt_of_ne ne with n | p
  · rw [abs_of_neg (by linarith [exp_below n])] at a
    rcases N with N | N
    · linarith [N.1, a.2]
    · exact ⟨fun _ => n, fun _ => N.2.1⟩
  · rw [abs_of_pos (by linarith [above_line X])] at a
    rcases N with N | N
    · exact ⟨fun h => by have := N.2.1; omega, fun h => by linarith⟩
    · linarith [N.1, a.1]

/-! The computed value for `|x| ≤ 1/4`. -/

theorem tail_series {X : ℝ} (h : |X| ≤ 1/4) :
    |X + X*X*poly coeffs X - (exp X - 1)| ≤ X^2*(|X|^9*(2.734/10^8) + 1/2^90) := by
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 11 by norm_num)
  have t : |X|^11*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ) ≤ X^2*(|X|^9*(2.734/10^8)) := by
    rw [← sq_abs X]
    calc _ = |X|^2*(|X|^9*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity))
        (by positivity)
  have b := abs_le.mp (b.trans t)
  have pw (i : ℕ) : |X^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have X2 : 0 ≤ X^2 := by positivity
  have term {a b : ℝ} (i : ℕ) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*X^2) ≤ (a - b)*X^i*X^2 ∧ (a - b)*X^i*X^2 ≤ 1/2^100*X^2 := by
    rw [← abs_le, abs_mul, abs_of_nonneg X2, abs_mul]
    calc |a - b| * |X^i| * X^2 ≤ 1/2^100*1*X^2 := by gcongr; exact pw i
      _ = _ := by ring
  have t0 := term 0 (a := 633825300114114700748351602688/2^100) (b := 1/2) (by norm_num [abs_le])
  have t1 := term 1 (a := 211275100038038233582783867563/2^100) (b := 1/6) (by norm_num [abs_le])
  have t2 := term 2 (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t3 := term 3 (a := 10563755001901911679139193378/2^100) (b := 1/120) (by norm_num [abs_le])
  have t4 := term 4 (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t5 := term 5 (a := 251517976235759801884266509/2^100) (b := 1/5040) (by norm_num [abs_le])
  have t6 := term 6 (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t7 := term 7 (a := 3493305225496663915059257/2^100) (b := 1/362880) (by norm_num [abs_le])
  have t8 := term 8 (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have e : X + X*X*poly coeffs X = ∑ m ∈ Finset.range 11, X^m/(m.factorial : ℝ) - 1 + (
      (633825300114114700748351602688/2^100 - 1/2)*X^0*X^2 +
      (211275100038038233582783867563/2^100 - 1/6)*X^1*X^2 +
      (52818775009509558395695966891/2^100 - 1/24)*X^2*X^2 +
      (10563755001901911679139193378/2^100 - 1/120)*X^3*X^2 +
      (1760625833650318613189865563/2^100 - 1/720)*X^4*X^2 +
      (251517976235759801884266509/2^100 - 1/5040)*X^5*X^2 +
      (31439747029469975235533314/2^100 - 1/40320)*X^6*X^2 +
      (3493305225496663915059257/2^100 - 1/362880)*X^7*X^2 +
      (349330522549666391505926/2^100 - 1/3628800)*X^8*X^2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, coeffs, inverse, List.drop, List.take, poly]
    push_cast; ring
  have n : 9*(1/2^100*X^2) ≤ X^2*(1/2^90) := by
    calc _ = X^2*(9*(1/2^100)) := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [e, abs_le, mul_add]
  constructor <;> linarith [b.1, b.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2,
    t8.1, t8.2]

theorem near_value {x : W} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs) (hi : (val x).natAbs ≤ 2^147) :
    ∃ V : ℝ, Rounds V (near x) ∧ |V - (exp (real x) - 1)| ≤
      real x^2*((7.3 + if (val x).natAbs ≤ 2^146 then 49/16 else 62/16)/2^48 + |real x|^9*(2.734/10^8) + 1/2^90) := by
  obtain ⟨S, ne, code, top, near⟩ := near_sum fx lo hi
  have hX : |real x| ≤ 1/4 := by
    have := real_bound (w := x) (e := 0) (hi.trans (by norm_num))
    have c : |(val x : ℝ)| ≤ 2^147 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hi
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    calc _ ≤ (2:ℝ)^147 := c
      _ = _ := by norm_num
  refine ⟨(S:ℝ)/2^149*(2^0/2^0), rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact code), ?_⟩
  have n := cast_within near
  push_cast at n
  rw [real_rv, poly_cast, real_rv] at n
  have T : ((tailError x : ℚ) : ℝ) = if (val x).natAbs ≤ 2^146 then 49/16 else 62/16 := by
    unfold tailError; split <;> push_cast <;> rfl
  rw [T] at n
  generalize (if (val x).natAbs ≤ 2^146 then (49/16:ℝ) else 62/16) = t at *
  have s := tail_series hX
  have a := abs_le.mp n
  have b := abs_le.mp s
  rw [pow_zero, div_one, mul_one]
  have e : real x^2*((7.3 + t)/2^48 + |real x|^9*(2.734/10^8) + 1/2^90) =
      (73/10 + t)/2^48*(real x*real x) + real x^2*(|real x|^9*(2.734/10^8) + 1/2^90) := by ring
  rw [e, abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! The computed value elsewhere. -/

theorem pair_ratio {h l : W} (p : Exp.Pair h l) : |real l| ≤ |real h|/2^24 := by
  have r := p.ratio
  have c (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), Nat.cast_natAbs, Int.cast_abs]
  rw [c, c, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  have : (2^24*(val l).natAbs : ℝ) ≤ (val h).natAbs := by exact_mod_cast r
  linarith

theorem scale_rounds {t : DF} {k : W} (p : Exp.Pair t.hi t.lo) (lo : 0.1 ≤ |realPair t|)
    (hi : |realPair t| ≤ 2^28) (hk : k.toInt.natAbs ≤ 512) :
    Rounds (realPair t*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 t k) := by
  have S : realPair t = ((val t.hi + val t.lo : ℤ) : ℝ)/2^149 := by
    unfold realPair real; push_cast; ring
  have A : ((val t.hi + val t.lo).natAbs : ℝ) = |realPair t| * 2^149 := by
    rw [S, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), Nat.cast_natAbs, Int.cast_abs]; field_simp
  have b1 : 2^100 ≤ (val t.hi + val t.lo).natAbs := by
    have : ((2^100 : ℕ) : ℝ) ≤ (val t.hi + val t.lo).natAbs := by
      rw [A]
      calc ((2^100 : ℕ) : ℝ) ≤ 0.1*2^149 := by norm_num
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have b2 : (val t.hi + val t.lo).natAbs ≤ 2^200 := by
    have : ((val t.hi + val t.lo).natAbs : ℝ) ≤ ((2^200 : ℕ) : ℝ) := by
      rw [A]
      calc |realPair t| * 2^149 ≤ 2^28*2^149 := by gcongr
        _ ≤ _ := by norm_num
    exact_mod_cast this
  have c := scale_code (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) p b1 b2 (by omega) (by omega) (by omega)
  have r := rounds_code (by intro z; rw [z] at b1; norm_num at b1) c
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  rw [S, e]; exact r

theorem far_value {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (h : (val x).natAbs ≤ 2^(149+e))
    (lo : -17.33 ≤ real x) (away : 1/4 ≤ |real x|) :
    ∃ V : ℝ, Rounds V (far x) ∧
      |V - (exp (real x) - 1)| ≤ ((19.1 + 5*2^e)*exp (real x) + 1.03)/2^48 := by
  have C := computed fx he h
  have q0 : (0:ℝ) ≤ (17 + 5*2^e)/2^48 := by positivity
  have q1 := tiny_error he
  unfold far
  generalize real x = X at *
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have l := ln2_bounds
  have k1 : -26 ≤ k.toInt := by
    by_contra n
    have a : (2:ℝ)^(27:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : (2:ℝ)^(27:ℤ) = exp (27*log 2) := by
      rw [show (27:ℝ)*log 2 = log 2*(27:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num), rpow_natCast]
      norm_cast
    have c := add_one_le_exp (X + 27*log 2)
    have d : exp X*(2:ℝ)^(27:ℤ) ≤ 2.02 := le_trans (by gcongr) high
    rw [b, ← exp_add] at d
    linarith [l.1]
  have Q0 : (0:ℝ) < 2^k.toInt := by positivity
  have R0 : (0:ℝ) < 2^(-k.toInt) := by positivity
  have QR : (2:ℝ)^(-k.toInt)*2^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have back : exp X*(2:ℝ)^(-k.toInt)*2^k.toInt = exp X := by rw [mul_assoc, QR, mul_one]
  have E0 := exp_pos X
  -- `e^X` differs from 1 by a fifth.
  have ends : (X < 0 ∧ exp X ≤ 0.8) ∨ (0 < X ∧ 1.25 ≤ exp X) := by
    rcases lt_or_ge X 0 with n | n
    · rw [abs_of_neg n] at away
      left; refine ⟨n, ?_⟩
      have a := add_one_le_exp (-X)
      have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
      by_contra m
      nlinarith
    · rw [abs_of_nonneg n] at away
      right; exact ⟨by linarith, by linarith [add_one_le_exp X]⟩
  have hl := pair_ratio pair
  have err' := abs_le.mp err
  have w3 : (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)) ≤ 0.0001 := by
    calc _ ≤ 1/2^38*2.02 := mul_le_mul q1 high (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  have whole : realPair v = real v.hi + real v.lo := rfl
  -- The high word is close to the scaled exponential.
  have H0 : 0 < real v.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hl
    have := abs_le.mp hl
    norm_num at this
    linarith [err'.1, this.2]
  rw [abs_of_pos H0] at hl
  have hl := abs_le.mp hl
  have h1 : (1 - 1/2^23)*real v.hi ≤ realPair v := by norm_num at hl; linarith [hl.1]
  have h2 : real v.hi ≤ 1.001*(exp X*(2:ℝ)^(-k.toInt)) := by
    have : (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)) ≤ 0.0001*(exp X*(2:ℝ)^(-k.toInt)) := by
      gcongr; exact q1.trans (by norm_num)
    norm_num at h1; linarith [err'.2]
  have h3 : 0.999*(exp X*(2:ℝ)^(-k.toInt)) ≤ real v.hi := by
    have : (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)) ≤ 0.0001*(exp X*(2:ℝ)^(-k.toInt)) := by
      gcongr; exact q1.trans (by norm_num)
    norm_num at hl; linarith [err'.1, hl.2]
  by_cases kk : k.toInt < 55
  · -- `2^-k` is subtracted.
    have pk : (2:ℝ)^(149 - k.toInt).toNat = 2^149*2^(-k.toInt) := split_power (by push_cast; ring) (by omega)
    obtain ⟨P, hP⟩ : ∃ P : ℚ, P = ((2^(149 - k.toInt).toNat : ℕ) : ℚ)/2^149 := ⟨_, rfl⟩
    have cP : (P:ℝ) = 2^(-k.toInt) := by
      rw [hP]; push_cast; rw [pk]; field_simp
    have P1 : (2:ℝ)^(-k.toInt) ≤ 2^26 := by
      have : (2:ℝ)^(-k.toInt) ≤ 2^(26:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact_mod_cast this
    have gap : (1 + (2:ℝ)^(-k.toInt))/10 ≤ real v.hi - 2^(-k.toInt) ∨
        real v.hi - 2^(-k.toInt) ≤ -((1 + (2:ℝ)^(-k.toInt))/10) := by
      rcases ends with ⟨-, s⟩ | ⟨-, s⟩
      · right
        have : exp X*(2:ℝ)^(-k.toInt) ≤ 0.8*2^(-k.toInt) := by gcongr
        linarith
      · left
        have : 1.25*(2:ℝ)^(-k.toInt) ≤ exp X*2^(-k.toInt) := by gcongr
        linarith
    have rh : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
    have near := shifted_near (P := P) pair k1 kk
      (by have : ((97/100 : ℚ) : ℝ) ≤ (Real32.rv v.hi : ℚ) := by rw [rh]; push_cast; linarith
          exact_mod_cast this)
      (by have : ((Real32.rv v.hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by rw [rh]; push_cast; linarith
          exact_mod_cast this)
      (by rw [hP]; field_simp)
      (by have : (0:ℝ) < P := by rw [cP]; exact R0
          exact_mod_cast this)
      (by have : (P:ℝ) ≤ ((2^26 : ℚ) : ℝ) := by rw [cP]; push_cast; exact P1
          exact_mod_cast this)
      (by
        rcases gap with g | g
        · left
          have : (((1+P)/10 : ℚ) : ℝ) ≤ ((Real32.rv v.hi - P : ℚ) : ℝ) := by push_cast; rw [rh, cP]; exact g
          exact_mod_cast this
        · right
          have : ((Real32.rv v.hi - P : ℚ) : ℝ) ≤ ((-((1+P)/10) : ℚ) : ℝ) := by push_cast; rw [rh, cP]; exact g
          exact_mod_cast this)
    obtain ⟨sp, near⟩ := near
    have near := cast_within near
    push_cast at near
    rw [real_rv, real_rv, real_rv, real_rv, cP] at near
    change |realPair (shifted v k) - (realPair v - 2^(-k.toInt))| ≤ _ at near
    generalize shifted v k = t at *
    have near' := abs_le.mp near
    have room : 102/100/2^48*(2*real v.hi + (2:ℝ)^(-k.toInt)) ≤ 0.0001*(1 + 2^(-k.toInt)) := by
      have : 2*real v.hi + (2:ℝ)^(-k.toInt) ≤ 5*(1 + 2^(-k.toInt)) := by linarith
      calc _ ≤ 102/100/2^48*(5*(1 + (2:ℝ)^(-k.toInt))) := by gcongr
        _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
    refine ⟨_, scale_rounds sp ?_ ?_ small, ?_⟩
    · norm_num at hl
      rcases gap with g | g
      · refine le_trans ?_ (le_abs_self _); linarith [near'.1, hl.1]
      · refine le_trans ?_ (neg_le_abs (realPair t))
        linarith [near'.2, hl.2]
    · norm_num at hl
      rw [abs_le]; constructor <;> linarith [near'.1, near'.2, hl.1, hl.2]
    · have split : realPair t*(2:ℝ)^k.toInt - (exp X - 1) =
          ((realPair t - (realPair v - 2^(-k.toInt))) + (realPair v - exp X*2^(-k.toInt)))*2^k.toInt := by
        linear_combination back - QR
      rw [split, abs_mul, abs_of_pos Q0]
      have hb : real v.hi*(2:ℝ)^k.toInt ≤ 1.001*exp X := by
        calc _ ≤ 1.001*(exp X*(2:ℝ)^(-k.toInt))*2^k.toInt := by gcongr
          _ = _ := by rw [mul_assoc, back]
      calc _ ≤ (102/100/2^48*(2*real v.hi + (2:ℝ)^(-k.toInt)) +
            (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)))*2^k.toInt := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add near err)
        _ = 102/100/2^48*(2*(real v.hi*2^k.toInt) + (2:ℝ)^(-k.toInt)*2^k.toInt) +
            (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt)*2^k.toInt) := by ring
        _ ≤ 102/100/2^48*(2*(1.001*exp X) + 1) + (17 + 5*2^e)/2^48*exp X := by rw [back, QR]; gcongr
        _ = ((17 + 102/100*2*1.001 + 5*2^e)*exp X + 102/100)/2^48 := by ring
        _ ≤ _ := by gcongr <;> norm_num
  · -- The subtraction would change nothing.
    rw [shifted_same (by omega)]
    refine ⟨_, scale_rounds pair ?_ ?_ small, ?_⟩
    · refine le_trans ?_ (le_abs_self _); linarith [err'.1]
    · rw [abs_le]; constructor <;> norm_num <;> linarith [err'.1, err'.2]
    · have one : 1 ≤ 0.01/2^48*exp X := by
        have a : (2:ℝ)^(55:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have b : 0.98*(2:ℝ)^(55:ℤ) ≤ exp X := by
          rw [← back]; gcongr
        calc (1:ℝ) ≤ 0.01/2^48*(0.98*(2:ℝ)^(55:ℤ)) := by norm_num
          _ ≤ _ := by gcongr
      have split : realPair v*(2:ℝ)^k.toInt - (exp X - 1) =
          (realPair v - exp X*2^(-k.toInt))*2^k.toInt + 1 := by linear_combination back
      rw [split]
      calc _ ≤ |(realPair v - exp X*2^(-k.toInt))*2^k.toInt| + |(1:ℝ)| := abs_add_le _ _
        _ = |realPair v - exp X*2^(-k.toInt)| * 2^k.toInt + 1 := by rw [abs_mul, abs_of_pos Q0, abs_one]
        _ ≤ (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt))*2^k.toInt + 0.01/2^48*exp X := by gcongr
        _ = ((17.01 + 5*2^e)*exp X + 0)/2^48 := by rw [mul_assoc _ (exp X*_), back]; ring
        _ ≤ _ := by gcongr <;> norm_num

/-! The branches with a sweep. -/

theorem word_real {x : W} {g : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val x = s*2^(149-g)) : real x*2^g = s := by
  rw [real_shape hg e]; field_simp

theorem sign_word {s : ℤ} {X : ℝ} {g : ℕ} (h : X*2^g = s) : (X < 0 ↔ s < 0) := by
  have G : (0:ℝ) < 2^g := by positivity
  constructor
  · intro n
    have : X*2^g < 0 := mul_neg_of_neg_of_pos n G
    rw [h] at this; exact_mod_cast this
  · intro n
    have : (s:ℝ) < 0 := by exact_mod_cast n
    rw [← h] at this
    by_contra m
    exact absurd (mul_nonneg (not_lt.mp m) G.le) (not_le.mpr this)

/-- Bounds of an input from its scale. -/
theorem scale_bounds {X : ℝ} {g : ℕ} {s : ℤ} (h : X*2^g = s) (s1 : 2^23 ≤ s.natAbs) (s2 : s.natAbs ≤ 2^24) :
    2^23/2^g ≤ |X| ∧ |X| ≤ 2^24/2^g := by
  have G : (0:ℝ) < 2^g := by positivity
  have e : |X| * 2^g = (s.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← h, abs_mul, abs_of_pos G]
  have a : ((2^23 : ℕ) : ℝ) ≤ s.natAbs := by exact_mod_cast s1
  have b : (s.natAbs : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast s2
  rw [← e] at a b
  rw [Nat.cast_pow, Nat.cast_ofNat] at a b
  exact ⟨by rwa [div_le_iff₀ G], by rwa [le_div_iff₀ G]⟩

theorem end_bound {z : ℤ} {g : ℕ} (h : z.natAbs ≤ 2^25) (hg : 18 ≤ g) : |(z:ℝ)/2^g| ≤ 128 := by
  have G : (0:ℝ) < 2^g := by positivity
  have a : |(z:ℝ)| ≤ 2^25 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
  rw [abs_div, abs_of_pos G, div_le_iff₀ G]
  calc _ ≤ (2:ℝ)^25 := a
    _ = 128*2^18 := by norm_num
    _ ≤ _ := by gcongr; norm_num

theorem size_bound {x : W} {g n : ℕ} {s : ℤ} (e : val x = s*2^(149-g)) (s2 : s.natAbs ≤ 2^24)
    (h : 24 + (149-g) ≤ n) : (val x).natAbs ≤ 2^n := by
  rw [e, Int.natAbs_mul, Int.natAbs_pow]
  calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2
    _ = 2^(24 + (149-g)) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

/-- `|x| ≤ 1/4`, from `2^-25` on. -/
theorem near_rounds {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 26 ≤ g) (g2 : g ≤ 48) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24 ∨ (g = 26 ∧ s.natAbs ≤ 2^24)) (e : val x = s*2^(149-g)) (w : wordOf g s = x)
    (hard : x ∉ hardWords) (o : outcome x = near x) : Rounds (exp (real x) - 1) (near x) := by
  have hX := word_real (by omega) e
  have s2' : s.natAbs ≤ 2^24 := by omega
  obtain ⟨Z1, Z2⟩ := scale_bounds hX s1 s2'
  have size : (val x).natAbs = s.natAbs*2^(149-g) := by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^124 ≤ (val x).natAbs := by
    rw [size]
    calc 2^124 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ s1
  have up {n : ℕ} (h : 24 + (149-g) ≤ n) : (val x).natAbs ≤ 2^n := by
    rw [size]
    calc _ ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ s2'
      _ = 2^(24 + (149-g)) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  obtain ⟨V, N, err⟩ := near_value fx lo (up (by omega))
  have ne : real x ≠ 0 := by
    intro z; rw [z, abs_zero] at Z1
    have : (0:ℝ) < 2^23/2^g := by positivity
    linarith
  have sgn := sign_word hX
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  unfold patchFits Patch.ok small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨rd, rrel⟩, rsign⟩, rmix⟩, ⟨⟨ok, -⟩, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have neg : decide (r.hi ≤ 0) = decide (real x < 0) := by
    rw [decide_eq_decide, sgn]; omega
  rw [neg] at rmix
  -- The numbers of the two kinds of patches.
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2^24/2^g := ⟨_, rfl⟩
  rw [← hZ] at Z2
  have Zp : 0 < Z := by rw [hZ]; positivity
  have quarter : Z ≤ 1/4 := by
    rw [hZ, div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have x4 : |real x| ≤ 1/4 := Z2.trans quarter
  have budget : (7.3 + if (val x).natAbs ≤ 2^146 then 49/16 else 62/16 : ℝ)/2^48 + Z^9*(2.734/10^8) + 1/2^90 + 1/2^63 <
      r.rel/2^50 := by
    rw [rrel, rg]
    by_cases c : g = 26
    · rw [ite_eq_left c]
      have t : (if (val x).natAbs ≤ 2^146 then 49/16 else 62/16 : ℝ) ≤ 62/16 := by split <;> norm_num
      have z : Z^9 ≤ (1/4)^9 := by gcongr
      calc _ ≤ (7.3 + 62/16 : ℝ)/2^48 + (1/4)^9*(2.734/10^8) + 1/2^90 + 1/2^63 := by gcongr
        _ < _ := by norm_num
    · rw [ite_eq_right c, ite_eq_left (up (by omega))]
      have z : Z ≤ 1/8 := by
        rw [hZ, div_le_iff₀ (by positivity)]
        calc (2:ℝ)^24 = 1/8*2^27 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      calc _ ≤ (7.3 + 49/16 : ℝ)/2^48 + (1/8)^9*(2.734/10^8) + 1/2^90 + 1/2^63 := by gcongr
        _ < _ := by norm_num
  have rel1 : (r.rel:ℝ)/2^50 ≤ 164/2^50 := by
    rw [rrel]; gcongr; split <;> norm_num
  generalize (if (val x).natAbs ≤ 2^146 then 49/16 else 62/16 : ℝ) = t at *
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (7.3 + t)/2^48 + |real x|^9*(2.734/10^8) + 1/2^90 := ⟨_, rfl⟩
  rw [← hc] at err
  have cZ : c + 1/2^63 < r.rel/2^50 := by
    refine lt_of_le_of_lt ?_ budget
    rw [hc]; gcongr
  have xp : 0 < |real x| := abs_pos.mpr ne
  have sq : real x^2 = |real x|^2 := (sq_abs _).symm
  have c0 : 0 ≤ c := by
    by_contra n
    have : real x^2*c < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp n)
    linarith [abs_nonneg (V - (exp (real x) - 1))]
  -- The exact value is at least half the argument.
  have half : |real x|/2 ≤ |exp (real x) - 1| := by
    rcases lt_or_gt_of_ne ne with n | p
    · have x1 : -1 ≤ real x := by have := (abs_le.mp x4).1; linarith
      rw [abs_of_neg n, abs_of_neg (by linarith [exp_below n]), neg_sub]; exact below_line n x1
    · rw [abs_of_pos p, abs_of_pos (by linarith [above_line (real x)])]; linarith [above_line (real x)]
  have e2 : real x^2*c ≤ |real x|/2^40 := by
    rw [sq]
    have c1 : c ≤ 1/2^40 := by
      have : (164:ℝ)/2^50 ≤ 1/2^40 := by norm_num
      have : (0:ℝ) < 1/2^63 := by positivity
      linarith
    calc |real x|^2*c ≤ (|real x| * 1)*(1/2^40) := by rw [pow_two]; gcongr; linarith
      _ = _ := by ring
  have less : real x^2*c < |exp (real x) - 1| := by
    refine lt_of_le_of_lt e2 (lt_of_lt_of_le ?_ half)
    rw [div_lt_div_iff_of_pos_left xp (by positivity) (by norm_num)]; norm_num
  have x128 : |real x| ≤ 128 := x4.trans (by norm_num)
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := of_pointRange points soft rlo rhi
    rw [rmix, rg] at p
    have b := point_sound w hard p
    rw [o] at b
    exact settle_point hX x128 rfl ne N (lt_of_le_of_lt err less) b
  · refine settle rfl ne N err less fun w' W hW hN => ?_
    rw [← rg] at hX hZ
    obtain ⟨K0, r1, r2⟩ := range_of_ends hX rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
      (by rw [rmix]; exact straight _ _ _)
    have big : |real x|/2 ≤ mixAt r.mix (real x) := by
      rw [rmix]
      rcases lt_or_gt_of_ne ne with n | p
      · rw [decide_eq_true n, mix_neg]; rwa [abs_of_neg (by linarith [exp_below n] : exp (real x) - 1 < 0), neg_sub] at half
      · rw [decide_eq_false (not_lt.mpr p.le), mix_pos]
        rwa [abs_of_pos (by linarith [above_line (real x)] : 0 < exp (real x) - 1)] at half
    rw [← rmix] at hW ⊢
    have K1 : (0:ℝ) < 2^r.K := by positivity
    have := patch_nearest (j := 0) (W := W) x4 hX ok (by omega) swept rlo rhi soft (by norm_num) K0 r1 r2 hW
      (by
        have ab : |(r.mix.a:ℝ)| + |(r.mix.b:ℝ)| = 1 := by
          rw [rmix]; cases decide (real x < 0) <;> simp [mixOf]
        rw [ab, ← hZ, rd, sq, one_mul]
        have x3 : |real x|^3 ≤ |real x|^2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (x4.trans (by norm_num))
        calc |real x|^3/2^63 + |real x|^2*c ≤ |real x|^2/2^63 + |real x|^2*c := by gcongr
          _ = |real x|^2*(c + 1/2^63) := by ring
          _ ≤ Z^2*(c + 1/2^63) := by gcongr
          _ < Z^2*(r.rel/2^50) := by gcongr
          _ = _ := by ring)
      (by
        refine e2.trans ?_
        have : |real x|/2 ≤ 2^r.K*4 := big.trans (r2.trans (by gcongr; norm_num))
        calc |real x|/2^40 = |real x|/2*(1/2^39) := by ring
          _ ≤ 2^r.K*4*(1/2^39) := by gcongr
          _ = 2^r.K*(4*(1/2^39)) := by ring
          _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
          _ = _ := by ring)
      (by rwa [pow_zero, div_one])
    rwa [pow_zero, div_one] at this

/-- The error of the core is small against `e^X - 1`. -/
theorem far_size {X p : ℝ} (away : 1/4 ≤ |X|) (p1 : p ≤ 128) :
    ((19.1 + 5*p)*exp X + 1.03)/2^48 ≤ |exp X - 1|/2^36 := by
  have E0 := exp_pos X
  have a : (19.1 + 5*p)*exp X ≤ 659.1*exp X := by gcongr; linarith
  have b : 659.1*exp X + 1.03 ≤ 4096*|exp X - 1| := by
    rcases lt_or_ge X 0 with n | n
    · rw [abs_of_neg n] at away
      have m := below_quarter away
      rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg n] at away
      have m := above_line X
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 4096*|exp X - 1| * 2^36 := by gcongr; linarith
    _ = _ := by ring

/-- `1/4 < |x| < 32`. -/
theorem far_rounds {x : W} (fx : finite x) {g : ℕ} {s : ℤ} (g1 : 19 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s.natAbs)
    (s2 : s.natAbs < 2^24) (edge : g = 25 → s.natAbs ≠ 2^23) (low : g = 19 → -0x8aa122 ≤ s)
    (e : val x = s*2^(149-g)) (w : wordOf g s = x) (hard : x ∉ hardWords) (o : outcome x = far x) :
    Rounds (exp (real x) - 1) (far x) := by
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX s1 s2.le
  have away : 1/4 ≤ |real x| := by
    refine le_trans ?_ Z1
    rw [le_div_iff₀ (by positivity)]
    calc (1/4:ℝ)*2^g ≤ 1/4*2^25 := by gcongr; norm_num
      _ = _ := by norm_num
  have x32 : |real x| ≤ 32 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 32*2^19 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have ne : real x ≠ 0 := by intro z; rw [z, abs_zero] at away; norm_num at away
  have lo : -17.33 ≤ real x := by
    by_cases c : g = 19
    · have a : ((-0x8aa122 : ℤ) : ℝ) ≤ s := by exact_mod_cast low c
      rw [← hX, c] at a
      norm_num at a ⊢; linarith
    · have : |real x| ≤ 16 := by
        refine Z2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        calc (2:ℝ)^24 = 16*2^20 := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      have := (abs_le.mp this).1
      norm_num; linarith
  obtain ⟨V, N, err⟩ := far_value fx (e := 24-g) (by omega) (size_bound e s2.le (by omega)) lo away
  have p0 : (1:ℝ) ≤ 2^(24-g) := one_le_pow₀ (by norm_num)
  have p1 : (2:ℝ)^(24-g) ≤ 128 := by
    calc _ ≤ (2:ℝ)^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have tiny := far_size (p := 2^(24-g)) away p1
  have sgn := sign_word hX
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span g1 g2 s1 s2 edge low
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits Span.ok small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, rsign⟩, rmix⟩, ⟨ok, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have neg : decide (r.hi ≤ 0) = decide (real x < 0) := by
    rw [decide_eq_decide, sgn]; omega
  rw [neg] at rmix
  have F0 : 0 < |exp (real x) - 1| := by
    rw [abs_pos]
    rcases lt_or_gt_of_ne ne with n | p
    · linarith [exp_below n]
    · linarith [above_line (real x)]
  have less : ((19.1 + 5*2^(24-g))*exp (real x) + 1.03)/2^48 < |exp (real x) - 1| :=
    lt_of_le_of_lt tiny (div_lt_self F0 (by norm_num))
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := of_pointRange points soft rlo rhi
    rw [rmix, rg] at p
    have b := point_sound w hard p
    rw [o] at b
    exact settle_point hX (x32.trans (by norm_num)) rfl ne N (lt_of_le_of_lt err less) b
  · refine settle rfl ne N err less fun w' W hW hN => ?_
    have hX' := hX
    rw [← rg] at hX'
    obtain ⟨K0, m1, m2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
      (by rw [rmix]; exact straight _ _ _)
    have size : |exp (real x) - 1| = mixAt r.mix (real x) := by
      rw [rmix]
      rcases lt_or_gt_of_ne ne with n | p
      · rw [decide_eq_true n, mix_neg, abs_of_neg (by linarith [exp_below n]), neg_sub]
      · rw [decide_eq_false (not_lt.mpr p.le), mix_pos, abs_of_pos (by linarith [above_line (real x)])]
    rw [← rmix] at hW ⊢
    have K1 : (0:ℝ) < 2^r.K := by positivity
    have := span_nearest (j := 0) (W := W) (x32.trans (by norm_num)) ok swept rlo rhi soft
      (by
        unfold Span.step
        rw [← hX, rg, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp)
      (by norm_num) K0 m1 m2 hW
      (by
        have ab : |(r.mix.a:ℝ)| = 1 ∧ (r.mix.b:ℝ) = 0 := by
          rw [rmix]; cases decide (real x < 0) <;> simp [mixOf]
        have c1 : (r.r1:ℝ) = 84 + 21*2^(24-g) := by rw [r1, rg]; push_cast; ring
        have c2 : (r.r2:ℝ) = 5 := by rw [r2]; norm_num
        rw [ab.1, ab.2, abs_zero, c1, c2]
        have E0 := exp_pos (real x)
        have pE := mul_nonneg (show (0:ℝ) ≤ 2^(24-g) by positivity) E0.le
        generalize exp (real x) = E at *
        generalize (2:ℝ)^(24-g) = p at *
        rw [show 0.9/2^48*(1*E + 0*exp (-real x)) + ((19.1 + 5*p)*E + 1.03)/2^48 =
          (80*E + 20*(p*E) + 4.12)/2^50 by norm_num; ring]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        rw [show 0.988*(84 + 21*p)*E = 82.992*E + 20.748*(p*E) by ring]
        linarith)
      (by
        refine tiny.trans ?_
        rw [size]
        calc mixAt r.mix (real x)/2^36 ≤ 2^r.K*4/2^36 := by gcongr; exact m2.trans (by gcongr; norm_num)
          _ = 2^r.K*(4/2^36) := by ring
          _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
          _ = _ := by ring)
      (by rwa [pow_zero, div_one])
    rwa [pow_zero, div_one] at this

set_option exponentiation.threshold 400 in
/-- `x ≥ 32`: the subtraction of 1 is small, and the sweeps of `expf` serve again. -/
theorem big_rounds {x : W} (fx : finite x) {g e : ℕ} {s : ℤ} {r : Exp.Run} (rg : r.g = g) (hg : g ≤ 60)
    (step : r.step = 2^(80-g)) (e6 : 6 ≤ e) (e7 : e ≤ 7) (rel : r.rel = 76 + 21*2^e)
    (ok : r.sound = true) (swept : r.part 0 r.count = true)
    (points : pointRange ⟨1, 0, -1⟩ 1 hardWords fast g r.lo r.hi r.skip 0 r.skip.length = true)
    (lo : r.lo ≤ s) (hi : s < r.hi) (size : (val x).natAbs ≤ 2^(149+e)) (x32 : 32 ≤ real x) (x128 : real x ≤ 128)
    (v : val x = s*2^(149-g)) (w : wordOf g s = x) (hard : x ∉ hardWords) (o : outcome x = far x) :
    Rounds (exp (real x) - 1) (far x) := by
  have hX := word_real hg v
  have ax : |real x| ≤ 128 := by rw [abs_of_nonneg (by linarith)]; exact x128
  have away : 1/4 ≤ |real x| := by rw [abs_of_nonneg (by linarith)]; linarith
  have ne : real x ≠ 0 := by intro z; rw [z] at x32; norm_num at x32
  obtain ⟨V, N, err⟩ := far_value fx e7 size (by norm_num; linarith) away
  have p0 : (64:ℝ) ≤ 2^e := by
    calc (64:ℝ) = 2^6 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) e6
  have p1 : (2:ℝ)^e ≤ 128 := by
    calc _ ≤ (2:ℝ)^7 := pow_le_pow_right₀ (by norm_num) e7
      _ = _ := by norm_num
  have tiny := far_size (p := 2^e) away p1
  have F0 : 0 < |exp (real x) - 1| := by rw [abs_pos]; linarith [above_line (real x)]
  have less : ((19.1 + 5*2^e)*exp (real x) + 1.03)/2^48 < |exp (real x) - 1| :=
    lt_of_le_of_lt tiny (div_lt_self F0 (by norm_num))
  have pos : decide (real x < 0) = false := decide_eq_false (by linarith)
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have b := point_sound w hard (of_pointRange points soft lo hi)
    rw [o] at b
    exact settle_point hX ax pos.symm ne N (lt_of_le_of_lt err less) b
  · refine settle pos.symm ne N err less fun w' W hW hN => ?_
    rw [mix_pos] at hW ⊢
    obtain ⟨c, c1, c2, far⟩ := Exp.Run.clear ok swept lo hi soft
    obtain ⟨inside, hY, near⟩ := cell_at ax
      (by rw [← hX, step, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
          push_cast; field_simp) c1 c2
    obtain ⟨F, up, dn⟩ := cell_near inside hY near
    obtain ⟨-, l2, l3⟩ := lead_near c
    have range := fraction_range inside
    have split := exp_split c (real x)
    have Q0 : (0:ℝ) < 2^(c/32) := by positivity
    -- The exponential is above `2^46`.
    have large : (2:ℝ)^46 ≤ 2^(c/32)*2.1 := by
      have l := ln2_bounds
      have a : (2:ℝ)^46 = exp (46*log 2) := by
        rw [show (46:ℝ)*log 2 = log 2*(46:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num), rpow_natCast]
      calc (2:ℝ)^46 ≤ exp (real x) := by rw [a]; exact exp_le_exp.mpr (by linarith [l.2])
        _ = 2^(c/32)*fraction c (real x) := split
        _ ≤ _ := by gcongr; exact range.2.trans (by norm_num)
    have K0 : -125 ≤ c/32 := by
      by_contra n
      have : (2:ℝ)^(c/32) ≤ 2^(0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_zero] at this
      norm_num at large; linarith
    have gapK : Exp.gapOf (c/32) = 524 := by unfold Exp.gapOf; omega
    rw [gapK, rel] at far
    have sep (z : ℤ) (hz : z % 2 = 1) : (2:ℝ)^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100)*((76 + 21*2^e)/2^50) ≤
        |2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100*
          ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448)) - z*(2^(c/32)/2^24)| := by
      have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
        Int.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at f
      generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
      generalize (entry (2*(c%32).toNat+1) : ℝ) = T at *
      generalize (2:ℝ)^(c/32) = Q at *
      have h1 : (2:ℝ)^524 = 2^398*(2^100*2^26) := by rw [← pow_add, ← pow_add]
      have h2 : (2:ℝ)^448 = 2^398*2^50 := by rw [← pow_add]
      rw [h1] at f
      rw [h2]
      have B0 : (0:ℝ) < 2^398 := by positivity
      generalize (2:ℝ)^398 = B at *
      have a : Q*(T/2^100*(P/(B*2^50))) - z*(Q/2^24) = Q/(2^100*(B*2^50))*(T*P - z*(B*(2^100*2^26))) := by
        field_simp
      rw [a, abs_mul, abs_of_pos (show 0 < Q/(2^100*(B*2^50)) by positivity)]
      calc _ = Q/(2^100*(B*2^50))*(T*((76 + 21*2^e)*B)) := by field_simp
        _ ≤ _ := by gcongr
    have E1 : (1:ℝ) ≤ 2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100) := by
      norm_num at large
      calc (1:ℝ) ≤ 2^(c/32)*1 := by linarith
        _ ≤ _ := by gcongr
    have bits : (2:ℝ)^46*1 ≤ 2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100)*2.1 := by
      calc (2:ℝ)^46*1 ≤ 2^(c/32)*1*2.1 := by linarith
        _ ≤ _ := by gcongr
    have := transfer (j := 0) (K := c/32) (F := exp (real x) - 1) (W := W)
      (e1 := 2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100)*(40/2^50)) (by norm_num) K0
      (by
        rw [split]
        have : (2:ℝ)^(c/32)*(1 - 1/2^28) ≤ 2^(c/32)*fraction c (real x) := by gcongr; exact range.1
        norm_num at this large ⊢; linarith)
      (by
        rw [split]
        have : (2:ℝ)^(c/32)*fraction c (real x) ≤ 2^(c/32)*(2*(1 + 1/2^27)) := by gcongr; exact range.2
        norm_num at this large ⊢; linarith)
      (P := 2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100*
        ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448)))
      (by
        rw [split]
        generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = T at *
        generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^448 = P at *
        generalize fraction c (real x) = V' at *
        generalize (2:ℝ)^(c/32) = Q at *
        rw [show Q*(T*P) - (Q*V' - 1) = -(Q*(V' - T*P)) + 1 by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos Q0, abs_one]
        have a : Q*|V' - T*P| ≤ Q*(T*(1.1*(0.75/2^48))) := by gcongr
        norm_num at a bits ⊢; linarith)
      hW sep
      (by
        rw [split]
        generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = T at *
        generalize fraction c (real x) = V' at *
        generalize (2:ℝ)^(c/32) = Q at *
        have T0 : 0 < T := by linarith
        have M0 : 0 < Q*T := by positivity
        have a : Q*V' ≤ 1.0114*(Q*T) := by
          calc Q*V' ≤ Q*(1.0114*T) := by gcongr
            _ = _ := by ring
        have pM : (0:ℝ) ≤ 2^e := by positivity
        generalize (2:ℝ)^e = p at *
        have b : (19.1 + 5*p)*(Q*V') ≤ (19.1 + 5*p)*(1.0114*(Q*T)) := by gcongr
        have d : 64*(Q*T) ≤ p*(Q*T) := by gcongr
        generalize Q*T = M at *
        rw [show M*(40/2^50) + ((19.1 + 5*p)*(Q*V') + 1.03)/2^48 = (40*M + 4*((19.1 + 5*p)*(Q*V')) + 4.12)/2^50 by
          norm_num; ring, ← mul_div_assoc]
        gcongr
        have f : (19.1 + 5*p)*(1.0114*M) = 19.31774*M + 5.057*(p*M) := by ring
        rw [f] at b
        rw [show M*(76 + 21*p) = 76*M + 21*(p*M) by ring]
        norm_num at bits; linarith)
      (by
        refine tiny.trans ?_
        rw [abs_of_nonneg (by linarith [above_line (real x)]), split]
        calc _ ≤ (2:ℝ)^(c/32)*4/2^36 := by
              gcongr
              have : (2:ℝ)^(c/32)*fraction c (real x) ≤ 2^(c/32)*4 := by
                gcongr; exact range.2.trans (by norm_num)
              linarith
          _ = 2^(c/32)*(4/2^36) := by ring
          _ ≤ 2^(c/32)*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) Q0.le
          _ = _ := by ring)
      (by rwa [pow_zero, div_one])
    rwa [pow_zero, div_one] at this

/-! The branches without the core. -/

/-- Numbers much closer to a word than its unit round to it. -/
theorem rounds_self {y : ℝ} {x : W} (n0 : 0 < x.toNat % 2^31) (fin : x.toNat % 2^31 < 0x7f800000)
    (h : |y - real x| < |real x|/2^25) : Rounds y x := by
  obtain ⟨n, hn⟩ : ∃ n, n = x.toNat % 2^31 := ⟨_, rfl⟩
  rw [← hn] at n0 fin
  have code : |real x| = (value F.n n : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), hn, ← (val_code x).1, Nat.cast_natAbs, Int.cast_abs]
  have T : (0:ℝ) < 2^149 := by positivity
  have steps : value F.n n + 2^24*value F.n (n-1) ≤ 2^24*value F.n n ∧
      value F.n n + 2^24*value F.n n ≤ 2^24*value F.n (n+1) := by
    constructor
    · exact value_steps_low n0
    · exact value_steps_high n
  have s1 : (value F.n n + 2^24*value F.n (n-1) : ℝ) ≤ 2^24*value F.n n := by exact_mod_cast steps.1
  have s2 : (value F.n n + 2^24*value F.n n : ℝ) ≤ 2^24*value F.n (n+1) := by exact_mod_cast steps.2
  have c1 : cut (n-1) ≤ |real x| - |real x|/2^25 := by
    rw [code]; unfold cut mid
    rw [show n-1+1 = n by omega]
    have e1 : ((value F.n (n-1) + value F.n n : ℕ) : ℝ)/2^150 = (value F.n (n-1) + value F.n n)/2/2^149 := by
      push_cast; ring
    have e2 : (value F.n n : ℝ)/2^149 - value F.n n/2^149/2^25 = (value F.n n - value F.n n/2^25)/2^149 := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right T]
    linarith
  have c2 : |real x| + |real x|/2^25 ≤ cut n := by
    rw [code]; unfold cut mid
    have e1 : ((value F.n n + value F.n (n+1) : ℕ) : ℝ)/2^150 = (value F.n n + value F.n (n+1))/2/2^149 := by
      push_cast; ring
    have e2 : (value F.n n : ℝ)/2^149 + value F.n n/2^149/2^25 = (value F.n n + value F.n n/2^25)/2^149 := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right T]
    linarith
  have x0 : 0 < |real x| := by
    by_contra m
    have := abs_nonneg (y - real x)
    have : |real x|/2^25 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp m) (by positivity)
    linarith
  have small : |real x|/2^25 < |real x| := div_lt_self x0 (by norm_num)
  have h' := abs_lt.mp h
  have sg := (val_code x).2
  rcases lt_or_gt_of_ne (abs_pos.mp x0) with neg | pos
  · rw [abs_of_neg neg] at *
    have vx : val x < 0 := by
      have : (val x : ℝ)/2^149 < 0 := neg
      by_contra m
      have m : (0:ℝ) ≤ val x := by exact_mod_cast not_lt.mp m
      exact absurd (div_nonneg m T.le) (not_le.mpr this)
    have big : 2^31 ≤ x.toNat := by by_contra m; have := sg.1 (by omega); omega
    refine .inr ⟨by linarith, big, nearest_between ?_ ?_ ?_ ?_⟩ <;> rw [mag_eq, ← hn]
    · omega
    · exact n0
    · linarith
    · linarith
  · rw [abs_of_pos pos] at *
    have vx : 0 < val x := by
      have : 0 < (val x : ℝ)/2^149 := pos
      by_contra m
      have m : (val x : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp m
      exact absurd (div_nonpos_of_nonpos_of_nonneg m T.le) (not_le.mpr this)
    have low : x.toNat < 2^31 := by by_contra m; have := sg.2 (by omega); omega
    have e : x.toNat = n := by omega
    refine .inl ⟨by linarith, nearest_between ?_ ?_ ?_ ?_⟩ <;> rw [e]
    · omega
    · exact n0
    · linarith
    · linarith

/-- `|x| < 2^-25`: the result is `x`. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x33000000) :
    Rounds (exp (real x) - 1) x := by
  have c := (val_code x).1
  have T : (0:ℝ) < 2^149 := by positivity
  have code : |real x| = ((val x).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
  have up : (val x).natAbs < 2^124 := by
    rw [c, show 2^124 = value F.n 0x33000000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have dn : 0 < (val x).natAbs := by
    rw [c]
    by_contra m
    have : x.toNat % 2^31 ≤ 0 := value_le.mp (by rw [show value F.n 0 = 0 by decide +kernel]; omega)
    omega
  have x1 : |real x| < 1/2^25 := by
    rw [code, div_lt_iff₀ T]
    have : ((val x).natAbs : ℝ) < ((2^124 : ℕ) : ℝ) := by exact_mod_cast up
    refine this.trans_le ?_
    norm_num
  have x0 : 0 < |real x| := by
    rw [code]; have : (0:ℝ) < (val x).natAbs := by exact_mod_cast dn
    positivity
  refine rounds_self (by omega) (by omega) ?_
  rw [show exp (real x) - 1 - real x = exp (real x) - 1 - real x from rfl]
  refine lt_of_le_of_lt (abs_exp_sub_one_sub_id_le (x1.le.trans (by norm_num))) ?_
  rw [← sq_abs, pow_two, div_eq_mul_one_div |real x|]
  gcongr

/-- `x ≤ -17.3287`: the result is -1. -/
theorem low_rounds {x : W} (fx : finite x) (h : 0xc18aa123 ≤ x.toNat) : Rounds (exp (real x) - 1) 0xbf800000#32 := by
  have f := Exp.fields fx
  have lt := x.isLt
  have T : (0:ℝ) < 2^149 := by positivity
  have v : val x ≤ -(0x8aa123*2^130) := by
    have a := (val_code x).1
    have b := (val_code x).2.2 (by omega)
    have : value F.n 0x418aa123 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x418aa123 = 0x8aa123*2^130 by decide +kernel, ← a] at this
    omega
  have X : real x ≤ -(0x8aa123/2^19) := by
    unfold real
    rw [div_le_iff₀ T]
    have : (val x : ℝ) ≤ ((-(0x8aa123*2^130) : ℤ) : ℝ) := by exact_mod_cast v
    refine this.trans (le_of_eq ?_)
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have e : exp (real x) < 1/2^25 := by
    have a : (1:ℝ)/2^25 = exp (-(log 2*(25:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [a]
    refine exp_lt_exp.mpr (lt_of_le_of_lt X ?_)
    have n : 25*(ln2 + 1/2^99) < 0x8aa123/2^19 := by unfold ln2; norm_num
    push_cast; linarith [l.2]
  have p := exp_pos (real x)
  right
  refine ⟨by norm_num at e; linarith, by decide, ?_⟩
  rw [neg_sub, show (0xbf800000#32 &&& 0x7fffffff#32 : W) = 0x3f800000#32 by decide]
  exact nearest_one (by linarith) (by have : (0:ℝ) < 1/2^24 := by positivity
                                      linarith)

/-- `x ≥ 88.7228`: overflow. -/
theorem high_rounds {x : W} (fx : finite x) (h : 0x42b17218 ≤ x.toNat) (h' : x.toNat < 2^31) :
    Rounds (exp (real x) - 1) 0x7f800000#32 := by
  have f := Exp.fields fx
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xb17218*2^132 ≤ val x := by
    have a := (val_code x).1
    have b := (val_code x).2.1 h'
    have : value F.n 0x42b17218 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42b17218 = 0xb17218*2^132 by decide +kernel, ← a] at this
    omega
  have X : (0xb17218/2^17 : ℝ) ≤ real x := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0xb17218*2^132 : ℤ) : ℝ) ≤ (val x : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have n : 128*(ln2 + 1/2^99) + 1/2^23 ≤ 0xb17218/2^17 := by unfold ln2; norm_num
  have e : (2:ℝ)^128*(1 + 1/2^23) ≤ exp (real x) := by
    have a : (2:ℝ)^128 = exp (log 2*(128:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    have b := add_one_le_exp ((1:ℝ)/2^23)
    calc _ ≤ exp (log 2*(128:ℕ))*exp (1/2^23) := by rw [← a]; gcongr; linarith
      _ = exp (log 2*(128:ℕ) + 1/2^23) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [l.2])
  have big : (2:ℝ)^128 ≤ exp (real x) - 1 := by norm_num at e ⊢; linarith
  exact .inl ⟨lt_of_lt_of_le (by positivity) big, nearest_top big⟩

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Rounds (exp (real x) - 1) (as_if_expm1f_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  unfold hardOk at ok
  extract_lets g m neg s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨e, hg⟩, sy⟩, b⟩ := ok
  have hX := word_real hg e
  have m0 : 2^23 ≤ m ∧ m ≤ 2^24 := by omega
  have sm : s.natAbs = m ∧ (s < 0 ↔ neg = true) := by
    cases hn : neg <;> simp only [s, hn, Bool.cond_true, Bool.cond_false] <;> constructor <;>
      first | omega | (simp; omega) | simp
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have ne : real x ≠ 0 := by
    intro z; rw [z, abs_zero] at Z1
    have : (0:ℝ) < 2^23/2^g := by positivity
    linarith
  have sgn := sign_word hX
  have g17 : 17 ≤ g := by
    have all : (hardWords.all fun x => decide (17 ≤ 150 - x.toNat % 2^31 / 2^23)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all x h)
  have x128 : |real x| ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  refine settle_signed hX x128 ?_ ne ?_ b
  · rw [Bool.eq_iff_iff, decide_eq_true_eq (p := real x < 0), sgn]; exact sm.2.symm
  · rw [sgn, sm.2, ← sy, decide_eq_true_eq]

end AsIfReal.Expm1

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Expm1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_expm1f_cr` is correctly rounded.** For every finite input other than a zero, subnormals
included, the result is the binary32 number nearest to `e^x - 1`, ties to even, with the sign of the
exact value and with overflow to infinity. A zero gives itself, with its sign. -/
theorem expm1f_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_expm1f_cr x = x) ∨ Rounds (exp (real x) - 1) (as_if_expm1f_cr x) := by
  have f := Exp.fields fx
  have lt := x.isLt
  by_cases z : x.toNat % 2^31 = 0
  · left; refine ⟨?_, of_zero z⟩
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  by_cases low : 0xc18aa123 ≤ x.toNat
  · rw [of_low low (by omega)]; exact low_rounds fx low
  by_cases high : 0x42b17218 ≤ x.toNat ∧ x.toNat < 2^31
  · rw [of_high high.1 (by omega)]; exact high_rounds fx high.1 high.2
  by_cases tiny : x.toNat % 2^31 < 0x33000000
  · rw [of_tiny z tiny]; exact tiny_rounds z tiny
  by_cases hard : x ∈ hardWords
  · exact hard_rounds hard
  rw [ordinary (by omega) (by omega) hard]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := x) (by omega) (by omega)
  by_cases n : x.toNat % 2^31 ≤ 0x3e800000
  · have o : outcome x = near x := by
      unfold outcome; rw [BitVec.ule, mag_eq, decide_eq_true (by exact n), cond_t]
    rw [o]
    by_cases q : x.toNat % 2^31 = 0x3e800000
    · -- `|x| = 1/4` is the end of a patch.
      have g25 : g = 25 := by omega
      have se : s = 2^23 ∨ s = -2^23 := by omega
      subst g25
      refine near_rounds fx (g := 26) (s := 2*s) (by omega) (by omega) (by omega) (.inr ⟨rfl, by omega⟩)
        (by rw [e]; ring) ?_ hard o
      rw [← w]
      rcases se with se | se <;> rw [se] <;> decide
    · exact near_rounds fx (by omega) (by omega) s1 (.inl s2) e w hard o
  · have o : outcome x = far x := by
      unfold outcome; rw [BitVec.ule, mag_eq, decide_eq_false (by exact n), cond_f]
    rw [o]
    by_cases g19 : 19 ≤ g
    · exact far_rounds fx g19 (by omega) s1 s2 (by omega) (by omega) e w hard o
    have pos : 0 < s := by omega
    have hX := word_real (by omega) e
    obtain ⟨Z1, Z2⟩ := scale_bounds hX s1 s2.le
    have xp : 0 < real x := by
      by_contra m
      have : real x*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) (by positivity)
      rw [hX] at this
      have : s ≤ 0 := by exact_mod_cast this
      omega
    rw [abs_of_pos xp] at Z1 Z2
    rcases (by omega : g = 18 ∨ g = 17) with c | c
    · subst c
      exact big_rounds fx (g := 18) (r := Exp.p5) (e := 6) rfl (by omega) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) (by decide +kernel) Exp.p5_clear p5_points
        (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) (size_bound e s2.le (by omega))
        (by norm_num at Z1 ⊢; linarith) (by norm_num at Z2 ⊢; linarith) e w hard o
    · subst c
      exact big_rounds fx (g := 17) (r := Exp.p6) (e := 7) rfl (by omega) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) (by decide +kernel) Exp.p6_clear p6_points
        (show (8388608:ℤ) ≤ s by omega) (show s < 11629080 by omega) (size_bound e s2.le (by omega))
        (by norm_num at Z1 ⊢; linarith) (by norm_num at Z2 ⊢; linarith) e w hard o

/-- The remaining inputs: `expm1f(+inf) = +inf`, `expm1f(-inf) = -1`, and a NaN gives a NaN. -/
theorem expm1f_special : as_if_expm1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_expm1f_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_expm1f_cr x).toNat % 2^31 := by
  refine ⟨of_high (by decide) (by decide), of_low (by decide) (by decide), fun x h => ?_⟩
  rw [Expm1.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
