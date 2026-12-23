import AsIfReal.TrigammaModel
import AsIfReal.DigammaSeries
import AsIf.MathCore.DigammaCell

/-! The Taylor models of the digamma function hold. -/

namespace AsIfReal.Digamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling
open AsIf.Cell (forceInts_eq)
open AsIfReal.Trigamma (hr horner_near const_near' at_unit)

set_option maxRecDepth 10000

variable {P K : ℕ} {v : ℝ}

/-! ### The logarithm -/

noncomputable def oddsR : ℕ → List ℝ
  | 0 => []
  | n+1 => 1/(2*n+1) :: oddsR n

theorem odds_near (n : ℕ) : List.Forall₂ (fun c r => Near P (Model.const c) v r) (odds (2^P) n) (oddsR n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (const_near' (n := 1) (d := 2*n+1) (by omega) ?_ ?_) ih
    · rw [one_mul]; exact Int.natCast_div _ _
    · push_cast; rfl

theorem hr_odds (x q : ℝ) (n : ℕ) : hr x (oddsR n) q = q*x^n + ∑ j ∈ Finset.range n, x^j/(2*j+1) := by
  induction n generalizing q with
  | zero => simp [oddsR, hr]
  | succ n ih => rw [oddsR, hr, ih, Finset.sum_range_succ]; ring

/-- The series of the area tangent. -/
theorem log_ratio {a b : ℕ} (hb : 0 < b) (h1 : b ≤ a) (h2 : a ≤ 2*b) {Z : ℝ} (hZ : Z = ((a-b : ℕ):ℝ)/((a+b : ℕ):ℝ)) :
    |Real.log ((a:ℝ)/b) - 2*(Z*hr (Z*Z) (oddsR 48) (1/97))| ≤ 1/9^48 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have a1 : (b:ℝ) ≤ a := by exact_mod_cast h1
  have a2 : (a:ℝ) ≤ 2*b := by exact_mod_cast h2
  have s0 : (0:ℝ) < a + b := by linarith
  rw [Nat.cast_sub h1, Nat.cast_add] at hZ
  have Z0 : 0 ≤ Z := by rw [hZ]; exact div_nonneg (by linarith) s0.le
  have Z1 : Z ≤ 1/3 := by rw [hZ, div_le_iff₀ s0]; linarith
  have e : Real.log ((a:ℝ)/b) = Real.log (1+Z) - Real.log (1-Z) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have u : 1 + Z = 2*a/(a+b) := by rw [hZ]; field_simp; ring
    have w : 1 - Z = 2*b/(a+b) := by rw [hZ]; field_simp; ring
    rw [u, w, div_div_div_cancel_right₀ s0.ne', mul_div_mul_left _ _ two_ne_zero]
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := Z) (by rw [abs_of_nonneg Z0]; linarith)
  rw [← e] at h
  have t := (hasSum_nat_add_iff' 49).mpr h
  have g := (hasSum_geometric_of_lt_one (r := (1/9:ℝ)) (by norm_num) (by norm_num)).mul_left (2*(1/3)^99)
  have up := hasSum_le (fun k => ?_) t g
  · have dn := t.nonneg (by intro k; positivity)
    have s : ∑ i ∈ Finset.range 49, (2:ℝ)*(1/(2*i+1))*Z^(2*i+1) = 2*(Z*hr (Z*Z) (oddsR 48) (1/97)) := by
      rw [hr_odds, Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ, pow_mul, pow_two]; ring
    rw [s] at up dn
    rw [abs_of_nonneg dn]
    exact up.trans (by norm_num)
  · have p : Z^(2*(k+49)+1) ≤ (1/3)^(2*(k+49)+1) := pow_le_pow_left₀ Z0 Z1 _
    have q : 1/(2*((k+49 : ℕ):ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ ((k+49 : ℕ):ℝ) := Nat.cast_nonneg _; linarith
    calc 2*(1/(2*((k+49 : ℕ):ℝ)+1))*Z^(2*(k+49)+1) ≤ 2*1*(1/3)^(2*(k+49)+1) := by gcongr
      _ = 2*(1/3)^99*(1/9)^k := by
        rw [show 2*(k+49)+1 = 99 + 2*k by ring, pow_add, pow_mul]; norm_num; ring

theorem const_near0 {y : ℝ} {e : ℕ} (h : |y| * 2^P ≤ e) : Near P ⟨[], e⟩ v y := by
  unfold Near; simp only [ev, _root_.sub_zero]; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^P)]; exact h

theorem ratio_near (hv : |v| ≤ 1) {a b : ℕ} (hb : 0 < b) (h1 : b ≤ a) (h2 : a ≤ 2*b) :
    Near P (ratio (2^P) a b) v (Real.log ((a:ℝ)/b)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ((a-b : ℕ):ℝ)/((a+b : ℕ):ℝ) := ⟨_, rfl⟩
  have z : Near P (Model.const (((a-b : ℕ) : ℤ)*((2^P : ℕ):ℤ)/((a+b : ℕ) : ℤ))) v Z :=
    const_near' (by omega) rfl (by rw [hZ]; push_cast; rfl)
  have p := horner_near (K := 1) hv (z.mul (K := 1) hv z) (odds_near 48)
    (const_near' (v := v) (c := ((2^P/97 : ℕ):ℤ)) (n := 1) (d := 97) (by decide) (by rw [one_mul]; exact Int.natCast_div _ _) rfl)
  have q := z.mul (K := 1) hv p
  have l := log_ratio hb h1 h2 hZ
  norm_num only [Int.cast_one, Nat.cast_ofNat] at q
  have e : Near P ⟨[], 2^P/9^48 + 1⟩ v (Real.log ((a:ℝ)/b) - 2*(Z*hr (Z*Z) (oddsR 48) (1/97))) := by
    refine const_near0 ?_
    have f := floor_le' (2^P) (9^48) (by positivity)
    push_cast at f ⊢
    calc _ ≤ 1/9^48*2^P := mul_le_mul_of_nonneg_right l (by positivity)
      _ = (2:ℝ)^P/9^48 := by ring
      _ ≤ _ := le_trans (le_of_eq (by norm_num)) f
  have := e.axpy 2 q
  unfold ratio
  convert this using 1
  push_cast; ring

/-! ### The integral of a model -/

/-- `∑ cⱼ v^j/(k+j+1)`. -/
noncomputable def prim : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | k, c::l, v => c/(k+1) + v*prim (k+1) l v

theorem prim_deriv (k : ℕ) (l : List ℤ) (v : ℝ) : HasDerivAt (fun t => t^(k+1)*prim k l t) (v^k*ev l v) v := by
  induction l generalizing k with
  | nil => simpa [prim, ev] using hasDerivAt_const v (0:ℝ)
  | cons c l ih =>
    have h := ((hasDerivAt_pow (k+1) v).const_mul ((c:ℝ)/(k+1))).add (ih (k+1))
    have k0 : (k:ℝ)+1 ≠ 0 := by positivity
    convert h using 1
    · funext t; simp only [prim, Pi.add_apply]; ring
    · simp only [ev, Nat.add_sub_cancel]; push_cast; field_simp; ring

theorem integ_ev {H : ℤ} {N : ℕ} (hN : 0 < N) (hv : |v| ≤ 1) (l : List ℤ) (k : ℕ) :
    |(H:ℝ)/N*prim k l v - ev (integ H N k l) v| ≤ l.length := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  induction l generalizing k with
  | nil => simp [prim, integ, ev]
  | cons c l ih =>
    have f := floor_near (c*H) (m := N*(k+1)) (by positivity)
    simp only [prim, integ, ev, List.length_cons]
    have e : (H:ℝ)/N*(c/(k+1) + v*prim (k+1) l v) - (((c*H/((N*(k+1) : ℕ):ℤ) : ℤ):ℝ) + v*ev (integ H N (k+1) l) v) =
        (((c*H : ℤ):ℝ)/((N*(k+1) : ℕ):ℝ) - ((c*H/((N*(k+1) : ℕ):ℤ) : ℤ):ℝ)) +
          v*((H:ℝ)/N*prim (k+1) l v - ev (integ H N (k+1) l) v) := by
      have : (((c*H : ℤ):ℝ)/((N*(k+1) : ℕ):ℝ)) = (H:ℝ)/N*(c/(k+1)) := by push_cast; field_simp
      rw [this]; ring
    have m : |v*((H:ℝ)/N*prim (k+1) l v - ev (integ H N (k+1) l) v)| ≤ 1*l.length := by
      rw [abs_mul]; exact mul_le_mul hv (ih (k+1)) (abs_nonneg _) (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    push_cast at f ⊢; linarith

theorem integ_near {w : Model} {H : ℤ} {N : ℕ} {G g : ℝ → ℝ} (hN : 0 < N) (hw : ∀ t, |t| ≤ 1 → Near P w t (g t))
    (d : ∀ t, |t| ≤ 1 → HasDerivAt G ((H:ℝ)/N*g t) t) (hv : |v| ≤ 1) :
    Near P ⟨0 :: integ H N 0 w.c, w.e*H.natAbs/N + w.c.length + 1⟩ v (G v - G 0) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have na : ((H.natAbs : ℕ) : ℝ) = |(H:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have D (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : HasDerivWithinAt (fun t => G t*2^P - (H:ℝ)/N*(t^(0+1)*prim 0 w.c t))
      ((H:ℝ)/N*g t*2^P - (H:ℝ)/N*(t^0*ev w.c t)) (Set.Icc (-1) 1) t :=
    (((d t (abs_le.mpr ht)).mul_const _).sub ((prim_deriv 0 w.c t).const_mul _)).hasDerivWithinAt
  have B (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : ‖(H:ℝ)/N*g t*2^P - (H:ℝ)/N*(t^0*ev w.c t)‖ ≤ w.e*|(H:ℝ)|/N := by
    have h := hw t (abs_le.mpr ht)
    unfold Near at h
    rw [Real.norm_eq_abs, show (H:ℝ)/N*g t*2^P - (H:ℝ)/N*(t^0*ev w.c t) = (H:ℝ)/N*(g t*2^P - ev w.c t) by ring, abs_mul,
      abs_div, abs_of_pos N0]
    calc |(H:ℝ)|/N * |g t*2^P - ev w.c t| ≤ |(H:ℝ)|/N*w.e := by gcongr
      _ = _ := by ring
  have M := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le D B (convex_Icc (-1) 1) (x := 0) (y := v)
    (by constructor <;> norm_num) (abs_le.mp hv)
  have I := integ_ev (H := H) hN hv w.c 0
  have F := floor_le' (w.e*H.natAbs) N hN
  have C0 : 0 ≤ w.e*|(H:ℝ)|/N := by positivity
  have M := M.trans (mul_le_of_le_one_right C0 (by rwa [_root_.sub_zero, Real.norm_eq_abs]))
  rw [Real.norm_eq_abs] at M
  unfold Near
  simp only [ev]
  have m : |v*((H:ℝ)/N*prim 0 w.c v - ev (integ H N 0 w.c) v)| ≤ 1*w.c.length := by
    rw [abs_mul]; exact mul_le_mul hv I (abs_nonneg _) (by norm_num)
  have e : (G v - G 0)*2^P - (((0:ℤ):ℝ) + v*ev (integ H N 0 w.c) v) =
      ((G v*2^P - (H:ℝ)/N*(v^(0+1)*prim 0 w.c v)) - (G 0*2^P - (H:ℝ)/N*((0:ℝ)^(0+1)*prim 0 w.c 0))) +
        v*((H:ℝ)/N*prim 0 w.c v - ev (integ H N 0 w.c) v) := by push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  push_cast [na] at F ⊢
  linarith

theorem logOf_near (hv : |v| ≤ 1) {L : Model} (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) {N B e : ℕ} {H : ℤ} (hN : 0 < N)
    (hB : 0 < B) (hH : 2*|H| ≤ B) (h1 : N*2^e ≤ B) (h2 : B ≤ 2*(N*2^e)) :
    Near P (logOf (2^P) L N H B e (recip (2^P) K N H B).1) v (Real.log ((B + H*v)/N)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have p0 : (0:ℝ) < 2^e := by positivity
  have r := ratio_near (P := P) hv (Nat.mul_pos hN (Nat.pow_pos (by decide))) h1 h2
  have i := integ_near (P := P) (H := H) (w := (recip (2^P) K N H B).1) (G := fun t => Real.log (B + H*t))
    (g := fun t => (N:ℝ)/(B + H*t)) hN (fun t ht => (recip_near (P := P) (K := K) (N := N) hB hH ht).1) (fun t ht => by
      have pos := line_pos hB hH ht
      have a := (((hasDerivAt_id' t).const_mul (H:ℝ)).const_add (B:ℝ)).log pos.ne'
      convert a using 1
      field_simp) hv
  have := (r.axpy e (hL v hv)).add i
  unfold logOf
  convert this using 1
  have pos := line_pos hB hH hv
  push_cast
  rw [mul_zero, add_zero, Real.log_div pos.ne' N0.ne', Real.log_div B0.ne' (by positivity), Real.log_mul N0.ne' p0.ne',
    Real.log_pow]
  ring

/-! ### The series and the recurrence -/

theorem terms_near : List.Forall₂ (fun c r => Near P (Model.const c) v r) (AsIf.Digamma.terms (2^P))
    [-691/32760, 1/132, -1/240, 1/252, -1/120, 1/12] := by
  unfold AsIf.Digamma.terms
  refine .cons (const_near' (n := -691) (d := 32760) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 132) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 240) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 252) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 120) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 12) (by decide) (by push_cast; ring_nf) (by norm_num)) .nil)))))

theorem rest_near {w : Model} {x y : ℝ} (hv : |v| ≤ 1) (hw : Near P w v x) (x0 : 0 ≤ x)
    (h : |y - asym x| ≤ 3617/8160*x^16) : Near P (rest (2^P) K w) v y := by
  have u := hw.mul (K := K) hv hw
  have p := horner_near (K := K) hv u terms_near (const_near' (v := v) (c := ((2^P : ℕ):ℤ)/12) (n := 1) (d := 12)
    (by decide) (by push_cast; ring_nf) rfl)
  have s := (hw.div hv (d := 2) (by decide)).add (u.mul (K := K) hv p)
  have r : Near P ⟨[], w.hi^16/(2*(2^P)^15) + 1⟩ v (y - asym x) := by
    refine const_near0 ?_
    have up := hw.upper hv
    have p0 : (0:ℝ) < 2^P := by positivity
    have f := floor_le' (w.hi^16) (2*(2^P)^15) (by positivity)
    push_cast at f ⊢
    refine le_trans ?_ f
    rw [le_div_iff₀ (by positivity)]
    calc |y - asym x| * 2^P*(2*(2^P)^15) ≤ 3617/8160*x^16*2^P*(2*(2^P)^15) := by gcongr
      _ = 3617/4080*(x*2^P)^16 := by ring
      _ ≤ 1*(w.hi:ℝ)^16 := by gcongr; norm_num
      _ = _ := one_mul _
  have := s.add r
  unfold AsIf.Digamma.rest
  convert this using 1
  simp only [hr]
  unfold asym
  push_cast
  ring

theorem steps_near {N : ℕ} {H : ℤ} (hv : |v| ≤ 1) (n : ℕ) {A : ℕ} (hA : 0 < A) (hH : 2*|H| ≤ A) {r : Model} {q : ℝ}
    (hr : Near P r v q) :
    Near P (steps (2^P) K N H n A r) v (q - ∑ j ∈ Finset.range n, N/((A + j*N : ℕ) + H*v)) := by
  induction n generalizing A r q with
  | zero => simpa [steps] using hr
  | succ n ih =>
    have s := (recip_near (P := P) (K := K) (N := N) hA hH hv).1
    have := ih (A := A+N) (by omega) (by push_cast; omega) (hr.axpy (-1) s)
    unfold steps
    convert this using 1
    rw [Finset.sum_range_succ']
    have c : ∑ j ∈ Finset.range n, (N:ℝ)/((A + (j+1)*N : ℕ) + H*v) = ∑ j ∈ Finset.range n, (N:ℝ)/((A + N + j*N : ℕ) + H*v) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show A + (j+1)*N = A + N + j*N by ring]
    rw [c]
    push_cast
    rw [zero_mul, add_zero]
    ring

theorem level_cases (e B N : ℕ) : level e B N = e ∨ level e B N = e+1 := by
  unfold level; cases Nat.ble (2*(N*2^e)) B <;> simp

theorem psi_near (hv : |v| ≤ 1) {L : Model} (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) {n e N H A : ℕ} (hN : 0 < N)
    (hA : 0 < A) (ok : psiOk n e N H A = true) {G : ℤ} (hG : |G| = H) :
    Near P (psi (2^P) K L n e N G A) v (digamma ((A + G*v)/N)) := by
  unfold psiOk at ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have hH : 2*|G| ≤ A := by rw [hG]; exact_mod_cast o1
  have y0 := line_pos hA hH hv
  have hB : 0 < A+n*N := by omega
  have hH' : 2*|G| ≤ ((A+n*N : ℕ) : ℤ) := by push_cast; nlinarith
  have y1 := line_pos hB hH' hv
  have w := (recip_near (P := P) (K := K) (N := N) hB hH' hv).1
  have l := logOf_near (K := K) hv hL hN hB hH' o2 o3
  have e : (1:ℝ)/((((A+n*N : ℕ):ℝ) + G*v)/N) = N/((A+n*N : ℕ) + G*v) := by rw [one_div_div]
  have near := digamma_near (x := (((A+n*N : ℕ):ℝ) + G*v)/N) (by positivity)
  rw [e] at near
  have t := rest_near (K := K) (y := Real.log ((((A+n*N : ℕ):ℝ) + G*v)/N) - digamma ((((A+n*N : ℕ):ℝ) + G*v)/N)) hv w
    (by positivity) (by rw [abs_sub_comm] at near; convert near using 2; ring)
  have := steps_near (K := K) (N := N) (H := G) hv n hA hH (l.axpy (-1) t)
  unfold psi
  dsimp only
  convert this using 1
  have y2 : 0 < (A + G*v)/N := by positivity
  rw [digamma_shift y2 n]
  have a : (A + G*v)/N + (n:ℝ) = (((A+n*N : ℕ):ℝ) + G*v)/N := by push_cast; field_simp; ring
  rw [a]
  have s : ∑ j ∈ Finset.range n, 1/((A + G*v)/N + (j:ℝ)) = ∑ j ∈ Finset.range n, (N:ℝ)/((A + j*N : ℕ) + G*v) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have k : (A + G*v)/N + (j:ℝ) = ((A + j*N : ℕ) + G*v)/N := by push_cast; field_simp; ring
    rw [k, one_div_div]
  rw [s]
  push_cast; ring

/-! ### The reflection -/

theorem inner {N R H : ℕ} (hv : |v| ≤ 1) (h1 : 2*H ≤ R) (h2 : R + 2*H ≤ N) (R0 : 0 < R) (R1 : R < N) :
    0 < (R + (H:ℤ)*v)/N ∧ (R + (H:ℤ)*v)/N < 1 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have a := line_pos (A := R) (H := H) R0 (by rw [abs_of_nonneg (by omega)]; omega) hv
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one N0]
  have H0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have m : (H:ℝ)*v ≤ H*1 := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 H0
  have h2 : (R:ℝ) + 2*H ≤ N := by exact_mod_cast h2
  have R1 : (R:ℝ) < N := by exact_mod_cast R1
  rw [Int.cast_natCast]
  linarith

theorem poles_near {N R H : ℕ} (hv : |v| ≤ 1) (h1 : 2*H ≤ R) (h2 : R + 2*H ≤ N) (R0 : 0 < R) (R1 : R < N) :
    Near P (poles (2^P) K N H R) v (1/((R + (H:ℤ)*v)/N) - 1/(1 - (R + (H:ℤ)*v)/N)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have a := (recip_near (P := P) (K := K) (N := N) (H := H) R0 (by rw [abs_of_nonneg (by omega)]; omega) hv).1
  have b := (recip_near (P := P) (K := K) (N := N) (H := -(H:ℤ)) (A := N-R) (by omega)
    (by rw [abs_neg, abs_of_nonneg (by omega)]; omega) hv).1
  have := a.axpy (-1) b
  unfold poles
  convert this using 1
  have i := inner hv h1 h2 R0 R1
  have p : 0 < 1 - (R + (H:ℤ)*v)/N := by linarith [i.2]
  rw [one_div_div, Nat.cast_sub R1.le]
  have e : 1 - (R + (H:ℤ)*v)/N = ((N:ℝ) - R + ((-(H:ℤ) : ℤ):ℝ)*v)/N := by push_cast; field_simp; ring
  rw [e, one_div_div]
  push_cast; ring

theorem turn_near (hv : |v| ≤ 1) {L : Model} (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) {n e N H R : ℕ}
    (ok : turnOk n e N H R = true) :
    0 < (R + (H:ℤ)*v)/N ∧ (R + (H:ℤ)*v)/N < 1 ∧
      Near P (AsIf.Digamma.turn (2^P) K L n e N H R) v (turn ((R + (H:ℤ)*v)/N)) := by
  unfold turnOk at ok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, R0⟩, R1⟩, o1⟩, o2⟩ := ok
  have hN : 0 < N := by omega
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨i0, i1⟩ := inner hv h1 h2 R0 R1
  refine ⟨i0, i1, ?_⟩
  have p := poles_near (P := P) (K := K) hv h1 h2 R0 R1
  have a := psi_near (K := K) hv hL hN (by omega : 0 < 2*N-R) o1 (G := -(H:ℤ)) (by rw [abs_neg, abs_of_nonneg (by omega)])
  have b := psi_near (K := K) hv hL hN (by omega : 0 < N+R) o2 (G := (H:ℤ)) (abs_of_nonneg (by omega))
  have := (p.add a).axpy (-1) b
  unfold AsIf.Digamma.turn
  convert this using 1
  rw [turn_eq i0 i1]
  have e1 : 2 - (R + (H:ℤ)*v)/N = (((2*N-R : ℕ):ℝ) + ((-(H:ℤ) : ℤ):ℝ)*v)/N := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have e2 : 1 + (R + (H:ℤ)*v)/N = (((N+R : ℕ):ℝ) + (H:ℤ)*v)/N := by push_cast; field_simp; ring
  rw [e1, e2]
  push_cast; ring

theorem log_two (t : ℝ) (ht : |t| ≤ 1) : Near P (ratio (2^P) 2 1) t (Real.log 2) := by
  simpa using ratio_near (P := P) ht (a := 2) (b := 1) (by decide) (by decide) (by decide)

end AsIfReal.Digamma
