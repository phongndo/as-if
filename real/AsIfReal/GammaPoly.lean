import AsIfReal.Stirling
import AsIf.MathCore.GammaPoly
import Mathlib.Analysis.Convex.Deriv

/-!
The real numbers behind `AsIf.GammaPoly`: the value of an integer polynomial, what `curveOk` and `fitOk` say about
the polynomials `R` and `P` on a piece, and a bound between a function and its chord from its second derivative.
-/

namespace AsIfReal.GammaPoly
open AsIf.GammaPoly hiding deriv norm
open Real Set

local notation "pderiv" => AsIf.GammaPoly.deriv
local notation "pnorm" => AsIf.GammaPoly.norm

set_option maxRecDepth 10000

/-- The value of an integer polynomial. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x*ev p x

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (p : List ℤ) (x : ℝ) : ev (a::p) x = a + x*ev p x := rfl

theorem ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

theorem ev_smul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (smul c p) x = c*ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih]; push_cast; ring

theorem ev_mul (p q : List ℤ) (x : ℝ) : ev (mul p q) x = ev p x*ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih]; push_cast; ring

theorem ev_lin (A : ℤ) (x : ℝ) : ev [A, 1] x = A + x := by simp

theorem derivFrom_has (q : List ℤ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun y => y^(i+1)*ev q y) (x^i*ev (derivFrom (i+1) q) x) x := by
  induction q generalizing i with
  | nil => simpa [derivFrom] using hasDerivAt_const x (0:ℝ)
  | cons c q ih =>
    have e : (fun y : ℝ => y^(i+1)*ev (c::q) y) = fun y => c*y^(i+1) + y^(i+1+1)*ev q y := by
      funext y; simp only [ev_cons]; ring
    rw [e]
    have d := ((hasDerivAt_pow (i+1) x).const_mul (c:ℝ)).add (ih (i+1))
    convert d using 1
    simp only [derivFrom, ev_cons]
    push_cast
    ring

/-- The derivative of a polynomial. -/
theorem ev_deriv (p : List ℤ) (x : ℝ) : HasDerivAt (ev p) (ev (pderiv p) x) x := by
  cases p with
  | nil =>
    have e : ev [] = fun _ => (0:ℝ) := by funext; rfl
    rw [e]; exact hasDerivAt_const x (0:ℝ)
  | cons c q =>
    have e : ev (c::q) = fun y => (c:ℝ) + y^(0+1)*ev q y := by funext y; simp
    rw [e]
    simpa [AsIf.GammaPoly.deriv] using (derivFrom_has q 0 x).const_add (c:ℝ)

theorem ev_compose (a : ℤ) (s : ℕ) (p : List ℤ) (v : ℝ) :
    ev (compose a s p) v = 2^(s*(p.length-1))*ev p ((a+v)/2^s) := by
  induction p with
  | nil => simp [compose]
  | cons c q ih =>
    simp only [compose, ev_add, ev_mul, ih, ev_cons, ev_nil, List.length_cons, Nat.add_sub_cancel]
    push_cast
    rcases Nat.eq_zero_or_pos q.length with z | z
    · rw [List.length_eq_zero_iff.mp z]; simp
    · obtain ⟨k, hk⟩ : ∃ k, q.length = k+1 := ⟨q.length-1, by omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, pow_add]
      field_simp
      ring

theorem ev_norm (p : List ℤ) {v : ℝ} (hv : |v| ≤ 1) : |ev p v| ≤ pnorm p := by
  induction p with
  | nil => simp [AsIf.GammaPoly.norm]
  | cons a p ih =>
    simp only [ev_cons, AsIf.GammaPoly.norm]
    push_cast
    have := abs_add_le (a:ℝ) (v*ev p v)
    have m : |v*ev p v| ≤ pnorm p := by
      rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg (ev p v)]
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith

theorem ev_low (p : List ℤ) {v : ℝ} (hv : |v| ≤ 1) : (low p : ℝ) ≤ ev p v := by
  cases p with
  | nil => simp [low]
  | cons a p =>
    simp only [low, ev_cons]
    have m : |v*ev p v| ≤ pnorm p := by
      rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg (ev p v), ev_norm p hv]
    push_cast
    linarith [neg_abs_le (v*ev p v)]

/-! ### Horner's scheme in `A+v` and powers -/

/-- Horner's scheme on real numbers, the leading entry first. -/
noncomputable def hlr (y : ℝ) : List ℤ → ℝ → ℝ
  | [], h => h
  | c::l, h => hlr y l (h*y + c)

theorem ev_hornerLin (A : ℤ) (l h : List ℤ) (v : ℝ) : ev (hornerLin A l h) v = hlr (A+v) l (ev h v) := by
  induction l generalizing h with
  | nil => rfl
  | cons c l ih => simp only [hornerLin, hlr, ih, ev_add, ev_mul, ev_cons, ev_nil]; ring_nf

theorem ev_powLin (A : ℤ) (k : ℕ) (v : ℝ) : ev (powLin A k) v = (A+v)^k := by
  induction k with
  | zero => simp [powLin]
  | succ k ih => simp only [powLin, ev_mul, ih, ev_lin]; ring

/-! ### The trigamma part -/

theorem shiftA_eq (a : ℤ) {s : ℕ} (hs : 0 < s) (j : ℕ) (v : ℝ) :
    ((shiftA a s j : ℤ) : ℝ) + v = 2^s*(5/2 + (a+v)/2^s + j) := by
  unfold shiftA
  obtain ⟨k, rfl⟩ : ∃ k, s = k+1 := ⟨s-1, by omega⟩
  push_cast
  simp only [pow_succ]
  field_simp
  ring

theorem shiftA_mono (a : ℤ) (s : ℕ) {i j : ℕ} (h : i ≤ j) : shiftA a s i ≤ shiftA a s j := by
  unfold shiftA
  have : 2^(s-1)*(5+2*i) ≤ 2^(s-1)*(5+2*j) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The loop over the squares: the ratio gains `4^s/(A+v)^2` per step, and the denominator stays above `sqMin`. -/
theorem addSquares_inv {a : ℤ} {s : ℕ} {v : ℝ} (hv : |v| ≤ 1) (k : ℕ) : ∀ (j : ℕ) (N Q : List ℤ) (q : ℕ),
    1 < shiftA a s j → 0 < q → (q:ℝ) ≤ ev Q v →
    0 < sqMin a s j k q ∧ (sqMin a s j k q : ℝ) ≤ ev (addSquares a s j k N Q).2 v ∧
    ev (addSquares a s j k N Q).1 v/ev (addSquares a s j k N Q).2 v =
      ev N v/ev Q v + ∑ i ∈ Finset.range k, (4:ℝ)^s/((shiftA a s (j+i) : ℝ) + v)^2 := by
  have v1 := abs_le.mp hv
  induction k with
  | zero => intro j N Q q _ q0 hq; simp [addSquares, sqMin, q0, hq]
  | succ k ih =>
    intro j N Q q hA q0 hq
    have hA1 : 1 < shiftA a s (j+1) := lt_of_lt_of_le hA (shiftA_mono a s (by omega))
    have Ar : (1:ℝ) < shiftA a s j := by exact_mod_cast hA
    have pos : (0:ℝ) < (shiftA a s j : ℝ) + v := by linarith
    have Q0 : (0:ℝ) < ev Q v := lt_of_lt_of_le (by exact_mod_cast q0) hq
    have m0 : 0 < ((shiftA a s j - 1).toNat)^2 := by
      have : 0 < (shiftA a s j - 1).toNat := by omega
      positivity
    have c : (((shiftA a s j - 1).toNat : ℕ) : ℝ) = (shiftA a s j : ℝ) - 1 := by
      have : (((shiftA a s j - 1).toNat : ℕ) : ℤ) = shiftA a s j - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have q1 : (((q*((shiftA a s j - 1).toNat)^2 : ℕ)) : ℝ) ≤
        ev (mul Q (mul [shiftA a s j, 1] [shiftA a s j, 1])) v := by
      rw [ev_mul, ev_mul, ev_lin]
      push_cast
      rw [c]
      have : ((shiftA a s j : ℝ) - 1)^2 ≤ ((shiftA a s j : ℝ) + v)*((shiftA a s j : ℝ) + v) := by nlinarith
      exact mul_le_mul hq this (by nlinarith) Q0.le
    obtain ⟨p0, lo, r⟩ := ih (j+1) _ _ _ hA1 (Nat.mul_pos q0 m0) q1
    have u : addSquares a s j (k+1) N Q = addSquares a s (j+1) k
        (add (mul N (mul [shiftA a s j, 1] [shiftA a s j, 1])) (smul ((4^s : ℕ) : ℤ) Q))
        (mul Q (mul [shiftA a s j, 1] [shiftA a s j, 1])) := rfl
    have w : sqMin a s j (k+1) q = sqMin a s (j+1) k (q*((shiftA a s j - 1).toNat)^2) := rfl
    rw [u, w]
    refine ⟨p0, lo, ?_⟩
    rw [r, Finset.sum_range_succ', Nat.add_zero]
    have e : ∑ i ∈ Finset.range k, (4:ℝ)^s/((shiftA a s (j+1+i) : ℝ) + v)^2 =
        ∑ i ∈ Finset.range k, (4:ℝ)^s/((shiftA a s (j+(i+1)) : ℝ) + v)^2 :=
      Finset.sum_congr rfl fun i _ => by rw [show j+1+i = j+(i+1) by omega]
    rw [e]
    generalize ∑ i ∈ Finset.range k, (4:ℝ)^s/((shiftA a s (j+(i+1)) : ℝ) + v)^2 = S
    simp only [ev_add, ev_mul, ev_smul, ev_lin]
    push_cast
    have hne := pos.ne'
    have qne := Q0.ne'
    generalize (shiftA a s j : ℝ) + v = y at hne ⊢
    field_simp
    ring

/-- `30030*y^15*tail(2^s/y)`. -/
theorem tail_horner (s : ℕ) {y : ℝ} (hy : y ≠ 0) :
    hlr y (scaled s 1 tailC) 0 = 30030*y^15*Stirling.tail (2^s/y) := by
  simp only [tailC, scaled, hlr]
  unfold Stirling.tail
  push_cast
  simp only [pow_mul]
  field_simp
  ring

/-! ### What the checks say -/

/-- The reference polynomial and its derivatives in real units. -/
noncomputable def R (t : ℝ) : ℝ := ev refR t/2^100
noncomputable def R1 (t : ℝ) : ℝ := ev (pderiv refR) t/2^100
noncomputable def R2 (t : ℝ) : ℝ := ev (pderiv (pderiv refR)) t/2^100

/-- The polynomial of the C code in real units. -/
noncomputable def P (t : ℝ) : ℝ := ev polyP t/2^100

/-- The trigamma function from `n` squares and the Stirling tail. -/
noncomputable def T (n : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range n, 1/(5/2+t+j)^2 + Stirling.tail (1/(5/2+t+n))

theorem R_deriv (t : ℝ) : HasDerivAt R (R1 t) t := (ev_deriv refR t).div_const _
theorem R1_deriv (t : ℝ) : HasDerivAt R1 (R2 t) t := (ev_deriv (pderiv refR) t).div_const _

theorem trig_eq {a : ℤ} {s n : ℕ} {v : ℝ} (hv : |v| ≤ 1) (hs : 0 < s) (hA : 1 < shiftA a s 0) :
    0 < qmin a s n ∧ (qmin a s n : ℝ) ≤ ev (trig a s n).2 v ∧
    ev (trig a s n).1 v/ev (trig a s n).2 v = T n ((a+v)/2^s) := by
  have v1 := abs_le.mp hv
  have hn : 1 < shiftA a s n := lt_of_lt_of_le hA (shiftA_mono a s (Nat.zero_le n))
  have An : (1:ℝ) < shiftA a s n := by exact_mod_cast hn
  have pos : (0:ℝ) < (shiftA a s n : ℝ) + v := by linarith
  have c : (((shiftA a s n - 1).toNat : ℕ) : ℝ) = (shiftA a s n : ℝ) - 1 := by
    have : (((shiftA a s n - 1).toNat : ℕ) : ℤ) = shiftA a s n - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have q0 : 0 < 30030*((shiftA a s n - 1).toNat)^15 := by
    have : 0 < (shiftA a s n - 1).toNat := by omega
    positivity
  have q1 : ((30030*((shiftA a s n - 1).toNat)^15 : ℕ) : ℝ) ≤ ev (smul 30030 (powLin (shiftA a s n) 15)) v := by
    rw [ev_smul, ev_powLin]
    push_cast
    rw [c]
    have : 0 ≤ (shiftA a s n : ℝ) - 1 := by linarith
    gcongr
    linarith
  obtain ⟨p0, lo, r⟩ := addSquares_inv hv n 0 (hornerLin (shiftA a s n) (scaled s 1 tailC) [])
    (smul 30030 (powLin (shiftA a s n) 15)) _ hA q0 q1
  refine ⟨p0, lo, ?_⟩
  unfold trig
  rw [r, ev_hornerLin, ev_smul, ev_powLin, ev_nil, tail_horner s pos.ne']
  unfold T
  have X : (0:ℝ) < 2^s := by positivity
  have h4 : (4:ℝ)^s = 2^s*2^s := by rw [← mul_pow]; norm_num
  have yp (i : ℕ) : 0 < 5/2 + ((a:ℝ)+v)/2^s + i := by
    have Ai : (1:ℝ) < shiftA a s i := by exact_mod_cast lt_of_lt_of_le hA (shiftA_mono a s (Nat.zero_le i))
    have h0 : 0 < (2:ℝ)^s*(5/2 + ((a:ℝ)+v)/2^s + i) := by rw [← shiftA_eq a hs i v]; linarith
    exact pos_of_mul_pos_right h0 X.le
  have e1 : 30030*((shiftA a s n : ℝ) + v)^15*Stirling.tail (2^s/((shiftA a s n : ℝ) + v)) /
      (((30030:ℤ):ℝ)*((shiftA a s n : ℝ) + v)^15) = Stirling.tail (1/(5/2 + ((a:ℝ)+v)/2^s + n)) := by
    rw [shiftA_eq a hs n v]
    have y0 := (yp n).ne'
    rw [show (2:ℝ)^s/(2^s*(5/2 + ((a:ℝ)+v)/2^s + n)) = 1/(5/2 + ((a:ℝ)+v)/2^s + n) by field_simp]
    generalize Stirling.tail (1/(5/2 + ((a:ℝ)+v)/2^s + n)) = τ
    have Y0 : (2:ℝ)^s*(5/2 + ((a:ℝ)+v)/2^s + n) ≠ 0 := mul_ne_zero X.ne' y0
    generalize (2:ℝ)^s*(5/2 + ((a:ℝ)+v)/2^s + n) = Y at Y0 ⊢
    push_cast
    exact mul_div_cancel_left₀ τ (mul_ne_zero (by norm_num) (pow_ne_zero 15 Y0))
  have e2 : ∑ i ∈ Finset.range n, (4:ℝ)^s/(((shiftA a s (0+i) : ℤ) : ℝ) + v)^2 =
      ∑ j ∈ Finset.range n, 1/(5/2 + ((a:ℝ)+v)/2^s + j)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.zero_add, shiftA_eq a hs i v, h4]
    have y0 := (yp i).ne'
    field_simp
  rw [e1, e2, add_comm]

/-- The algebra behind `curveOk`, in the units of the check (`Y = 2^s`). -/
theorem curve_alg {T Qv A B C Y L lr q Rr R1r R2r F : ℝ} {e : ℕ} (hY : 0 < Y) (hQ : 0 < Qv)
    (hA : A = Y^24*Rr) (hB : B = Y^23*R1r) (hC : C = Y^22*R2r)
    (nb : |F| ≤ L) (hF : F = T*Qv*(A*A) - Y^2*(Qv*(C*A - B*B)))
    (hb : L*2^e ≤ q*lr*lr) (ql : q ≤ Qv) (lo : lr ≤ A) (lr0 : 0 < lr) :
    0 < Rr/2^100 ∧ |T*(Rr/2^100)^2 - (R2r/2^100*(Rr/2^100) - (R1r/2^100)^2)| ≤ (Rr/2^100)^2/2^e := by
  subst hA hB hC hF
  have Y24 : 0 < Y^24 := pow_pos hY 24
  have AP : 0 < Y^24*Rr := lt_of_lt_of_le lr0 lo
  have Rp : 0 < Rr := pos_of_mul_pos_right AP Y24.le
  refine ⟨by positivity, ?_⟩
  have K0 : 0 < Qv*Y^48*2^200 := by positivity
  rw [show T*Qv*(Y^24*Rr*(Y^24*Rr)) - Y^2*(Qv*(Y^22*R2r*(Y^24*Rr) - Y^23*R1r*(Y^23*R1r))) =
      (Qv*Y^48*2^200)*(T*(Rr/2^100)^2 - (R2r/2^100*(Rr/2^100) - (R1r/2^100)^2)) by ring,
    abs_mul, abs_of_pos K0] at nb
  generalize T*(Rr/2^100)^2 - (R2r/2^100*(Rr/2^100) - (R1r/2^100)^2) = X at nb ⊢
  have h1 : q*lr*lr ≤ Qv*(Y^24*Rr*(Y^24*Rr)) := by
    have ll : lr*lr ≤ Y^24*Rr*(Y^24*Rr) := mul_le_mul lo lo lr0.le AP.le
    rcases le_or_gt 0 q with q0 | q0
    · calc q*lr*lr = q*(lr*lr) := by ring
        _ ≤ Qv*(Y^24*Rr*(Y^24*Rr)) := mul_le_mul ql ll (mul_pos lr0 lr0).le hQ.le
    · have : q*lr*lr < 0 := by
        have := mul_pos lr0 lr0
        nlinarith
      have : 0 < Qv*(Y^24*Rr*(Y^24*Rr)) := by positivity
      linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ K0
  calc Qv*Y^48*2^200*(|X| * 2^e) = Qv*Y^48*2^200*|X| * 2^e := by ring
    _ ≤ L*2^e := by gcongr
    _ ≤ q*lr*lr := hb
    _ ≤ Qv*(Y^24*Rr*(Y^24*Rr)) := h1
    _ = Qv*Y^48*2^200*(Rr/2^100)^2 := by ring

/-- **What `curveOk` says**: on the piece, `R > 0` and `|T*R^2 - (R''*R - R'^2)| ≤ R^2/2^e`. -/
theorem curve_sound {a : ℤ} {s n e : ℕ} (h : curveOk a s n e = true) {v : ℝ} (hv : |v| ≤ 1) :
    0 < R ((a+v)/2^s) ∧ |T n ((a+v)/2^s)*R ((a+v)/2^s)^2 -
      (R2 ((a+v)/2^s)*R ((a+v)/2^s) - R1 ((a+v)/2^s)^2)| ≤ R ((a+v)/2^s)^2/2^e := by
  simp only [curveOk, curveWith, composeF_eq, AsIf.Cell.forceInts_eq, trigF_eq, AsIf.EFT.Lane.forceInt_eq,
    AsIf.Sweep.forceNat_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at h
  set Lst := add (mul (trig a s n).1 (mul (compose a s refR) (compose a s refR)))
    (smul (-((4^s : ℕ) : ℤ)) (mul (trig a s n).2 (add (mul (compose a s (pderiv (pderiv refR))) (compose a s refR))
      (smul (-1) (mul (compose a s (pderiv refR)) (compose a s (pderiv refR))))))) with hLst
  obtain ⟨⟨⟨hs, lr0⟩, hA⟩, hb⟩ := h
  obtain ⟨q0, ql, tr⟩ := trig_eq (n := n) hv hs hA
  have l24 : (pderiv refR).length = 24 := by decide +kernel
  have l23 : (pderiv (pderiv refR)).length = 23 := by decide +kernel
  have eR := ev_compose a s refR v
  have e1 := ev_compose a s (pderiv refR) v
  have e2 := ev_compose a s (pderiv (pderiv refR)) v
  rw [show refR.length - 1 = 24 from rfl, pow_mul] at eR
  rw [l24, show 24 - 1 = 23 from rfl, pow_mul] at e1
  rw [l23, show 23 - 1 = 22 from rfl, pow_mul] at e2
  have nb := ev_norm Lst hv
  simp only [hLst, ev_add, ev_mul, ev_smul] at nb
  have lo := ev_low (compose a s refR) hv
  have Q0 : (0:ℝ) < ev (trig a s n).2 v := lt_of_lt_of_le (by exact_mod_cast q0) ql
  have NT : ev (trig a s n).1 v = T n ((a+v)/2^s)*ev (trig a s n).2 v := by rw [← tr]; field_simp
  have lrr : (((low (compose a s refR)).toNat : ℕ) : ℝ) = (low (compose a s refR) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg lr0.le
  have hb' : (pnorm Lst : ℝ)*2^e ≤ (qmin a s n : ℝ)*(low (compose a s refR) : ℝ)*(low (compose a s refR) : ℝ) := by
    rw [← lrr]
    exact_mod_cast hb
  have h4 : (((4^s : ℕ) : ℤ) : ℝ) = (2^s)^2 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  unfold R R1 R2
  refine curve_alg (pow_pos two_pos s) Q0 eR e1 e2 nb ?_ hb' ql lo (by exact_mod_cast lr0)
  rw [NT, Int.cast_neg, h4]
  push_cast
  ring

/-- The algebra behind `fitOk`. -/
theorem fit_alg {D Rr Y nd lr k : ℝ} {e : ℕ} (hY : 0 < Y) (hD : |Y^24*D| ≤ nd) (hb : nd*2^e ≤ k*lr)
    (lo : lr ≤ Y^24*Rr) (lr0 : 0 < lr) (k0 : 0 ≤ k) :
    0 < Rr/2^100 ∧ |D/2^100| ≤ k/2^e*(Rr/2^100) := by
  have Y24 : 0 < Y^24 := pow_pos hY 24
  have AP : 0 < Y^24*Rr := lt_of_lt_of_le lr0 lo
  have Rp : 0 < Rr := pos_of_mul_pos_right AP Y24.le
  refine ⟨by positivity, ?_⟩
  rw [abs_mul, abs_of_pos Y24] at hD
  have h1 : Y^24*(|D| * 2^e) ≤ Y^24*(k*Rr) := by
    calc Y^24*(|D| * 2^e) = Y^24*|D| * 2^e := by ring
      _ ≤ nd*2^e := by gcongr
      _ ≤ k*lr := hb
      _ ≤ k*(Y^24*Rr) := mul_le_mul_of_nonneg_left lo k0
      _ = Y^24*(k*Rr) := by ring
  have h2 := le_of_mul_le_mul_left h1 Y24
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100),
    show k/2^e*(Rr/2^100) = (k*Rr/2^e)/2^100 by ring]
  gcongr
  rw [le_div_iff₀ (by positivity)]
  exact h2

/-- **What `fitOk` says**: on the piece, `R > 0` and `|P - R| ≤ k/2^e*R`. -/
theorem fit_sound {a : ℤ} {s k e : ℕ} (h : fitOk a s k e = true) {v : ℝ} (hv : |v| ≤ 1) :
    0 < R ((a+v)/2^s) ∧ |P ((a+v)/2^s) - R ((a+v)/2^s)| ≤ k/2^e*R ((a+v)/2^s) := by
  simp only [fitOk, fitWith, composeF_eq, AsIf.Cell.forceInts_eq, AsIf.EFT.Lane.forceInt_eq, AsIf.Sweep.forceNat_eq,
    Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨lr0, hb⟩ := h
  have ld : (add polyP (smul (-1) refR)).length = 25 := by decide +kernel
  have eD := ev_compose a s (add polyP (smul (-1) refR)) v
  rw [ld, show 25 - 1 = 24 from rfl, pow_mul] at eD
  have eR := ev_compose a s refR v
  rw [show refR.length - 1 = 24 from rfl, pow_mul] at eR
  have nb := ev_norm (compose a s (add polyP (smul (-1) refR))) hv
  rw [eD] at nb
  have lo := ev_low (compose a s refR) hv
  rw [eR] at lo
  have lrr : (((low (compose a s refR)).toNat : ℕ) : ℝ) = (low (compose a s refR) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg lr0.le
  have hb' : (pnorm (compose a s (add polyP (smul (-1) refR))) : ℝ)*2^e ≤ (k:ℝ)*(low (compose a s refR) : ℝ) := by
    rw [← lrr]
    exact_mod_cast hb
  have := fit_alg (pow_pos two_pos s) nb hb' lo (by exact_mod_cast lr0) (Nat.cast_nonneg k)
  unfold R P
  refine ⟨this.1, ?_⟩
  convert this.2 using 2
  rw [ev_add, ev_smul]
  push_cast
  ring

end AsIfReal.GammaPoly
