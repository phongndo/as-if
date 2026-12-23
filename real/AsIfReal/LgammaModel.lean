import AsIfReal.LgammaLanes
import AsIfReal.LgammaSeries
import AsIfReal.TrigPi
import AsIf.MathCore.LgammaModel

/-! The Taylor models of `log |Gamma|` hold. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Lgamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling AsIfReal.Digamma
open AsIf.Cell (forceInts_eq)
open AsIfReal.Trigamma (hr horner_near const_near')
open Real (log)
open scoped Real

set_option maxRecDepth 10000

variable {P K : ℕ} {v : ℝ} {L : Model} {N A : ℕ} {H : ℤ}

/-- The model `m` holds for the function `F` of `(A+H*v)/N`. -/
def Fit (P N : ℕ) (H : ℤ) (A : ℕ) (F : ℝ → ℝ) (m : Model) : Prop := ∀ v : ℝ, |v| ≤ 1 → Near P m v (F ((A + H*v)/N))

def Two (P : ℕ) (L : Model) : Prop := ∀ t : ℝ, |t| ≤ 1 → Near P L t (log 2)

theorem half_abs {H : ℤ} {A : ℕ} (h : 2*H.natAbs ≤ A) : 2*|H| ≤ (A:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h

theorem spot_pos (hN : 0 < N) (hA : 0 < A) (h : 2*|H| ≤ (A:ℤ)) (hv : |v| ≤ 1) : 0 < ((A:ℝ) + H*v)/N :=
  div_pos (line_pos hA h hv) (by exact_mod_cast hN)

theorem ln_sound (hL : Two P L) (hN : 0 < N) (hA : 0 < A) {f : Model → Bool} (h : lnF P K L N H A f = true) :
    2*|H| ≤ (A:ℤ) ∧ ∃ m, f m = true ∧ Fit P N H A log m := by
  unfold lnF at h
  simp only [forceNat_eq, forceInt_eq, recipF_eq, logOfF_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, ⟨h2, h3⟩, h⟩ := h
  have hH := half_abs h1
  generalize (cond (N.ble A) 0 (N.log2 - A.log2 + 1)) = k at *
  generalize (A*2^k/N).log2 = e at *
  refine ⟨hH, _, h, fun v hv => ?_⟩
  have B0 : 0 < A*2^k := by positivity
  have hG : 2*|H*((2^k : ℕ):ℤ)| ≤ ((A*2^k : ℕ):ℤ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    push_cast
    have : (0:ℤ) ≤ 2^k := by positivity
    nlinarith
  have l := (logOf_near (K := K) hv hL hN B0 hG h2 h3).axpy (-(k:ℤ)) (hL v hv)
  convert l using 1
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have y := spot_pos hN hA hH hv
  have p : (0:ℝ) < 2^k := by positivity
  rw [show (((A*2^k : ℕ):ℝ) + ((H*((2^k : ℕ):ℤ) : ℤ):ℝ)*v)/N = ((A:ℝ) + H*v)/N*2^k by push_cast; ring, Real.log_mul y.ne' p.ne', Real.log_pow]
  push_cast; ring

theorem logs_sound (hL : Two P L) (hN : 0 < N) {f : Model → Bool} (n : ℕ) {A : ℕ} (hA : 0 < A) {r : Model} {q : ℝ → ℝ}
    (hr : ∀ v : ℝ, |v| ≤ 1 → Near P r v (q v)) (h : logsF P K L N H n A r f = true) :
    ∃ m, f m = true ∧ ∀ v : ℝ, |v| ≤ 1 → Near P m v (q v - ∑ j ∈ Finset.range n, log (((A:ℝ) + H*v)/N + j)) := by
  induction n generalizing A r q with
  | zero => exact ⟨r, h, fun v hv => by simpa using hr v hv⟩
  | succ n ih =>
    unfold logsF at h
    simp only [modelAxpyF_eq, forceNat_eq] at h
    obtain ⟨-, l, h, hl⟩ := ln_sound hL hN hA h
    obtain ⟨m, h, hm⟩ := ih (A := A+N) (by omega) (q := fun v => q v - log (((A:ℝ) + H*v)/N)) (fun v hv => by
      have := (hr v hv).axpy (-1) (hl v hv)
      convert this using 1; push_cast; ring) h
    refine ⟨m, h, fun v hv => ?_⟩
    convert hm v hv using 1
    have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finset.sum_range_succ']
    have c : ∑ j ∈ Finset.range n, log (((A:ℝ) + H*v)/N + ((j+1 : ℕ):ℝ)) = ∑ j ∈ Finset.range n, log ((((A+N : ℕ):ℝ) + H*v)/N + j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; field_simp; ring
    rw [c, Nat.cast_zero, add_zero]
    ring

/-! ### The Stirling series -/

/-- The coefficients of the series, the last one first. -/
noncomputable def serR : List ℝ := [1/156, -691/360360, 1/1188, -1/1680, 1/1260, -1/360, 1/12]

theorem serC_near : List.Forall₂ (fun c r => Near P (Model.const c) v r) (serC (2^P)) serR := by
  unfold serC serR
  refine .cons (const_near' (n := 1) (d := 156) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -691) (d := 360360) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 1188) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 1680) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 1260) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 360) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 12) (by decide) (by push_cast; ring_nf) (by norm_num)) .nil))))))

/-- What the series leaves out after `s` terms, with its error. -/
theorem ser_tail {s : ℕ} (hs : s ≤ 7) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/2) (h : |y - ser x| ≤ 3617/122400*x^15) :
    |y - x*hr (x*x) (serR.drop (7-s)) 0| ≤ x^(2*s+1)/11 := by
  have x2 : x^2 ≤ 1/4 := by nlinarith
  have q : 0 ≤ x^2 := by positivity
  -- The powers above `x^n` in terms of `x^n`.
  have up (n : ℕ) : 0 ≤ x^n ∧ x^(n+2) ≤ x^n/4 := by
    have : 0 ≤ x^n := by positivity
    refine ⟨this, ?_⟩
    rw [pow_add]; nlinarith
  obtain ⟨a1, b1⟩ := up 1
  obtain ⟨a3, b3⟩ := up 3
  obtain ⟨a5, b5⟩ := up 5
  obtain ⟨a7, b7⟩ := up 7
  obtain ⟨a9, b9⟩ := up 9
  obtain ⟨a11, b11⟩ := up 11
  obtain ⟨a13, b13⟩ := up 13
  obtain ⟨a15, -⟩ := up 15
  norm_num only at b1 b3 b5 b7 b9 b11 b13
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold ser at h1 h2
  rw [abs_le]
  interval_cases s <;> norm_num only [serR, List.drop_zero, List.drop_succ_cons, List.drop_nil, Nat.sub_zero, Nat.sub_self, hr] <;> ring_nf at * <;>
    constructor <;> linarith

theorem ser_sound {w : Model} {s : ℕ} {x y : ℝ → ℝ} (hw : ∀ v : ℝ, |v| ≤ 1 → Near P w v (x v) ∧ 0 ≤ x v ∧ |y v - ser (x v)| ≤ 3617/122400*(x v)^15)
    {f : Model → Bool} (h : serF P K s w f = true) : ∃ m, f m = true ∧ ∀ v : ℝ, |v| ≤ 1 → Near P m v (y v) := by
  unfold serF at h
  simp only [forceNat_eq, forceInts_eq, mulF_eq, hornerF_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h7, h2⟩, h⟩ := h
  refine ⟨_, h, fun v hv => ?_⟩
  obtain ⟨hw, x0, near⟩ := hw v hv
  have p0 : (0:ℝ) < 2^P := by positivity
  have hi := hw.upper hv
  have x1 : x v ≤ 1/2 := by
    have h2 : 2*(w.hi:ℝ) ≤ 2^P := by exact_mod_cast h2
    have : x v*2^P ≤ 1/2*2^P := by linarith
    exact le_of_mul_le_mul_right this p0
  have p := horner_near (K := K) hv (hw.mul (K := K) hv hw) (List.forall₂_drop (7-s) serC_near)
    (p := ⟨[], 0⟩) (q := 0) (const_near0 (by simp))
  have q := hw.mul (K := K) hv p
  have t := ser_tail h7 x0 x1 near
  have e : Near P ⟨[], w.hi^(2*s+1)/(11*(2^P)^(2*s)) + 1⟩ v (y v - x v*hr (x v*x v) (serR.drop (7-s)) 0) := by
    refine const_near0 ?_
    have f := floor_le' (w.hi^(2*s+1)) (11*(2^P)^(2*s)) (by positivity)
    push_cast at f ⊢
    refine le_trans ?_ f
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (x v)^(2*s+1)/11*2^P*(11*(2^P)^(2*s)) := by gcongr
      _ = (x v*2^P)^(2*s+1) := by rw [mul_pow, pow_succ (2^P) (2*s)]; ring
      _ ≤ _ := by gcongr
  convert q.add e using 1
  ring

/-! ### The product with a line -/

theorem tilt_near {a b : ℤ} {d : ℕ} (hd : 0 < d) (hv : |v| ≤ 1) (l : List ℤ) (z : ℤ) :
    |((a + b*v)*ev l v + b*z)/d - ev (tilt a b d z l) v| ≤ l.length + 1 := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  induction l generalizing z with
  | nil =>
    have f := floor_near (b*z) hd
    simp only [tilt, ev, List.length_nil, mul_zero, zero_add, add_zero, Nat.cast_zero]
    push_cast at f; exact f
  | cons c l ih =>
    have f := floor_near (a*c + b*z) hd
    have g := ih c
    simp only [tilt, ev, List.length_cons]
    have e : ((a + b*v)*(c + v*ev l v) + b*z)/d - ((((a*c + b*z)/(d:ℤ) : ℤ):ℝ) + v*ev (tilt a b d c l) v) =
        (((a*c + b*z : ℤ):ℝ)/d - (((a*c + b*z)/(d:ℤ) : ℤ):ℝ)) + v*(((a + b*v)*ev l v + b*c)/d - ev (tilt a b d c l) v) := by
      push_cast; field_simp; ring
    have m : |v*(((a + b*v)*ev l v + b*c)/d - ev (tilt a b d c l) v)| ≤ 1*(l.length+1) := by
      rw [abs_mul]; exact mul_le_mul hv g (abs_nonneg _) (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    push_cast at f ⊢; linarith

theorem line_near {m : Model} {y : ℝ} {a b : ℤ} {d : ℕ} (hd : 0 < d) (hv : |v| ≤ 1) (h : Near P m v y) :
    Near P ⟨tilt a b d 0 m.c, m.e*(a.natAbs + b.natAbs)/d + m.c.length + 2⟩ v ((a + b*v)/d*y) := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have s := tilt_near (a := a) (b := b) hd hv m.c 0
  have f := floor_le' (m.e*(a.natAbs + b.natAbs)) d hd
  unfold Near at h ⊢
  have na : ((a.natAbs : ℕ) : ℝ) = |(a:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have nb : ((b.natAbs : ℕ) : ℝ) = |(b:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have c : |(a + b*v)/d*(y*2^P - ev m.c v)| ≤ (|(a:ℝ)| + |(b:ℝ)|)/d*m.e := by
    rw [abs_mul, abs_div, abs_of_pos d0]
    have : |a + b*v| ≤ |(a:ℝ)| + |(b:ℝ)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; nlinarith [abs_nonneg (b:ℝ)]
    gcongr
  dsimp only
  have e : (a + b*v)/d*y*2^P - ev (tilt a b d 0 m.c) v =
      (a + b*v)/d*(y*2^P - ev m.c v) + (((a + b*v)*ev m.c v + b*(0:ℤ))/d - ev (tilt a b d 0 m.c) v) := by push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  push_cast [na, nb] at f ⊢
  have g : (|(a:ℝ)| + |(b:ℝ)|)/d*m.e = m.e*(|(a:ℝ)| + |(b:ℝ)|)/d := by ring
  linarith

/-! ### The constant -/

set_option exponentiation.threshold 2000 in
theorem root_near : |log (2*π)/2 - root/2^140| ≤ 1/2^139 := by
  have h := root_ok
  rw [ratioF_eq, ratioF_eq, modelAxpyF_eq, decide_eq_true_eq] at h
  have p := AsIfReal.Trig.pi_near
  have e : (AsIfReal.Trig.piT : ℝ) = 2*((AsIf.Trig.pi330 : ℝ)/((2^331 : ℕ):ℝ)) := by
    unfold AsIfReal.Trig.piT
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) 330]
    generalize (2:ℝ)^330 = u
    generalize (AsIf.Trig.pi330 : ℝ) = w
    rw [mul_comm u 2, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  have q0 : (3:ℝ) ≤ AsIfReal.Trig.piT := by
    have : (3:ℚ) ≤ AsIfReal.Trig.piT := by decide +kernel
    exact_mod_cast this
  have q1 := Real.pi_gt_three
  have a := (ratio_near (P := 150) (v := 0) (by simp) (a := AsIf.Trig.pi330) (b := 2^331) (by positivity) (by decide +kernel) (by decide +kernel)).axpy 2
    (log_two 0 (by simp))
  generalize (ratio (2^150) AsIf.Trig.pi330 (2^331)).axpy 2 (ratio (2^150) 2 1) = m at *
  have c : ev m.c 0 = ((m.c.headD 0 : ℤ) : ℝ) := by cases m.c <;> simp [ev]
  unfold Near at a
  have b : (((m.c.headD 0 - ((root*2^11 : ℕ) : ℤ)).natAbs + m.e : ℕ) : ℝ) ≤ ((2^11 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast] at b
  have r0 : (0:ℝ) < (AsIf.Trig.pi330 : ℝ)/((2^331 : ℕ):ℝ) := by linarith
  have two : log (2*(AsIfReal.Trig.piT : ℝ)) = log ((AsIf.Trig.pi330 : ℝ)/((2^331 : ℕ):ℝ)) + ((2:ℤ):ℝ)*log 2 := by
    rw [e, Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero r0.ne']; push_cast; ring
  rw [c, ← two] at a
  -- The change from the rational number to `π`.
  have d : |log (2*π) - log (2*(AsIfReal.Trig.piT : ℝ))| ≤ 1/2^320 := by
    have t0 : (0:ℝ) ≤ 1/2^320 := by positivity
    have s1 : log (2*π) - log (2*(AsIfReal.Trig.piT : ℝ)) = log (π/(AsIfReal.Trig.piT : ℝ)) := by
      rw [← Real.log_div (by positivity) (by linarith), mul_div_mul_left _ _ two_ne_zero]
    have s2 : log (2*(AsIfReal.Trig.piT : ℝ)) - log (2*π) = log ((AsIfReal.Trig.piT : ℝ)/π) := by
      rw [← Real.log_div (by linarith) (by positivity), mul_div_mul_left _ _ two_ne_zero]
    have u1 := Real.log_le_sub_one_of_pos (show 0 < π/(AsIfReal.Trig.piT : ℝ) by positivity)
    have u2 := Real.log_le_sub_one_of_pos (show 0 < (AsIfReal.Trig.piT : ℝ)/π by positivity)
    have w1 : π/(AsIfReal.Trig.piT : ℝ) - 1 ≤ 1/2^320 := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith [(abs_le.mp p).2]
    have w2 : (AsIfReal.Trig.piT : ℝ)/π - 1 ≤ 1/2^320 := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith [(abs_le.mp p).1]
    rw [abs_le]; constructor <;> linarith
  generalize log (2*(AsIfReal.Trig.piT : ℝ)) = l at *
  have x := abs_sub_le (l*2^150) ((m.c.headD 0 : ℤ) : ℝ) ((root*2^11 : ℕ) : ℝ)
  have y : |l - 2*root/2^140| ≤ 2/2^139 - 1/2^320 := by
    have : |l*2^150 - ((root*2^11 : ℕ) : ℝ)| ≤ 2^11 := by push_cast at *; linarith
    rw [show l*2^150 - ((root*2^11 : ℕ) : ℝ) = (l - 2*root/2^140)*2^150 by push_cast; ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^150)] at this
    have : |l - 2*root/2^140| ≤ 2^11/2^150 := by rwa [le_div_iff₀ (by positivity)]
    refine this.trans ?_
    norm_num
  rw [abs_le] at *
  constructor <;> linarith [d.1, d.2, y.1, y.2]

/-- The constant and the linear part. -/
theorem base_near (hP : P ≤ 139) (hN : 0 < N) (hv : |v| ≤ 1) :
    Near P ⟨[((root*2^P/2^140 : ℕ) : ℤ) - (A:ℤ)*2^P/(N:ℤ), -H*2^P/(N:ℤ)], 4⟩ v (log (2*π)/2 - ((A:ℝ) + H*v)/N) := by
  have p0 : (0:ℝ) < 2^P := by positivity
  have r := root_near
  have r1 := floor_near ((root*2^P : ℕ) : ℤ) (m := 2^140) (by positivity)
  have r2 := floor_near ((A:ℤ)*2^P) hN
  have r3 := floor_near (-H*2^P) hN
  have pp : (2:ℝ)^P/2^139 ≤ 1 := by rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hP
  have r : |log (2*π)/2*2^P - root*2^P/2^140| ≤ 1 := by
    rw [show log (2*π)/2*2^P - root*2^P/2^140 = (log (2*π)/2 - root/2^140)*2^P by ring, abs_mul, abs_of_pos p0]
    calc _ ≤ 1/2^139*(2:ℝ)^P := by gcongr
      _ = (2:ℝ)^P/2^139 := by ring
      _ ≤ 1 := pp
  unfold Near
  simp only [ev]
  have cast : (((root*2^P : ℕ) : ℤ)/((2^140 : ℕ) : ℤ)) = ((root*2^P/2^140 : ℕ) : ℤ) := by push_cast; rfl
  rw [cast] at r1
  have r4 : |v*(((-H*2^P : ℤ):ℝ)/N - ((-H*2^P/(N:ℤ) : ℤ):ℝ))| ≤ 1*1 := by
    rw [abs_mul]; exact mul_le_mul hv r3 (abs_nonneg _) (by norm_num)
  generalize ((root*2^P/2^140 : ℕ) : ℤ) = c1 at *
  generalize (A:ℤ)*2^P/(N:ℤ) = c2 at *
  generalize -H*2^P/(N:ℤ) = c3 at *
  push_cast at *
  rw [mul_zero, add_zero, show (log (2*π)/2 - ((A:ℝ) + H*v)/N)*2^P - ((c1:ℝ) - c2 + v*c3) =
    (log (2*π)/2*2^P - root*2^P/2^140) + (root*2^P/2^140 - c1) - (A*2^P/N - c2) + v*(-H*2^P/N - c3) by ring]
  rw [abs_le] at *
  constructor <;> linarith [r.1, r.2, r1.1, r1.2, r2.1, r2.2, r4.1, r4.2]

theorem big_sound (hL : Two P L) (hP : P ≤ 139) (hN : 0 < N) (hA : 0 < A) {s : ℕ} {f : Model → Bool} (h : bigF P K L s N H A f = true) :
    2*|H| ≤ (A:ℤ) ∧ ∃ m, f m = true ∧ Fit P N H A lgam m := by
  unfold bigF at h
  simp only [forceNat_eq, forceInt_eq, recipF_eq, logOfF_eq, tiltF_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, ⟨h2, h3⟩, h⟩ := h
  have hH := half_abs h1
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have p0 : (0:ℝ) < 2^P := by positivity
  obtain ⟨m, h, hm⟩ := ser_sound (x := fun v => (N:ℝ)/(A + H*v))
    (y := fun v => lgam (((A:ℝ) + H*v)/N) - ((((A:ℝ) + H*v)/N - 1/2)*log (((A:ℝ) + H*v)/N) - ((A:ℝ) + H*v)/N + log (2*π)/2)) (fun v hv => by
      have y := line_pos hA hH hv
      refine ⟨(recip_near hA hH hv).1, by positivity, ?_⟩
      have := stirling_near (spot_pos hN hA hH hv)
      rw [one_div_div] at this
      unfold approx at this
      rw [one_div_div] at this
      convert this using 2; ring) h
  refine ⟨hH, _, h, fun v hv => ?_⟩
  have l := logOf_near (K := K) hv hL hN hA hH h2 h3
  have a := line_near (a := (2*A : ℕ) - (N:ℤ)) (b := 2*H) (d := 2*N) (by omega) hv l
  have c := base_near (N := N) (H := H) (A := A) hP hN hv
  have := (a.add c).add (hm v hv)
  convert this using 1
  push_cast
  field_simp
  ring

/-! ### The recurrence -/

theorem lgam_steps {x : ℝ} (hx : 0 < x) (n : ℕ) : lgam x = lgam (x+n) - ∑ j ∈ Finset.range n, log (x+j) := by
  have := Real.log_prod (s := Finset.range n) (f := fun j : ℕ => x + (j:ℝ)) fun j _ => by positivity
  rw [lgam_shift hx, this]; ring

theorem lgamF_sound (hL : Two P L) (hP : P ≤ 139) (hN : 0 < N) (hA : 0 < A) (hH : 2*|H| ≤ (A:ℤ)) {n s : ℕ} {f : Model → Bool}
    (h : lgamF P K L n s N H A f = true) : ∃ m, f m = true ∧ Fit P N H A lgam m := by
  unfold lgamF at h
  rw [forceNat_eq] at h
  obtain ⟨-, r, h, hr⟩ := big_sound hL hP hN (by omega) h
  obtain ⟨m, h, hm⟩ := logs_sound hL hN n hA (q := fun v => lgam ((((A+n*N : ℕ):ℝ) + H*v)/N)) hr h
  refine ⟨m, h, fun v hv => ?_⟩
  convert hm v hv using 1
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lgam_steps (spot_pos hN hA hH hv) n]
  congr 2; push_cast; field_simp; ring

/-! ### The generators -/

theorem fit_neg {F : ℝ → ℝ} {m : Model} (h : Fit P N H A F m) : Fit P N H A (fun x => -F x) ((⟨[], 0⟩ : Model).axpy (-1) m) := fun v hv => by
  have := (const_near0 (P := P) (v := v) (y := 0) (e := 0) (by simp)).axpy (-1) (h v hv)
  convert this using 1; push_cast; ring

/-- The number `1 - x`, and the sum with an integer. -/
theorem flip (hN : 0 < N) {c B : ℕ} (e : A + B = c*N) : ((B:ℝ) + (-H : ℤ)*v)/N = c - ((A:ℝ) + H*v)/N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have e : (A:ℝ) + B = c*N := by exact_mod_cast e
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff N0.ne']; push_cast; linarith

theorem posG_models (hL : Two P L) (hP : P ≤ 139) (n s : ℕ) : Models P (posG P K L n s) lgam := by
  intro N H A f hN hA h
  unfold posG at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  exact lgamF_sound hL hP hN hA (by rw [abs_of_nonneg (by omega)]; omega) h.2

/-- The function below 0, for `0 < a < 1`. -/
noncomputable def left (a : ℝ) : ℝ := lgam (1-a) - log a

theorem negG_models (hL : Two P L) (hP : P ≤ 139) (n s : ℕ) : Models P (negG P K L n s) left := by
  intro N H A f hN hA h
  unfold negG at h
  simp only [forceNat_eq, forceInt_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨r, h, hr⟩ := lgamF_sound hL hP hN (by omega) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega) h
  obtain ⟨-, l, h, hl⟩ := ln_sound hL hN hA h
  refine ⟨_, h, fun v hv => ?_⟩
  have := (hr v hv).axpy (-1) (hl v hv)
  rw [flip hN (c := 1) (by omega : A + (N-A) = 1*N)] at this
  convert this using 1
  unfold left; push_cast; ring

/-- The poles of the function between two integers. -/
noncomputable def pole (r : ℝ) : ℝ := -log r - log (1-r)

theorem poleG_models (hL : Two P L) : Models P (poleG P K L) pole := by
  intro N H A f hN hA h
  unfold poleG at h
  simp only [forceNat_eq, forceInt_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨-, a, h, ha⟩ := ln_sound hL hN hA h
  obtain ⟨-, b, h, hb⟩ := ln_sound hL hN (by omega) h
  refine ⟨_, h, fun v hv => ?_⟩
  have := (fit_neg ha v hv).axpy (-1) (hb v hv)
  rw [flip hN (c := 1) (by omega : A + (N-A) = 1*N)] at this
  convert this using 1
  unfold pole; push_cast; ring

/-- The smooth part between two integers. -/
noncomputable def ring' (r : ℝ) : ℝ := lgam (1+r) + lgam (2-r)

theorem raise (hN : 0 < N) : (((N+A : ℕ):ℝ) + H*v)/N = 1 + ((A:ℝ) + H*v)/N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  push_cast; field_simp; ring

theorem ringG_models (hL : Two P L) (hP : P ≤ 139) (n s : ℕ) : Models P (ringG P K L n s) ring' := by
  intro N H A f hN hA h
  unfold ringG at h
  simp only [forceNat_eq, forceInt_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  obtain ⟨a, h, ha⟩ := lgamF_sound hL hP hN (by omega) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast h1) h
  obtain ⟨b, h, hb⟩ := lgamF_sound hL hP hN (by omega) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega) h
  refine ⟨_, h, fun v hv => ?_⟩
  have := (ha v hv).add (hb v hv)
  rw [flip hN (c := 2) (by omega : A + (2*N-A) = 2*N), raise hN] at this
  convert this using 1
  unfold ring'; push_cast; ring

theorem leftG_models (hL : Two P L) (hP : P ≤ 139) (n s : ℕ) : Models P (leftG P K L n s) (fun a => -lgam (1+a)) := by
  intro N H A f hN hA h
  unfold leftG at h
  simp only [forceNat_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨a, h, ha⟩ := lgamF_sound hL hP hN (by omega) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast h1) h
  refine ⟨_, h, fun v hv => ?_⟩
  have := fit_neg ha v hv
  rwa [raise hN] at this

/-- The polynomial with the coefficients `l/2^Q`, the last one first, continued from `q`. -/
noncomputable def polyR (Q : ℕ) (x : ℝ) : List ℤ → ℝ → ℝ
  | [], q => q
  | c::l, q => polyR Q x l (c/2^Q + x*q)

theorem poly_sound {Q d : ℕ} (hd : 0 < d) {a b : ℤ} {l : List ℤ} {p : Model} {q : ℝ → ℝ} (hp : ∀ v : ℝ, |v| ≤ 1 → Near P p v (q v))
    {f : Model → Bool} (h : polyF P Q a b d l p f = true) :
    ∃ m, f m = true ∧ ∀ v : ℝ, |v| ≤ 1 → Near P m v (polyR Q ((a + b*v)/d) l (q v)) := by
  induction l generalizing p q with
  | nil => exact ⟨p, h, hp⟩
  | cons c l ih =>
    unfold polyF at h
    simp only [tiltF_eq, forceNat_eq, forceInt_eq, addF_eq] at h
    exact ih (fun v hv => (const_near (v := v) (P := P) (n := c) (d := 2^Q) (by positivity)).add (line_near hd hv (hp v hv))) (by push_cast at h ⊢; exact h) |>.imp
      fun m hm => ⟨hm.1, fun v hv => by simpa [polyR] using hm.2 v hv⟩

/-- Close to 0. -/
theorem smallG_models (hL : Two P L) {neg : Bool} {Q : ℕ} {R : List ℤ}
    (ref : ∀ x : ℝ, |x| ≤ 1/128 → |lgam (1+x) - polyR Q x R 0| ≤ 1/2^80) :
    Models P (smallG P K L neg Q R) (fun x => -log x + lgam (1 + (if neg then -x else x))) := by
  intro N H A f hN hA h
  unfold smallG at h
  simp only [forceNat_eq, forceInt_eq, modelAxpyF_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨hH, l, h, hl⟩ := ln_sound hL hN hA h
  obtain ⟨p, h, hp⟩ := poly_sound (q := fun _ => 0) hN (fun v _ => const_near0 (by simp)) h
  refine ⟨_, h, fun v hv => ?_⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have x0 := spot_pos hN hA hH hv
  have x1 : ((A:ℝ) + (H:ℤ)*v)/N ≤ 1/128 := by
    rw [div_le_iff₀ N0]
    have h1 : (128:ℝ)*(A+H) ≤ N := by exact_mod_cast h1
    have : (H:ℝ)*v ≤ H*1 := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (Nat.cast_nonneg _)
    rw [Int.cast_natCast]; linarith
  have e : (((cond neg (-(A:ℤ)) A : ℤ):ℝ) + ((cond neg (-(H:ℤ)) H : ℤ):ℝ)*v)/N = if neg then -(((A:ℝ) + (H:ℤ)*v)/N) else ((A:ℝ) + (H:ℤ)*v)/N := by
    (cases neg <;> simp); ring
  have q := hp v hv
  rw [e] at q
  have w := ref (if neg then -(((A:ℝ) + (H:ℤ)*v)/N) else ((A:ℝ) + (H:ℤ)*v)/N) (by
    split
    · rw [abs_neg, abs_of_pos x0]; exact x1
    · rw [abs_of_pos x0]; exact x1)
  dsimp only
  generalize (if neg then -(((A:ℝ) + (H:ℤ)*v)/N) else ((A:ℝ) + (H:ℤ)*v)/N) = y at *
  have r : Near P ⟨[], 2^P/2^80 + 1⟩ v (lgam (1+y) - polyR Q y R 0) := by
    refine const_near0 ?_
    have f := floor_le' (2^P) (2^80) (by positivity)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at f
    rw [Nat.cast_add, Nat.cast_one]
    calc _ ≤ 1/2^80*2^P := mul_le_mul_of_nonneg_right w (by positivity)
      _ = (2:ℝ)^P/2^80 := by ring
      _ ≤ _ := f
  have := (q.axpy (-1) (hl v hv)).add r
  convert this using 1
  push_cast; ring

end AsIfReal.Lgamma
