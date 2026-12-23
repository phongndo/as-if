import AsIfReal.Normcdf
import AsIf.MathCore.Gelu1All

/-!
**The C function `as_if_geluf_cr` rounds `x*Φ(x)` correctly for every binary32 input**, where `Φ` is the distribution
function of the standard normal distribution.
-/

set_option autoImplicit false

namespace AsIfReal
open Real MeasureTheory Set

/-- The Gaussian error linear unit. -/
noncomputable def gelu (x : ℝ) : ℝ := x*normcdf x

end AsIfReal

namespace AsIfReal.Gelu
open AsIf AsIf.Gelu AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Poly Real Set Softsign AsIfReal.Erf AsIfReal.Normcdf
open AsIf.Grid hiding root
open AsIf.Erf (Many Band Piece chain chain_spec horner headT segT segNo wordOf inside)
open AsIf.Ncdf (rootInv arg headErf segErf halfSq tailArg crossWord specials)
open AsIfReal.Erff (code_real wordOf_eq)
open AsIfReal.Erfcf (erf_half erf_three erfc_small seg_last)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The function on both sides -/

/-- The magnitude of `gelu (∓a)`. -/
noncomputable def area (neg : Bool) (a : ℝ) : ℝ := a*side neg a
def sg (neg : Bool) : ℝ := cond neg (-1) 1

theorem gelu_area (neg : Bool) (a : ℝ) : gelu (cond neg (-a) a) = sg neg*area neg a := by
  rw [gelu, normcdf_side, area, sg]
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring

theorem side_pos (neg : Bool) {a : ℝ} (a0 : 0 ≤ a) : 0 < side neg a ∧ side neg a ≤ 1 := by
  have p := tail_pos a
  have s2 := two_pos'
  have q : tailAt 1 root a ≤ 1/2 := by
    have : 0 ≤ erf (a/√2) := by rw [← erf_zero]; exact erf_strictMono.monotone (by positivity)
    rw [tail_half, erfc]; linarith
  cases neg <;> simp only [side, Bool.cond_true, Bool.cond_false] <;> constructor <;> linarith

theorem area_deriv (x : ℝ) : HasDerivAt (fun x => x*tailAt 1 root x) (root*exp (-(((1:ℕ):ℝ)*x^2)/2)*(mills 1 x - x)) x := by
  have h := hasDerivAt_tail (c := 1) (by norm_num) 0 x
  have e (x : ℝ) : bell 1 0 x = exp (-(((1:ℕ):ℝ)*x^2)/2) := by unfold bell; congr 1; push_cast; ring
  simp only [e] at h
  refine ((hasDerivAt_id x).mul (h.const_mul root)).congr_deriv ?_
  simp only [id]; ring

/-- The function `a*Φ(-a)` increases while the Mills ratio is above `a`. -/
theorem area_up {y : ℝ} (h : y ≤ mills 1 y) : MonotoneOn (fun x => x*tailAt 1 root x) (Icc 0 y) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have a := mills_anti (c := 1) (by norm_num) (show t ∈ Ici (0:ℝ) from ht.1.le) (show y ∈ Ici (0:ℝ) from (ht.1.trans ht.2).le) ht.2.le
  rw [(area_deriv t).deriv]
  exact mul_nonneg (mul_nonneg root_pos (exp_pos _).le) (by linarith [ht.2])

theorem area_down {y : ℝ} (y0 : 0 ≤ y) (h : mills 1 y ≤ y) : AntitoneOn (fun x => x*tailAt 1 root x) (Ici y) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici y) (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  have t0 : y < t := ht
  have a := mills_anti (c := 1) (by norm_num) (show y ∈ Ici (0:ℝ) from y0) (show t ∈ Ici (0:ℝ) from y0.trans t0.le) t0.le
  rw [(area_deriv t).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg root_pos (exp_pos _).le) (by linarith)

/-- One of the ends of an interval has the least value. -/
theorem area_least (neg : Bool) {u v w : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ w) :
    area neg u ≤ area neg v ∨ area neg w ≤ area neg v := by
  cases neg with
  | false =>
    left
    have a := tail_anti uv
    have p := (side_pos false u0).1.le
    have q : side false u ≤ side false v := by simp only [side, Bool.cond_false]; linarith
    exact mul_le_mul uv q p (u0.trans uv)
  | true =>
    rcases le_total v (mills 1 v) with h | h
    · exact .inl (area_up h ⟨u0, uv⟩ ⟨u0.trans uv, le_rfl⟩ uv)
    · exact .inr (area_down (u0.trans uv) h (mem_Ici.mpr le_rfl) (show w ∈ Ici v from vw) vw)

theorem quarter_low : 3/4 ≤ mills 1 (3/4) := by
  have h := (ratio_near (c := 1) (.inl rfl) (i := 24) (by decide)).2 (by decide)
  have k : 3*2^108 + 2^24 ≤ ratioAt 1 24 := by decide +kernel
  have k : ((3*2^108 + 2^24 : ℕ) : ℝ) ≤ ratioAt 1 24 := by exact_mod_cast k
  have h := (abs_le.mp h).1
  rw [show ((24:ℕ):ℝ)/32 = 3/4 by norm_num] at h
  have k : (3*2^108 + 2^24)/2^110 ≤ (ratioAt 1 24 : ℝ)/2^110 := div_le_div_of_nonneg_right (by push_cast at k; linarith) (by positivity)
  norm_num at *; linarith

theorem quarter_tail : tailAt 1 root (3/4) ≤ 1/4 := by
  have s2 := two_pos'
  have l := two_low
  have u := two_high
  have x0 : 0.5303 ≤ 3/4/√2 := by rw [le_div_iff₀ s2]; norm_num at *; linarith
  have h := (abs_le.mp (erf_linear (x := 0.5303) (by norm_num))).1
  have m : erf 0.5303 ≤ erf (3/4/√2) := erf_strictMono.monotone x0
  have f := factor_ge
  have F0 := factor_pos
  rw [tail_half, erfc]
  generalize 2/√π = F at *
  norm_num at *; linarith

/-- The exponent of the values from 3/4 to 1. -/
theorem area_top {v : ℝ} (lo : 3/4 ≤ v) (hi : v ≤ 1) : area true v ≤ 1/4 := by
  have a := (tail_anti lo).trans quarter_tail
  have p := tail_pos v
  calc v*tailAt 1 root v ≤ 1*(1/4) := mul_le_mul hi a p.le (by norm_num)
    _ = _ := by norm_num

theorem area_small {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (h : v ≤ 3/4) : area true u ≤ area true v :=
  area_up quarter_low ⟨u0, uv.trans h⟩ ⟨u0.trans uv, h⟩ uv

theorem area_large {u v : ℝ} (u1 : 1 ≤ u) (uv : u ≤ v) : area true v ≤ area true u := by
  have u0 : 0 < u := by linarith
  have m := mills_le (c := 1) (by norm_num) u0
  refine area_down u0.le (m.trans ?_) (mem_Ici.mpr le_rfl) (show v ∈ Ici u from uv) uv
  rw [Nat.cast_one, one_mul, div_le_iff₀ u0]; nlinarith

/-! ### The polynomials -/

theorem ev_times (o : ℕ) (L : List ℤ) (t : ℝ) : ev (times o L) t = (o+t)*ev L t := by
  rw [AsIf.Gelu.times, ev_plus, ev_scaled, ev]; push_cast; ring

/-- The polynomial of a patch, within `m*2^-77` of the unit of `side`. -/
theorem bell_line {neg : Bool} {i g m : ℕ} (hi : i ≤ limOf 1) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5))
    (m2 : m ≤ (i+1)*2^(g-5)) :
    |m*side neg ((m:ℝ)/2^g) - (eval (bellLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ)/2^(sideScale 1 i g)| ≤
      m*((((2^(tailScale g-77) : ℕ) : ℤ) : ℝ)/2^(sideScale 1 i g)) := by
  have h := side_line (neg := neg) hi hg m1 m2
  have e : ((eval (bellLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℤ) : ℝ) =
      m*(eval (sideLine neg 1 rootInv i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℤ) := by
    rw [← ev_int, ← ev_int, bellLine, ev_times]; push_cast; ring
  rw [e, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)

/-- The value at a listed input. -/
theorem bell_inside {neg : Bool} {i g m : ℕ} {y : W} (hi : i ≤ limOf 1) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5))
    (m2 : m ≤ (i+1)*2^(g-5)) (m3 : m ≤ 2^24)
    (h : inside (sideScale 1 i g+g) (eval (bellLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ))) (2^(tailScale g-53) : ℕ) y.toNat = true) :
    Nearest (area neg ((m:ℝ)/2^g)) y := by
  refine inside_nearest h ?_
  have l := bell_line (neg := neg) hi hg m1 m2
  generalize (eval (bellLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ) = S at *
  have P : (0:ℝ) < 2^g := by positivity
  have Q : (0:ℝ) < 2^(sideScale 1 i g) := by positivity
  have m3 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m3
  have T : tailScale g-53 = tailScale g-77+24 := by unfold tailScale; omega
  rw [T, pow_add 2 (sideScale 1 i g) g, area, show (m:ℝ)/2^g*side neg ((m:ℝ)/2^g) - S/(2^(sideScale 1 i g)*2^g) =
    (m*side neg ((m:ℝ)/2^g) - S/2^(sideScale 1 i g))/2^g by field_simp, abs_div, abs_of_pos P, ← div_div]
  refine div_le_div_of_nonneg_right (l.trans ?_) P.le
  rw [mul_div_assoc', pow_add]
  refine div_le_div_of_nonneg_right ?_ Q.le
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (m3.trans (by norm_num)) (by positivity)

theorem bellAt_nearest {neg : Bool} {i g m : ℕ} {y : W} (h : bellAt neg i g m y = true) (hi : i ≤ limOf 1)
    (hg : 5 ≤ g) (m3 : m ≤ 2^24) : Nearest (area neg ((m:ℝ)/2^g)) y := by
  obtain ⟨m1, m2, h⟩ := bellAt_spec h
  exact bell_inside hi hg m1 m2 m3 h

/-- The units of the pieces. -/
theorem unit_back (g : ℕ) (v : ℝ) : (2:ℝ)^((24:ℤ)-g)*(2^g/2^24*v) = v := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, show ((24:ℤ)) = ((24:ℕ):ℤ) by rfl, zpow_natCast]; field_simp

theorem shaped_spec {g : ℕ} {u : Piece} (h : shaped true g u = true) :
    4*u.band.last ≤ 3*2^g ∨ g ≤ 23 ∨ (g = 24 ∧ 3*2^g ≤ 4*u.band.lo ∧ u.j = 3) := by
  simp only [shaped, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  tauto

theorem area_rise {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) : area false u ≤ area false v := by
  have t := tail_anti uv
  have q : side false u ≤ side false v := by simp only [side, Bool.cond_false]; linarith
  exact mul_le_mul uv q (side_pos false u0).1.le (u0.trans uv)

/-- The values of the piece, in its units. -/
noncomputable def unit (neg : Bool) (g k : ℕ) : ℝ := 2^g/2^24*area neg ((k:ℝ)/2^g)

/-- The largest value of a piece. -/
theorem shaped_most {neg : Bool} {g m : ℕ} {u : Piece} (h : shaped neg g u = true) (b0 : 2^23 ≤ u.band.lo) (b1 : u.band.last < 2^24)
    (lo : u.band.lo ≤ m) (hi : m ≤ u.band.last) :
    unit neg g m ≤ unit neg g u.band.lo ∨ unit neg g m ≤ unit neg g u.band.last ∨ unit neg g m*2^u.j ≤ 2 := by
  have P : (0:ℝ) < 2^g := by positivity
  have F : (0:ℝ) ≤ 2^g/2^24 := by positivity
  have l : (u.band.lo:ℝ) ≤ m := by exact_mod_cast lo
  have k : (m:ℝ) ≤ u.band.last := by exact_mod_cast hi
  have a : (u.band.lo:ℝ)/2^g ≤ (m:ℝ)/2^g := by gcongr
  have b : (m:ℝ)/2^g ≤ (u.band.last:ℝ)/2^g := by gcongr
  have a0 : 0 ≤ (u.band.lo:ℝ)/2^g := by positivity
  cases neg with
  | false => exact .inr (.inl (mul_le_mul_of_nonneg_left (area_rise (a0.trans a) b) F))
  | true =>
    rcases shaped_spec h with h | h | ⟨rfl, h, j3⟩
    · have h : (4:ℝ)*u.band.last ≤ 3*2^g := by exact_mod_cast h
      exact .inr (.inl (mul_le_mul_of_nonneg_left (area_small (a0.trans a) b (by rw [div_le_iff₀ P]; linarith)) F))
    · have b0 : (2:ℝ)^23 ≤ u.band.lo := by exact_mod_cast b0
      have : (2:ℝ)^g ≤ 2^23 := pow_le_pow_right₀ (by norm_num) h
      exact .inl (mul_le_mul_of_nonneg_left (area_large (by rw [le_div_iff₀ P]; linarith) a) F)
    · right; right
      have h : (3:ℝ)*2^24 ≤ 4*u.band.lo := by exact_mod_cast h
      have b1 : (u.band.last:ℝ) ≤ 2^24 := by exact_mod_cast b1.le
      have top := area_top (v := (m:ℝ)/2^24) (by rw [le_div_iff₀ P]; linarith) (by rw [div_le_iff₀ P]; linarith)
      rw [unit, j3, div_self (by positivity), one_mul]
      linarith

theorem unit_least (neg : Bool) (g : ℕ) {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    unit neg g i ≤ unit neg g j ∨ unit neg g k ≤ unit neg g j := by
  have F : (0:ℝ) ≤ 2^g/2^24 := by positivity
  have a : (i:ℝ) ≤ j := by exact_mod_cast ij
  have b : (j:ℝ) ≤ k := by exact_mod_cast jk
  exact (area_least neg (u := (i:ℝ)/2^g) (v := (j:ℝ)/2^g) (w := (k:ℝ)/2^g) (by positivity) (by gcongr) (by gcongr)).imp
    (fun h => mul_le_mul_of_nonneg_left h F) (fun h => mul_le_mul_of_nonneg_left h F)

theorem unit_eq (neg : Bool) (g k : ℕ) : unit neg g k = k/2^24*side neg ((k:ℝ)/2^g) := by
  unfold unit area; field_simp

/-- **The inputs of a patch.** The error of the code is absolute, times the input. -/
theorem bell_nearest {neg : Bool} {sl fl g : ℕ} (g5 : 5 ≤ g) {tk : Many} (ts : tk.Sound) {p : Patch}
    (ok : bellClear tk neg sl fl g p = true)
    (i1 : p.i ≤ limOf 1) {hard : List W} {code : W → (W → Bool) → Bool}
    (runs : bellRuns neg g hard code p = true) {m : ℕ} (m1 : p.first ≤ m) (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W}
    (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true) {V : ℝ}
    (hV : |V - area neg ((m:ℝ)/2^g)| ≤ (m:ℝ)/2^g*((sl*((m:ℝ)/2^g) + fl)/2^60 - 1/2^77)) (N : Nearest V y) :
    Nearest (area neg ((m:ℝ)/2^g)) y := by
  obtain ⟨b0, b1, p1, p2, cover, ok⟩ := bellClear_spec ts ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, sh, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  by_cases skip : m ∈ u.band.skip
  · exact bell_inside i1 g5 (by omega) (by omega) (by omega) (sound _ (bellRuns_spec runs hu skip uh soft))
  have P : (0:ℝ) < 2^g := by positivity
  have Q : (0:ℝ) < 2^g/2^24 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((u.band.lo+u.band.n : ℕ) : ℝ) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have near (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :
      |ev (bellLine neg p.i g) (((k:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(sideScale 1 p.i g+24) - unit neg g k| ≤ M/2^24*(1/2^77) := by
    have l := bell_line (neg := neg) i1 g5 (m := k) (by omega) (by omega)
    have s := line_small p.i g
    have kM : (k:ℝ) ≤ M := by rw [hM]; exact_mod_cast k2.le
    rw [ev_int, abs_sub_comm, unit_eq, pow_add, show (k:ℝ)/2^24*side neg ((k:ℝ)/2^g) -
      (eval (bellLine neg p.i g) ((k:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ)) : ℝ)/(2^(sideScale 1 p.i g)*2^24) =
      (k*side neg ((k:ℝ)/2^g) - (eval (bellLine neg p.i g) ((k:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ)) : ℝ)/2^(sideScale 1 p.i g))/2^24 by
        field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^24), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (l.trans (mul_le_mul kM s (by positivity) M0)) (by positivity)
  have back (v : ℝ) := unit_back g v
  rw [← back V] at N
  rw [← back (area neg _)]
  have mM : (m:ℝ) ≤ M := by rw [hM]; exact_mod_cast uh.le
  refine fine_between ok (f := unit neg g) near (e2 := M/2^24*((sl*(M/2^g) + fl)/2^60 - 1/2^77)) ?_ ul uh skip
    (unit_least neg g ul (by unfold Band.last; omega)) (shaped_most sh (by omega) (by unfold Band.last; omega) ul (by unfold Band.last; omega)) ?_ N
  · rw [ug]
    have fl' := Nat.lt_div_mul_add (a := (sl*(u.band.lo+u.band.n) + fl*2^g)*(u.band.lo+u.band.n)) (b := 2^24) (by positivity)
    have fl' : ((((sl*(u.band.lo+u.band.n) + fl*2^g)*(u.band.lo+u.band.n) : ℕ)) : ℝ) ≤
        ((bellNeed sl fl g (u.band.lo+u.band.n) : ℕ) : ℝ)*2^24 := by
      unfold bellNeed
      have : (sl*(u.band.lo+u.band.n) + fl*2^g)*(u.band.lo+u.band.n) ≤
        ((sl*(u.band.lo+u.band.n) + fl*2^g)*(u.band.lo+u.band.n)/2^24 + 1)*2^24 := by
          generalize (sl*(u.band.lo+u.band.n) + fl*2^g)*(u.band.lo+u.band.n) = X at fl' ⊢; omega
      exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hM] at fl'
    rw [show M/2^24*(1/2^77) + M/2^24*((sl*(M/2^g) + fl)/2^60 - 1/2^77) = (sl*M + fl*2^g)*M/2^24/2^(60+g) by
      rw [pow_add]; field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rwa [div_le_iff₀ (by positivity)]
  · rw [unit, ← mul_sub, abs_mul, abs_of_pos Q]
    have pos : 0 ≤ (sl*((m:ℝ)/2^g) + fl)/2^60 - 1/2^77 := by
      have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hV) (by positivity)
    calc _ ≤ 2^g/2^24*((m:ℝ)/2^g*((sl*((m:ℝ)/2^g) + fl)/2^60 - 1/2^77)) := mul_le_mul_of_nonneg_left hV Q.le
      _ = (m:ℝ)/2^24*((sl*((m:ℝ)/2^g) + fl)/2^60 - 1/2^77) := by field_simp
      _ ≤ _ := by gcongr

/-- **The inputs of a patch of the tail**, with a relative error. -/
theorem fall_nearest {base g : ℕ} (g5 : 5 ≤ g) (g23 : g ≤ 23) (hb : base ≤ 2^10) {tk : Many} (ts : tk.Sound) {p : Patch}
    (ok : fallClear tk base g p = true)
    (i1 : p.i ≤ limOf 1) {hard : List W} {code : W → (W → Bool) → Bool}
    (runs : bellRuns true g hard code p = true) {m : ℕ} (m1 : p.first ≤ m) (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W}
    (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true) {V : ℝ}
    (hV : |V - area true ((m:ℝ)/2^g)| ≤ ((base+5*2^p.e : ℕ) : ℝ)/2^48*area true ((m:ℝ)/2^g)) (N : Nearest V y) :
    Nearest (area true ((m:ℝ)/2^g)) y := by
  obtain ⟨b0, b1, e7, -, p1, p2, cover, ok⟩ := fallClear_spec ts ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  by_cases skip : m ∈ u.band.skip
  · exact bell_inside i1 g5 (by omega) (by omega) (by omega) (sound _ (bellRuns_spec runs hu skip uh soft))
  have P : (0:ℝ) < 2^g := by positivity
  have E : (0:ℝ) < 2^(gaussAt 1 p.i).2 := by positivity
  have Q : (0:ℝ) < 2^g/2^24*2^(gaussAt 1 p.i).2 := by positivity
  have back (v : ℝ) : (2:ℝ)^((24:ℤ)-g-((gaussAt 1 p.i).2 : ℤ))*(2^g/2^24*2^(gaussAt 1 p.i).2*v) = v := by
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, show ((24:ℤ)) = ((24:ℕ):ℤ) by rfl, zpow_natCast]
    field_simp
  rw [← back V] at N
  rw [← back (area true _)]
  have e10 : base+5*2^p.e ≤ 2^20 := by
    have : 2^p.e ≤ 2^7 := Nat.pow_le_pow_right (by decide) e7
    omega
  refine rel_nearest (by unfold tailScale; omega) ug g5 (by omega) e10 ok
    (F := fun k => 2^g/2^24*2^(gaussAt 1 p.i).2*area true ((k:ℝ)/2^g)) (fun k k1 k2 => ?_) (fun i j i0 ij _ => ?_) ul uh skip
    (mul_nonneg Q.le (mul_nonneg (by positivity) (side_pos true (by positivity)).1.le)) ?_ N
  · have l := Erf.line_near (c := 1) (.inl rfl) root_near root_pos root_two i1 g5 (m := k) (by omega) (by omega)
    have k4 : (k:ℝ)/2^24 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k ≤ 2^24)
    rw [fallLine, ev_times, pow_add, show (((p.i*2^(g-5) : ℕ) : ℝ) + (((k:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)) = k by push_cast; ring]
    change |_ - 2^(gaussAt 1 p.i).2*tailAt 1 root _| ≤ _ at l
    generalize ev (tailLine 1 rootInv p.i g) _ = S at *
    rw [show k*S/(2^(tailScale g)*2^24) - 2^g/2^24*2^(gaussAt 1 p.i).2*area true ((k:ℝ)/2^g) =
      (k:ℝ)/2^24*(S/2^(tailScale g) - 2^(gaussAt 1 p.i).2*tailAt 1 root ((k:ℝ)/2^g)) by
        rw [area, side, Bool.cond_true]; field_simp, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1*(1/2^77 : ℝ) := mul_le_mul k4 l (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · refine mul_le_mul_of_nonneg_left (area_large ?_ ?_) Q.le
    · have b0 : (2:ℝ)^23 ≤ i := by exact_mod_cast (by omega : 2^23 ≤ i)
      have : (2:ℝ)^g ≤ 2^23 := pow_le_pow_right₀ (by norm_num) g23
      rw [le_div_iff₀ P]; linarith
    · have : (i:ℝ) ≤ j := by exact_mod_cast ij
      gcongr
  · rw [← mul_sub, abs_mul, abs_of_pos Q]
    calc _ ≤ 2^g/2^24*2^(gaussAt 1 p.i).2*(((base+5*2^p.e : ℕ) : ℝ)/2^48*area true ((m:ℝ)/2^g)) := mul_le_mul_of_nonneg_left hV Q.le
      _ = _ := by ring

/-- The value and its approximation are too small for the least subnormal number. -/
theorem fall_small {eps i g m : ℕ} (h : fallGone eps i g m = true) (hi : i ≤ limOf 1) (hg : 5 ≤ g) (m3 : m ≤ 2^24) :
    (1+eps/2^48)*area true ((m:ℝ)/2^g) < 1/2^150 := by
  obtain ⟨m1, m2, h⟩ := fallGone_spec h
  have l := (abs_le.mp (bell_line (neg := true) hi hg m1 m2)).2
  generalize eval (bellLine true i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) = S at *
  have T : tailScale g-53 = tailScale g-77+24 := by unfold tailScale; omega
  have h : ((S:ℝ) + (((2^(tailScale g-77+24) : ℕ) : ℤ) : ℝ))*(2^48+eps)*2^150 < 2^(sideScale 1 i g)*2^g*2^48 := by
    rw [← pow_add, ← pow_add, ← T]; exact_mod_cast h
  have R : (m:ℝ)*(((2^(tailScale g-77) : ℕ) : ℤ) : ℝ) ≤ (((2^(tailScale g-77+24) : ℕ) : ℤ) : ℝ) := by
    have m3 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m3
    push_cast; rw [pow_add, mul_comm]; gcongr
  generalize (((2^(tailScale g-77) : ℕ) : ℤ) : ℝ) = R0 at *
  generalize (((2^(tailScale g-77+24) : ℕ) : ℤ) : ℝ) = R1 at *
  generalize sideScale 1 i g = T at *
  have P : (0:ℝ) < 2^T := by positivity
  have G : (0:ℝ) < 2^g := by positivity
  have v : (m:ℝ)*side true ((m:ℝ)/2^g) ≤ (S+R1)/2^T := by
    rw [le_div_iff₀ P]
    have l : (m:ℝ)*side true ((m:ℝ)/2^g) ≤ (S+m*R0)/2^T := by rw [add_div, mul_div_assoc]; linarith
    rw [le_div_iff₀ P] at l; linarith
  rw [area, div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ G]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (by positivity)) ?_
  rw [show (1+(eps:ℝ)/2^48)*((S+R1)/2^T) = (S+R1)*(2^48+eps)/(2^T*2^48) by field_simp, one_div, inv_mul_eq_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### Words with a sign -/

/-- The word has the sign of the input, and its magnitude is the nearest to `V`. -/
structure Out (neg : Bool) (V : ℝ) (w : W) : Prop where
  sign : 2^31 ≤ w.toNat ↔ neg = true
  near : Nearest V (w &&& 0x7fffffff#32)

theorem mag_low {w : W} (h : w.toNat < 2^31) : w &&& 0x7fffffff#32 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [show w &&& 0x7fffffff#32 = AsIf.Atan.mag w from rfl, AsIf.Atan.mag_toNat, Nat.mod_eq_of_lt h]

theorem out_of_rounds {neg : Bool} {V : ℝ} {w : W} (V0 : 0 < V) (h : Rounds (sg neg*V) w) : Out neg V w := by
  cases neg with
  | false =>
    rw [sg, Bool.cond_false, one_mul] at h
    rcases h with ⟨-, n⟩ | ⟨lt, -⟩
    · have top := n.1
      exact ⟨⟨fun c => by omega, fun c => by cases c⟩, by rw [mag_low (by omega)]; exact n⟩
    · linarith
  | true =>
    rw [sg, Bool.cond_true, neg_one_mul] at h
    rcases h with ⟨lt, -⟩ | ⟨-, s, n⟩
    · linarith
    · rw [neg_neg] at n
      exact ⟨⟨fun _ => rfl, fun _ => s⟩, n⟩

theorem Out.rounds {neg : Bool} {V : ℝ} {w : W} (V0 : 0 < V) (h : Out neg V w) : Rounds (sg neg*V) w := by
  obtain ⟨s, n⟩ := h
  cases neg with
  | false =>
    have low : w.toNat < 2^31 := by by_contra c; have := s.mp (by omega); cases this
    rw [mag_low low] at n
    rw [sg, Bool.cond_false, one_mul]
    exact .inl ⟨V0, n⟩
  | true =>
    rw [sg, Bool.cond_true, neg_one_mul]
    exact .inr ⟨by linarith, s.mpr rfl, by rwa [neg_neg]⟩

theorem sg_sq (neg : Bool) : sg neg*sg neg = 1 := by cases neg <;> norm_num [sg]
theorem sg_abs (neg : Bool) : |sg neg| = 1 := by cases neg <;> norm_num [sg]

/-- A sum in units of `2^-149`, rounded once. -/
theorem out_of_sum {neg : Bool} {S : ℤ} {V : ℝ} {w : W} (V0 : 0 < V) (e : (S:ℝ)/2^149 = sg neg*V)
    (code : w.toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0)) : Out neg V w := by
  have ne : S ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_div] at e
    have := congrArg (sg neg * ·) e
    rw [mul_zero, ← mul_assoc, sg_sq, one_mul] at this
    linarith
  have r := Expm1.rounds_code (S := S) (p := 0) (q := 0) (y := w) ne (by rw [Nat.pow_zero, Nat.mul_one]; exact code)
  rw [pow_zero, div_one, mul_one, e] at r
  exact out_of_rounds V0 r

theorem natAbs_eq (x : W) : ((val x).natAbs : ℝ) = |real x| * 2^149 := by
  unfold real
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), Nat.cast_natAbs, Int.cast_abs]; field_simp

/-- `asif_mc_rto_add3` rounds the exact sum. -/
theorem rto_out {neg : Bool} {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c) {V : ℝ} (V0 : 0 < V)
    (e : real a + real b + real c = sg neg*V) (small : 32*(|real b| + |real c|) ≤ |real a|) (top : |real a| ≤ 1) :
    Out neg V (asif_mc_rto_add3 a b c) := by
  have S : ((val a + val b + val c : ℤ) : ℝ)/2^149 = sg neg*V := by rw [← e]; unfold real; push_cast; ring
  have sm : 32*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs := by
    have : (32:ℝ)*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs := by
      rw [natAbs_eq, natAbs_eq, natAbs_eq, ← add_mul, ← mul_assoc]; gcongr
    exact_mod_cast this
  have a0 : val a ≠ 0 := by
    intro z
    rw [z] at sm
    have b0 : val b = 0 := by have : (0:ℤ).natAbs = 0 := rfl; omega
    have c0 : val c = 0 := by have : (0:ℤ).natAbs = 0 := rfl; omega
    rw [z, b0, c0, add_zero, add_zero, Int.cast_zero, zero_div] at S
    have := sg_abs neg
    have : |sg neg*V| = V := by rw [abs_mul, this, one_mul, abs_of_pos V0]
    rw [← S, abs_zero] at this
    linarith
  have lim : (val a).natAbs ≤ 2^240 := by
    have : ((val a).natAbs : ℝ) ≤ 2^240 := by
      rw [natAbs_eq]
      calc |real a| * 2^149 ≤ 1*2^149 := by gcongr
        _ ≤ _ := by norm_num
    exact_mod_cast this
  exact out_of_sum V0 S (AsIf.LogTools.rto_sum fa fb fc sm a0 lim).2.1

/-- The words of a normalized pair, added up. -/
theorem last_out {neg : Bool} {r : DF} (h : finite r.hi) (l : finite r.lo) {V : ℝ} (V0 : 0 < V) (e : dv r = sg neg*V) :
    Out neg V (last r) := by
  have S : ((val r.hi + val r.lo : ℤ) : ℝ)/2^149 = sg neg*V := by rw [← e]; unfold dv real; push_cast; ring
  have ne : val r.hi + val r.lo ≠ 0 := by
    intro z
    rw [z, Int.cast_zero, zero_div] at S
    have := sg_abs neg
    have : |sg neg*V| = V := by rw [abs_mul, this, one_mul, abs_of_pos V0]
    rw [← S, abs_zero] at this
    linarith
  exact out_of_sum V0 S (AsIf.LogTools.sum_code h l ne).1

theorem pair_negate {h l : W} (p : Exp.Pair h l) (pos : 0 < val h + val l) : Exp.Pair (fneg h) (fneg l) := by
  have nv (w : W) : val (fneg w) = -val w := neg_val w
  have fh : finite (fneg h) := finite_neg p.hi
  have fl : finite (fneg l) := finite_neg p.lo
  refine ⟨fh, fl, ?_⟩
  obtain ⟨c, top⟩ := AsIf.LogTools.sum_code p.hi p.lo (by omega)
  have d := (AsIf.LogTools.sum_code fh fl (by rw [nv, nv]; omega)).1
  rw [p.sum, ite_eq_right (by omega), Nat.add_zero] at c
  rw [nv, nv, show -val h + -val l = -(val h + val l) by omega, Int.natAbs_neg, ite_eq_left (by omega), ← c] at d
  apply BitVec.eq_of_toNat_eq
  rw [d, neg_code, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The scaling step rounds a negated pair once. -/
theorem scaled_out {r : DF} {k : W} (p : Exp.Pair r.hi r.lo) (lo : 1/2^20 ≤ dv r) (hi : dv r ≤ 4)
    (k1 : k.toInt.natAbs ≤ 512) : Out true (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 (negate r) k) := by
  have nv (w : W) : val (fneg w) = -val w := neg_val w
  have d : dv r = ((val r.hi + val r.lo : ℤ) : ℝ)/2^149 := by unfold dv real; push_cast; ring
  have r0 : 0 < dv r := lt_of_lt_of_le (by positivity) lo
  obtain ⟨S, hS⟩ : ∃ S, S = val r.hi + val r.lo := ⟨_, rfl⟩
  rw [← hS] at d
  have s0 : (2:ℤ)^100 ≤ S := by
    have : ((2^100 : ℤ) : ℝ) ≤ S := by
      rw [d, le_div_iff₀ (by positivity)] at lo; refine le_trans ?_ lo; norm_num
    exact_mod_cast this
  have s1 : S ≤ 2^200 := by
    have : (S:ℝ) ≤ ((2^200 : ℤ) : ℝ) := by
      rw [d, div_le_iff₀ (by positivity)] at hi; refine hi.trans ?_; norm_num
    exact_mod_cast this
  have q := pair_negate p (by omega)
  have T : val (fneg r.hi) + val (fneg r.lo) = -S := by rw [nv, nv, hS]; omega
  have c := AsIf.Hyp.scale_code (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) q (by rw [T]; omega) (by rw [T]; omega)
    (by omega) (by omega) (by omega)
  rw [T] at c
  have R := Expm1.rounds_code (S := -S) (by omega) c
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  refine out_of_rounds (by positivity) ?_
  rw [sg, Bool.cond_true, d, e]
  refine (congrArg (Rounds · _) ?_).mpr R
  push_cast; ring

/-! ### The arithmetic below 1/2 -/

theorem half_val : finite (0x3f000000#32 : W) ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel

theorem half_word {w : W} (fw : finite w) (h : 2 ∣ val w) :
    finite (fmul w 0x3f000000#32) ∧ real (fmul w 0x3f000000#32) = real w/2 := by
  obtain ⟨fc, vc⟩ := half_val
  obtain ⟨y, hy⟩ := h
  have fit : AsIf.EFT.Fits F y := by
    obtain ⟨m, e, eq, hm, -, he⟩ := mantissa fw
    have yy : (val w).natAbs = 2*y.natAbs := by rw [hy, Int.natAbs_mul]; rfl
    rcases Nat.eq_zero_or_pos e with rfl | e0
    · exact fits_of (m/2) 0 (by rw [Nat.pow_zero, Nat.mul_one]; rw [Nat.pow_zero, Nat.mul_one] at eq; omega) (by omega) (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e0
      refine fits_of m d ?_ hm.le (by omega)
      have k : m*2^(0+1+d) = 2*(m*2^d) := by rw [show 0+1+d = d+1 by omega, Nat.pow_succ 2 d]; ring
      rw [k] at eq; clear k
      generalize m*2^d = q at eq ⊢
      omega
  obtain ⟨f, v⟩ := mul_exact fw fc (y := y) (by rw [vc, hy]; ring) fit
  refine ⟨f, ?_⟩
  have v : val (fmul w 0x3f000000#32) = y := v
  unfold real
  rw [v, hy]; push_cast; ring

theorem signed_spec (neg : Bool) {w : W} (fw : finite w) : finite (signed neg w) ∧ real (signed neg w) = sg neg*real w ∧
    (val (signed neg w)).natAbs = (val w).natAbs := by
  cases neg with
  | false => exact ⟨fw, by rw [sg, Bool.cond_false, one_mul]; rfl, rfl⟩
  | true => exact ⟨finite_neg fw, by rw [sg, Bool.cond_true, neg_one_mul]; exact real_neg w,
      by rw [show val (signed true w) = -val w from neg_val w, Int.natAbs_neg]⟩

/-- Half of the input is exact. -/
theorem half_in {a : W} (ha : Mid a) (neg : Bool) : finite (fmul (signed neg a) 0x3f000000#32) ∧
    real (fmul (signed neg a) 0x3f000000#32) = sg neg*(real a/2) := by
  obtain ⟨f, r, n⟩ := signed_spec neg ha.fin
  have big : 2^24 ≤ (val a).natAbs := by
    rw [(val_code a).1, Nat.mod_eq_of_lt (by have := ha.hi; omega)]
    refine le_trans ?_ (value_le.mpr ha.lo)
    rw [show value F.n 0x32800000 = 2^123 by decide +kernel]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨g, s⟩ := half_word f (even_big f (by rw [n]; exact big))
  exact ⟨g, by rw [s, r]; ring⟩

theorem size_low {a : W} (ha : Mid a) (lo : 0x33000000 ≤ a.toNat) : 1/2^25 ≤ real a := by
  have l : value F.n 0x33000000 ≤ value F.n a.toNat := value_le.mpr lo
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at l
  have l : ((2^124 : ℕ) : ℝ) ≤ value F.n a.toNat := by exact_mod_cast l
  rw [← ha.real_eq] at l
  push_cast at l
  norm_num at *; linarith

theorem area_half (neg : Bool) (a : ℝ) : area neg a = a/2 + sg neg*(a/2*erf (a/√2)) := by
  rw [area, side_erf]
  cases neg <;> simp only [Normcdf.half, sg, Bool.cond_true, Bool.cond_false] <;> ring

theorem head_out {a : W} (ha : Mid a) (lo : 0x33000000 ≤ a.toNat) (neg : Bool) (h : a.toNat < 0x3f3504f3) :
    ∃ V, 0 < V ∧ Out neg V (headAdd (fmul (signed neg a) 0x3f000000#32) (headDelta a)) ∧
      |V - area neg (real a)| ≤ real a*(26600*real a/2^60 - 1/2^77) := by
  obtain ⟨o, near⟩ := ha.near
  obtain ⟨y0, y1, -⟩ := ha.quot
  have t1 := exact_below ha (k := 0) (by norm_num) h
  push_cast at t1
  obtain ⟨-, e, -, -, F⟩ := head_value o near y0 (by linarith)
  have A0 := size_low ha lo
  obtain ⟨fx, rx⟩ := half_in ha neg
  obtain ⟨fq, rq⟩ := half_in ha false
  rw [sg, Bool.cond_false, one_mul] at rq
  change finite (fmul a 0x3f000000#32) at fq
  change real (fmul a 0x3f000000#32) = _ at rq
  have ny := abs_le.mp near
  obtain ⟨A, hA⟩ : ∃ A, A = real a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = real a/√2 := ⟨_, rfl⟩
  rw [area_half, ← hy]
  rw [← hy] at e F y0 y1 ny
  rw [← hA] at rx rq y1 A0 ⊢
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have y2 : y ≤ 1/2*(1+1/2^40) := by norm_num at *; linarith
  have yA : y*A ≤ 70712/100000*(A*A) := by
    calc y*A ≤ (0.70712*A)*A := by gcongr
      _ = _ := by ring
  have yA' : y*A ≤ 1/2*(1+1/2^40)*A := by gcongr
  have p0 : 1/2^60 ≤ 1231/1000*y*(A/2) := by
    calc (1:ℝ)/2^60 ≤ 1231/1000*(1/2^27)*(1/2^25/2) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨G, d⟩ := mulf_fit F fq (Q := A/2) (by rw [rq, abs_of_pos (by positivity)]) p0 (by
    have := ha.size.2
    rw [← hA] at this
    norm_num at *; linarith)
  change Fit _ (headDelta a) at G
  change |dv (headDelta a) - _| ≤ _ at d
  rw [rq] at d
  have E : |dv (headDelta a) - A/2*erf y| ≤ 26292/2^60*(A*A) := by
    have t := abs_add_le (dv (headDelta a) - dv (headErf (arg a))*(A/2)) ((dv (headErf (arg a)) - erf y)*(A/2))
    rw [show dv (headDelta a) - dv (headErf (arg a))*(A/2) + (dv (headErf (arg a)) - erf y)*(A/2) = dv (headDelta a) - A/2*erf y by ring,
      abs_mul, abs_of_pos (show 0 < A/2 by positivity)] at t
    have s : |dv (headErf (arg a)) - erf y| * (A/2) ≤ 64200/2^60*y*(A/2) := by gcongr
    rw [show 64200/2^60*y*(A/2) = 32100/2^60*(y*A) by ring] at s
    rw [show 1231/1000*y*(A/2) = 1231/2000*(y*A) by ring] at d
    have sum (T1 T2 T3 yA0 AA : ℝ) (A0 : 0 ≤ AA) (t : T3 ≤ T1 + T2) (d : T1 ≤ (2+1/2^6)/2^48*(1231/2000*yA0)) (s : T2 ≤ 32100/2^60*yA0)
        (yA : yA0 ≤ 70712/100000*AA) : T3 ≤ 26292/2^60*AA := by linarith
    exact sum _ _ _ _ _ (mul_self_nonneg A) t d s yA
  have b1 := G.big
  have b2 := G.small
  rw [show 1231/1000*y*(A/2)*(1+1/2^19) = 1231/2000*(1+1/2^19)*(y*A) by ring] at b1 b2
  have b1 : |real (headDelta a).hi| ≤ 308/1000*A := by generalize y*A = yA0 at *; clear d F e E; norm_num [-abs_nonneg] at *; linarith
  have b2 : |real (headDelta a).lo| ≤ 1/2^24*A := by generalize y*A = yA0 at *; clear d F e E b1; norm_num [-abs_nonneg] at *; linarith
  have A1 : A ≤ 1 := by
    have : A = √2*y := by rw [hA, hy]; field_simp
    have := mul_le_mul_of_nonneg_right two_high yp.le
    norm_num at *; linarith
  have xa : |real (fmul (signed neg a) 0x3f000000#32)| = A/2 := by rw [rx, abs_mul, sg_abs, one_mul, abs_of_pos (by positivity)]
  obtain ⟨os, es⟩ := two_real fx G.hi (by rw [xa]; norm_num [-abs_nonneg] at *; linarith)
  unfold headAdd
  generalize asif_df_2sum (fmul (signed neg a) 0x3f000000#32) (headDelta a).hi = s at *
  have ss := os.small
  have D : dv (headDelta a) = real (headDelta a).hi + real (headDelta a).lo := rfl
  have b1' := abs_le.mp b1
  have b2' := abs_le.mp b2
  have ds : dv s = real s.hi + real s.lo := rfl
  have low : 19/100*A ≤ |real s.hi| := by
    have t1 := abs_add_le (dv s) (-real (headDelta a).hi)
    rw [abs_neg, show dv s + -real (headDelta a).hi = real (fmul (signed neg a) 0x3f000000#32) by rw [es]; ring, xa] at t1
    have t2 := abs_add_le (real s.hi) (real s.lo)
    rw [← ds] at t2
    clear ny d e E b1' b2' F G
    norm_num [-abs_nonneg] at *; linarith
  have high : |real s.hi| ≤ 1 := by
    have t1 := abs_add_le (real (fmul (signed neg a) 0x3f000000#32)) (real (headDelta a).hi)
    rw [← es, xa] at t1
    have t2 := abs_add_le (dv s) (-real s.lo)
    rw [abs_neg, show dv s + -real s.lo = real s.hi by rw [ds]; ring] at t2
    clear ny d e E b1' b2' F G
    norm_num [-abs_nonneg] at *; linarith
  have V0 : 0 < A/2 + sg neg*dv (headDelta a) := by
    have : |sg neg*dv (headDelta a)| ≤ 31/100*A := by
      rw [abs_mul, sg_abs, one_mul, D]
      refine (abs_add_le _ _).trans ?_
      clear ny d e E b1' b2' F G
      norm_num [-abs_nonneg] at *; linarith
    have := abs_le.mp this
    linarith
  refine ⟨_, V0, rto_out os.hi os.lo G.lo V0 ?_ ?_ high, ?_⟩
  · rw [← ds, es, rx, mul_add, ← mul_assoc, sg_sq, one_mul, D]; ring
  · clear ny d e E b1' b2' F
    norm_num [-abs_nonneg] at *; linarith
  · rw [show A/2 + sg neg*dv (headDelta a) - (A/2 + sg neg*(A/2*erf y)) = sg neg*(dv (headDelta a) - A/2*erf y) by ring,
      abs_mul, sg_abs, one_mul]
    refine E.trans ?_
    have : 1/2^25*A ≤ A*A := mul_le_mul_of_nonneg_right A0 Ap.le
    rw [show A*(26600*A/2^60 - 1/2^77) = 26600/2^60*(A*A) - 1/2^77*A by ring]
    generalize A*A = AA at *
    clear ny d e E b1' b2' F G
    norm_num at *; linarith

/-! ### The segments -/

/-- The bound of the errors, divided by half of the input. -/
def lastErr (neg : Bool) : ℕ := cond neg 6100 12300

theorem seg_out {a : W} (ha : Mid a) {neg : Bool} {s : ℕ} (hs : s ≤ 6) (top : neg = true → a.toNat < 0x4007c5db)
    (h0 : crossWord (s+1) ≤ a.toNat) (h1 : a.toNat < crossWord (s+2)) (ns : a.toNat ∉ specials) :
    ∃ V, 0 < V ∧ Out neg V (last (segProd neg a)) ∧
      |V - area neg (real a)| ≤ real a*(((AsIf.Gelu.flat neg false : ℕ) : ℝ)/2^60 - 1/2^77) := by
  obtain ⟨o, near⟩ := ha.near
  have x0 := not_special ns (k := s) (by omega) ha h0
  have x1 := exact_below ha (k := s+1) (by omega) h1
  have c0 := cross ha (k := s) (by omega)
  have c1 := cross ha (k := s+1) (by omega)
  rw [decide_eq_false (by omega), Bool.eq_false_iff, ne_eq, flt_iff o.hi (AsIf.Ncdf.half_words s (by omega)).1,
    (AsIf.Ncdf.half_words s (by omega)).2, val_half, not_lt] at c0
  rw [decide_eq_true h1, flt_iff o.hi (AsIf.Ncdf.half_words (s+1) (by omega)).1, (AsIf.Ncdf.half_words (s+1) (by omega)).2, val_half] at c1
  push_cast at c0 c1 x1
  obtain ⟨-, e0, e, op⟩ := seg_value hs o near c0 (by linarith) x0 (by linarith)
  have sn : (0:ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨-, y1, -⟩ := ha.quot
  have a7 : 7/10 ≤ real a := by
    have h := (abs_le.mp near).2
    norm_num at h y1 ⊢; linarith
  have low : 52/100 ≤ erf (dv (arg a)) := erf_half.trans (erf_strictMono.monotone (by linarith))
  have one : erf (dv (arg a)) < 1 := by have := erfc_pos (dv (arg a)); unfold erfc at this; linarith
  have e0 := abs_le.mp e0
  have cap : dv (segErf (arg a)) ≤ cond (!neg) 1.001 0.98 := by
    cases neg with
    | false => rw [Bool.not_false, Bool.cond_true]; norm_num at *; linarith
    | true =>
      rw [Bool.not_true, Bool.cond_false]
      have v : value F.n a.toNat ≤ value F.n 0x4007c5db := value_le.mpr (top rfl).le
      rw [show value F.n 0x4007c5db = 0x87c5db*2^127 by decide +kernel] at v
      have v : (value F.n a.toNat : ℝ) ≤ ((0x87c5db*2^127 : ℕ) : ℝ) := by exact_mod_cast v
      rw [← ha.real_eq] at v
      push_cast at v
      have q : real a/√2 ≤ 1.5002 := by
        have := two_low
        rw [div_le_iff₀ two_pos']; norm_num at *; linarith
      have q : dv (arg a) ≤ 1.501 := by
        have := (abs_le.mp near).2
        norm_num at *; linarith
      have m : erf (dv (arg a)) ≤ erf 1.501 := erf_strictMono.monotone q
      have l := (abs_le.mp (erf_lip (x := 1.501) (y := 3/2) (m := 0) le_rfl (by norm_num) (by norm_num))).2
      rw [show -(0:ℝ)^2 = 0 by ring, exp_zero, mul_one, show |(1.501:ℝ) - 3/2| = 0.001 by rw [abs_of_pos] <;> norm_num] at l
      have := erf_three
      norm_num at *; linarith
  obtain ⟨og, eg⟩ := seg_last (neg := !neg) op (by norm_num at *; linarith) cap
  have fe : cond (!neg) (asif_df_add_f (segErf (arg a)) 0x3f800000#32)
      (asif_df_add_f (DF.mk (fneg (segErf (arg a)).hi) (fneg (segErf (arg a)).lo)) 0x3f800000#32) = factor neg (segErf (arg a)) := by
    cases neg <;> rfl
  rw [fe] at og eg
  have le : (Erfcf.lastErr (!neg) : ℕ) = lastErr neg := by cases neg <;> rfl
  have se : Erfcf.sg (!neg) = sg neg := by cases neg <;> simp [Erfcf.sg, sg]
  rw [le, se] at eg
  obtain ⟨fq, rq⟩ := half_in ha neg
  unfold segProd
  obtain ⟨A, hA⟩ : ∃ A, A = real a := ⟨_, rfl⟩
  rw [area_half, ← hA]
  rw [← hA] at rq a7
  have Ap : 0 < A := by linarith
  have A2 : A ≤ 15 := by have := ha.size.2; rw [← hA] at this; norm_num at *; linarith
  generalize fmul (signed neg a) 0x3f000000#32 = q at *
  generalize factor neg (segErf (arg a)) = f at *
  have qa : |real q| = A/2 := by rw [rq, abs_mul, sg_abs, one_mul, abs_of_pos (by positivity)]
  have ey : |dv (segErf (arg a)) - erf (A/√2)| ≤ 38600/2^60 := by rw [hA]; exact e
  obtain ⟨Y, hY⟩ : ∃ Y, Y = erf (A/√2) := ⟨_, rfl⟩
  rw [← hY] at ey ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = dv (segErf (arg a)) := ⟨_, rfl⟩
  rw [← hP] at ey eg cap e0
  clear c0 c1 x0 x1 h0 h1 near hs ns e
  have p0 : 51/100 ≤ P := by norm_num at *; linarith
  -- The factor.
  have sP : sg neg*P = cond neg (-P) P := by cases neg <;> simp [sg]
  have ge := abs_le.mp eg
  have l1 : (lastErr neg : ℝ) ≤ 12300 := by cases neg <;> norm_num [lastErr]
  have l2 : (lastErr neg : ℝ)/2^60 ≤ 12300/2^60 := by gcongr
  rw [sP] at ge
  have g0 : 1 + cond neg (-P) P - 12300/2^60 ≤ dv f := by linarith [ge.1]
  have g1 : dv f ≤ 1 + cond neg (-P) P + 12300/2^60 := by linarith [ge.2]
  have f0 : 19/1000 ≤ dv f := by
    clear ge g1 eg l1 l2
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at g0 cap <;>
      norm_num at g0 cap p0 ⊢ <;> linarith
  have f1 : dv f ≤ cond neg 0.4901 2.0011 := by
    clear ge g0 eg l1 l2
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false] at g1 cap ⊢ <;>
      norm_num at g1 cap p0 ⊢ <;> linarith
  have pp := parts_of og
  have df : dv f = real f.hi + real f.lo := rfl
  rw [show |dv f| = dv f from abs_of_pos (by linarith)] at pp
  have pl := abs_le.mp pp.2
  have h2 : 18/1000 ≤ real f.hi := by norm_num at *; linarith
  have h3 : real f.hi ≤ cond neg 0.4902 2.0012 := by
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> norm_num at * <;> linarith
  have h4 : real f.hi ≤ 3 := h3.trans (by cases neg <;> norm_num)
  have m : |real f.hi*real q| = real f.hi*(A/2) := by rw [abs_mul, qa, abs_of_pos (by linarith)]
  have m0 : 18/1000*(7/10/2) ≤ real f.hi*(A/2) := by gcongr
  have m1 : real f.hi*(A/2) ≤ 3*(15/2) := by gcongr
  obtain ⟨⟨z, pz⟩, -, er⟩ := mulf_real og fq (by rw [m]; norm_num at *; linarith) (by rw [m]; norm_num at *; linarith)
  rw [m] at er
  generalize asif_df_mul_f f q = r at *
  -- All errors.
  have E : |sg neg*dv r - (A/2 + sg neg*(A/2*Y))| ≤ (lastErr neg + 38600 + 4096*(2+1/2^20)*cond neg 0.4902 2.0012)/2^60*(A/2) := by
    have t1 := abs_add_le (dv r - dv f*real q) ((dv f - (1 + sg neg*P))*real q)
    have t2 := abs_add_le (dv r - dv f*real q + (dv f - (1 + sg neg*P))*real q) (sg neg*(P - Y)*real q)
    have s : sg neg*dv r - (A/2 + sg neg*(A/2*Y)) =
        sg neg*(dv r - dv f*real q + (dv f - (1 + sg neg*P))*real q + sg neg*(P - Y)*real q) := by
      rw [rq]; linear_combination (A/2 + sg neg*(A/2*Y))*sg_sq neg
    rw [s, abs_mul, sg_abs, one_mul]
    rw [abs_mul (dv f - _), qa] at t1
    rw [abs_mul (sg neg*(P - Y)), abs_mul (sg neg), sg_abs, one_mul, qa] at t2
    have k1 : |dv f - (1 + sg neg*P)| * (A/2) ≤ lastErr neg/2^60*(A/2) := by gcongr
    have k2 : |P - Y| * (A/2) ≤ 38600/2^60*(A/2) := by gcongr
    have k3 : (2/2^48+1/2^68)*(real f.hi*(A/2)) ≤ (2/2^48+1/2^68)*(cond neg 0.4902 2.0012*(A/2)) := by gcongr
    have sum : (lastErr neg + 38600 + 4096*(2+1/2^20)*cond neg 0.4902 2.0012)/2^60*(A/2) =
      (2/2^48+1/2^68)*(cond neg 0.4902 2.0012*(A/2)) + lastErr neg/2^60*(A/2) + 38600/2^60*(A/2) := by ring
    rw [sum]
    linarith
  have bound : (lastErr neg + 38600 + 4096*(2+1/2^20)*cond neg 0.4902 2.0012)/2^60*(A/2) ≤
      A*(((AsIf.Gelu.flat neg false : ℕ) : ℝ)/2^60 - 1/2^77) := by
    rw [show (lastErr neg + 38600 + 4096*(2+1/2^20)*cond neg 0.4902 2.0012 : ℝ)/2^60*(A/2) =
      A*((lastErr neg + 38600 + 4096*(2+1/2^20)*cond neg 0.4902 2.0012)/2/2^60) by ring]
    refine mul_le_mul_of_nonneg_left ?_ Ap.le
    cases neg
    · rw [show AsIf.Gelu.flat false false = 34000 from rfl, lastErr, Bool.cond_false, Bool.cond_false]; norm_num
    · rw [show AsIf.Gelu.flat true false = 25000 from rfl, lastErr, Bool.cond_true, Bool.cond_true]; norm_num
  have V0 : 0 < sg neg*dv r := by
    have t : |sg neg*(dv r - dv f*real q)| ≤ (2/2^48+1/2^68)*(real f.hi*(A/2)) := by rw [abs_mul, sg_abs, one_mul]; exact er
    have t := (abs_le.mp t).1
    have e : sg neg*(dv r - dv f*real q) = sg neg*dv r - dv f*(A/2) := by
      rw [rq]; linear_combination (-(dv f*(A/2)))*sg_sq neg
    have k : 19/1000*(7/10/2) ≤ dv f*(A/2) := by gcongr
    rw [e] at t
    clear er E bound
    norm_num at *; linarith
  refine ⟨_, V0, last_out pz.hi pz.lo V0 (by rw [← mul_assoc, sg_sq, one_mul]), E.trans bound⟩

/-! ### The tail -/

/-- `t*erfcx t/√2` with `t = a/√2`, within `30*2^-48`. -/
theorem quot_value {a : W} {X Y : ℝ} (near : |X - Y| ≤ 217/100/2^48*Y) (X0 : 3/2 ≤ X) (X1 : X < 83/8) (Y0 : 3/2 ≤ Y)
    (hp : ∃ z, Alg.Pair z (horner (fun p => asif_df_mul p (tailArg (arg a))) tailT))
    (hv : |dv (horner (fun p => asif_df_mul p (tailArg (arg a))) tailT) - Erf.poly tailT (1/(X+2) - 3/16)| ≤ 5/2^48) :
    Ok (tailQuot a) ∧ |dv (tailQuot a) - Y*erfcx Y/√2| ≤ 30/2^48*(Y*erfcx Y/√2) ∧ 1/2^10 ≤ Y*erfcx Y/√2 ∧ Y*erfcx Y/√2 ≤ 1 := by
  unfold tailQuot
  generalize horner (fun p => asif_df_mul p (tailArg (arg a))) tailT = p at *
  have f := fit_near X0 X1
  have s2 := two_pos'
  have l2 := two_low
  have u2 := two_high
  have ny := abs_le.mp near
  have Yp : 0 < Y := by linarith
  have Xp : 0 < X := by linarith
  have low := ratio_low Y0
  have lowX := ratio_low X0
  have high : Y*erfcx Y ≤ 6/10 := by
    have s : (1.7:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_three])
    refine (mul_le_mul_of_nonneg_left (erfcx_le_inv Yp) Yp.le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- The change of the argument.
  have shift : |X*erfcx X - Y*erfcx Y| ≤ 22/10/2^48*(Y*erfcx Y) := by
    rcases le_total X Y with h | h
    · have m := ratio_mono (show X ∈ Ioi (0:ℝ) from Xp) (show Y ∈ Ioi (0:ℝ) from Yp) h
      have an := ratio_anti Xp.le h
      dsimp only at m
      have k : (1-217/100/2^48)*Y*erfcx Y ≤ X*erfcx X :=
        mul_le_mul (by linarith [ny.1]) an (erfcx_pos _).le Xp.le
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [mul_assoc] at k
      generalize Y*erfcx Y = M at *
      clear f hv near ny
      norm_num at *; linarith
    · have m := ratio_mono (show Y ∈ Ioi (0:ℝ) from Yp) (show X ∈ Ioi (0:ℝ) from Xp) h
      have an := ratio_anti Yp.le h
      dsimp only at m
      have k : X*erfcx X ≤ (1+217/100/2^48)*Y*erfcx Y :=
        mul_le_mul (by linarith [ny.2]) an (erfcx_pos _).le (by positivity)
      rw [abs_of_nonneg (by linarith)]
      rw [mul_assoc] at k
      generalize Y*erfcx Y = M at *
      clear f hv near ny
      norm_num at *; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Y*erfcx Y := ⟨_, rfl⟩
  rw [← hM] at low high shift ⊢
  have t := abs_add_le (dv p - Erf.poly tailT (1/(X+2) - 3/16)) (Erf.poly tailT (1/(X+2) - 3/16) - X*erfcx X)
  rw [show dv p - Erf.poly tailT (1/(X+2) - 3/16) + (Erf.poly tailT (1/(X+2) - 3/16) - X*erfcx X) = dv p - X*erfcx X by ring] at t
  have t2 := abs_add_le (dv p - X*erfcx X) (X*erfcx X - M)
  rw [show dv p - X*erfcx X + (X*erfcx X - M) = dv p - M by ring] at t2
  generalize Erf.poly tailT (1/(X+2) - 3/16) = G at *
  generalize X*erfcx X = N at *
  have pM : |dv p - M| ≤ 215/10/2^48*M := by
    have sh := abs_le.mp shift
    clear ny near
    norm_num [-abs_nonneg] at *; linarith
  have pv := abs_le.mp pM
  obtain ⟨z, pz⟩ := hp
  have op := (ok_of_pair pz).1
  clear f hv t t2 shift lowX near ny
  have p0 : 0 < dv p := by norm_num at *; linarith
  have Fp : Fit (M*(1+1/2^20)) p := Fit.of_ok (B := M*(1+1/2^22)) op (by rw [abs_of_pos p0]; norm_num at *; linarith)
    (by norm_num at *; linarith) (by linarith)
  have ph : 1/2*M ≤ real p.hi := by
    have pp := parts_of op
    rw [abs_of_pos p0] at pp
    have pl := abs_le.mp pp.2
    have : dv p = real p.hi + real p.lo := rfl
    norm_num at *; linarith
  obtain ⟨oi, ie, i0, i1⟩ := inv2_near
  have Fi : Fit (70711/100000) inv2 :=
    ⟨oi.hi, oi.lo, by rw [abs_of_pos (by linarith)]; norm_num at *; linarith, by
      have := oi.small
      rw [show |real inv2.hi| = real inv2.hi from abs_of_pos (by linarith)] at this
      norm_num [-abs_nonneg] at *; linarith⟩
  have c0 : 1/2^60 ≤ 70711/100000*(M*(1+1/2^20)) := by norm_num at *; linarith
  have c1 : 70711/100000*(M*(1+1/2^20)) ≤ 2^60 := by norm_num at *; linarith
  obtain ⟨-, em⟩ := mul_fit Fi Fp c0 c1
  have pr := mul_pair Fi Fp c0 c1 (by
    have hh : 70/100*(1/2*M) ≤ real inv2.hi*real p.hi := mul_le_mul (by norm_num at *; linarith) ph (by linarith) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _)) (by norm_num))
    norm_num at *; linarith)
  obtain ⟨z', pz'⟩ := pr
  change Ok (asif_df_mul inv2 p) ∧ |dv (asif_df_mul inv2 p) - _| ≤ _ ∧ _
  refine ⟨(ok_of_pair pz').1, ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, I = M/√2 := ⟨_, rfl⟩
  have MI : M = √2*I := by rw [hI]; field_simp
  rw [← hI]
  have I0 : 0 < I := by rw [hI]; positivity
  have I1 : M ≤ 1.41422*I := by rw [MI]; exact mul_le_mul_of_nonneg_right u2 I0.le
  have I2 : 1.4142*I ≤ M := by rw [MI]; exact mul_le_mul_of_nonneg_right l2 I0.le
  have e1 : |dv inv2*(dv p - M)| ≤ 22/2^48*I := by
    have : |dv inv2| ≤ 0.70712 := by
      have := Fi.size.1
      norm_num [-abs_nonneg] at *; linarith
    calc |dv inv2*(dv p - M)| ≤ 0.70712*(215/10/2^48*M) := mul_le_abs this pM
      _ ≤ 0.70712*(215/10/2^48*(1.41422*I)) := by gcongr
      _ ≤ _ := by norm_num; linarith
  have e2 : |(dv inv2*√2 - 1)*I| ≤ 153/1000/2^48*I := by
    rw [abs_mul, abs_of_pos I0]; exact mul_le_mul_of_nonneg_right ie I0.le
  have s1 := abs_add_le (dv inv2*(dv p - M)) ((dv inv2*√2 - 1)*I)
  have s2 := abs_add_le (dv (asif_df_mul inv2 p) - dv inv2*dv p) (dv inv2*(dv p - M) + (dv inv2*√2 - 1)*I)
  rw [show dv (asif_df_mul inv2 p) - dv inv2*dv p + (dv inv2*(dv p - M) + (dv inv2*√2 - 1)*I) = dv (asif_df_mul inv2 p) - I by
    rw [MI]; ring] at s2
  have em : |dv (asif_df_mul inv2 p) - dv inv2*dv p| ≤ 607/100/2^48*I := by
    refine em.trans ?_
    clear e1 e2 s1 s2 pM pv
    norm_num at *; linarith
  clear pM pv
  refine ⟨?_, ?_, ?_⟩
  · norm_num [-abs_mul] at *; linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

theorem tail_core {a : W} (ha : Mid a) {g m e : ℕ} (hg : g ≤ 22) (r : real a = m/2^g) (e7 : e ≤ 7)
    (size : (m+1)^2 ≤ 2^(e+1+2*g)) (m2 : m < 2^24) (lo : 0x4007c5db ≤ a.toNat) (ns : a.toNat ∉ specials) :
    ∃ V, 0 < V ∧ Out true V (asif_mc_scale_df_pow2 (negate (tailAll a)) (asif_exp_df_scaled (halfSq a)).2) ∧
      |V - area true (real a)| ≤ ((fallBase+5*2^e : ℕ) : ℝ)/2^48*area true (real a) := by
  obtain ⟨o, near⟩ := ha.near
  have lo3 : crossWord 3 ≤ a.toNat := by rw [show crossWord 3 = 0x4007c3b7 by decide]; omega
  obtain ⟨⟨va, ve⟩, ⟨X0, X1⟩, ⟨Y0, Y1⟩, hp, hv⟩ := tail_parts ha hg r e7 size m2 lo3 ns
  obtain ⟨ov, v, y0, y1⟩ := quot_value near X0 X1 Y0 hp hv
  have s2 := two_pos'
  have T : area true (real a) = real a/√2*erfcx (real a/√2)/√2*exp (dv (halfSq a)) := by
    rw [area, side, Bool.cond_true, tail_half, erfc_eq_erfcx, ve, show -(real a/√2)^2 = -(real a^2/2) by rw [div_pow, two_sq]]
    field_simp
    rw [two_sq]
  rw [T]
  generalize real a/√2*erfcx (real a/√2)/√2 = y at *
  obtain ⟨-, near, k1, pair, big, top⟩ := tail_product (η := 30) va ov v (by norm_num) (by norm_num) y0 (y1.trans (by norm_num))
  change Exp.Pair (tailAll a).hi (tailAll a).lo at pair
  change _ ≤ dv (tailAll a) at big
  change dv (tailAll a) ≤ _ at top
  change |dv (tailAll a)*_ - _| ≤ _ at near
  refine ⟨_, ?_, scaled_out pair big top k1, near.trans ?_⟩
  · have : 0 < dv (tailAll a) := lt_of_lt_of_le (by positivity) big
    positivity
  · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_trans (by positivity) y0) (exp_pos _).le)
    unfold fallBase; push_cast; gcongr; norm_num

/-! ### Patches of the sweeps -/

/-- The scale of the input bounds the cell. -/
theorem cell_of {p : Patch} (h : Nat.ble p.i 470 = true) : p.i ≤ limOf 1 := Nat.le_of_ble_eq_true h

theorem patched {neg head : Bool} {g m : ℕ} {a : W} (mem : (neg, head, g) ∈ sideScales) (g1 : 21 ≤ g) (m1 : sideFirst head g ≤ m)
    (m2 : m < sideLast neg head g) (ea : a.toNat = (149-g)*2^23 + m) (r : real a = m/2^g) (tab : a ∉ hardAbs neg) {V : ℝ}
    (N : Nearest V (main neg a &&& 0x7fffffff#32))
    (hV : |V - area neg (real a)| ≤ real a*(((AsIf.Gelu.slope head : ℕ)*real a + (AsIf.Gelu.flat neg head : ℕ))/2^60 - 1/2^77)) :
    Nearest (area neg (real a)) (main neg a &&& 0x7fffffff#32) := by
  obtain ⟨cover, groups⟩ := side_cover _ mem
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := AsIf.Gelu.sideClear_spec (side_clears k kn) hp
  have R := List.all_eq_true.mp (side_runs k kn) p hp
  rw [Bool.and_eq_true] at C
  obtain ⟨i1, C⟩ := C
  rw [sk] at C R
  dsimp only at C R
  rw [r] at hV ⊢
  exact bell_nearest (by omega) ts C (cell_of i1) R p1 p2 (by rw [wordOf_eq ea]; exact tab)
    (fun k h => by rw [wordOf_eq ea] at h; exact magF_sound h) hV N

theorem special_out {neg : Bool} {a : W} (h : a.toNat ∈ specials) : Out neg (area neg (real a)) (main neg a) := by
  have ok := AsIf.Gelu.special_ok neg
  have si := AsIf.Gelu.special_sign neg
  simp only [Bool.and_eq_true] at ok si
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := si
  have w {b : W} {i g m : ℕ} (h : (magF neg b fun y => bellAt neg i g m y) = true)
      (s : (mainF neg b fun y => Nat.ble (2^31) y.toNat == neg) = true) (e : a.toNat = b.toNat)
      (eb : b.toNat = (149-g)*2^23 + m) (g1 : 5 ≤ g) (g2 : g ≤ 149) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (hi : i ≤ limOf 1) :
      Out neg (area neg (real a)) (main neg a) := by
    have e := BitVec.eq_of_toNat_eq e
    have s := mainF_sound s
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [beq_iff_eq] at s; rw [← Nat.ble_eq, s]
    · rw [(code_real (a := b) (by omega) g2 m1 m2 eb).1]
      exact bellAt_nearest (magF_sound h) hi g1 m2.le
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact w h1 s1 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h2 s2 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h3 s3 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h4 s4 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem main_head {neg : Bool} {a : W} (h : a.toNat < 0x3f3504f3) :
    main neg a = headAdd (fmul (signed neg a) 0x3f000000#32) (headDelta a) := by
  unfold main; rw [AsIf.Atan.ult_t (by exact h), Bool.cond_true]

theorem main_seg {neg : Bool} {a : W} (h0 : 0x3f3504f3 ≤ a.toNat) (h1 : neg = true → a.toNat < 0x4007c5db) :
    main neg a = last (segProd neg a) := by
  have b : (!neg || BitVec.ult a 0x4007c5db#32) = true := by
    cases neg
    · rfl
    · rw [AsIf.Atan.ult_t (by exact h1 rfl)]; rfl
  unfold main
  rw [AsIf.Atan.ult_f (by exact h0), Bool.cond_false, b, Bool.cond_true]

theorem main_tail {a : W} (h0 : 0x4007c5db ≤ a.toNat) :
    main true a = asif_mc_scale_df_pow2 (negate (tailAll a)) (asif_exp_df_scaled (halfSq a)).2 := by
  unfold main
  rw [AsIf.Atan.ult_f (by change 0x3f3504f3 ≤ _; omega), AsIf.Atan.ult_f (by exact h0), Bool.cond_false, Bool.not_true, Bool.or_false,
    Bool.cond_false]

theorem tail_out {a : W} (ha : Mid a) {g m : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 22) (m1 : tailFirst g ≤ m) (m2 : m < tailLast g)
    (m3 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m) (r : real a = m/2^g) (lo : 0x4007c5db ≤ a.toNat) (ns : a.toNat ∉ specials)
    (tab : a ∉ hardAbs true) : Out true (area true (real a)) (main true a) := by
  obtain ⟨cover, groups⟩ := tail_cover g (by interval_cases g <;> decide)
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := AsIf.Gelu.tailClear_spec (tail_clears k kn) hp
  have R := List.all_eq_true.mp (tail_runs k kn) p hp
  rw [Bool.and_eq_true] at C
  obtain ⟨i1, C⟩ := C
  rw [sk] at C R
  obtain ⟨-, -, e7, size, -⟩ := fallClear_spec ts C
  have size : (m+1)^2 ≤ 2^(p.e+1+2*g) := by
    have a : (m+1)^2 ≤ p.last^2 := Nat.pow_le_pow_left p2 2
    omega
  obtain ⟨V, -, ⟨s, N⟩, hV⟩ := tail_core ha g2 r e7 size m3 lo ns
  rw [← main_tail lo] at N s
  refine ⟨s, ?_⟩
  rw [r] at hV ⊢
  exact fall_nearest (by omega) (by omega) (by unfold fallBase; norm_num) ts C (cell_of i1) R p1 p2
    (by rw [wordOf_eq ea]; exact tab) (fun k h => by rw [wordOf_eq ea] at h; exact magF_sound h) hV N

/-- From `goneFrom` on the value is below the least midpoint. -/
theorem gone_value {x : ℝ} (h : (goneFrom : ℝ)/2^20 ≤ x) : (1+1000/2^48)*area true x < 1/2^150 := by
  have g := fall_small gone_ok (by decide) (by decide) (by decide)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (area_large ?_ h) (by positivity)) ?_
  · rw [le_div_iff₀ (by positivity)]; unfold goneFrom; norm_num
  · exact_mod_cast g

theorem gone_out {a : W} (ha : Mid a) {m : ℕ} (m1 : goneFrom ≤ m) (m3 : m < 2^24) (r : real a = m/2^20)
    (lo : 0x4007c5db ≤ a.toNat) (ns : a.toNat ∉ specials) : Out true (area true (real a)) (main true a) := by
  obtain ⟨V, -, ⟨s, N⟩, hV⟩ := tail_core (e := 7) ha (by norm_num) r le_rfl
    ((Nat.pow_le_pow_left (show m+1 ≤ 2^24 by omega) 2).trans (by decide +kernel)) m3 lo ns
  rw [← main_tail lo] at N s
  have g := gone_value (x := real a) (by rw [r]; gcongr)
  have pos : 0 < area true (real a) := mul_pos (lt_of_lt_of_le (by positivity) ha.size.1) (tail_pos _)
  have hV := (abs_le.mp hV).2
  refine ⟨s, Erf.nearest_zero N ?_ ?_⟩
  · unfold fallBase at hV; norm_num at *; linarith
  · norm_num at *; linarith

theorem scales_head (neg : Bool) : ∀ k < 25, (neg, true, k+24) ∈ sideScales ∧ sideFirst true (k+24) = 2^23 ∧
    sideLast neg true (k+24) = cond (Nat.beq (k+24) 24) 0xb504f3 (2^24) := by cases neg <;> decide +kernel
theorem scales_mid (neg : Bool) : (neg, false, 24) ∈ sideScales ∧ sideFirst false 24 = 0xb504f3 ∧ sideLast neg false 24 = 2^24 ∧
    (neg, false, 23) ∈ sideScales ∧ sideFirst false 23 = 2^23 ∧ sideLast neg false 23 = 2^24 ∧
    (neg, false, 22) ∈ sideScales ∧ sideFirst false 22 = 2^23 ∧ sideLast neg false 22 = cond neg 0x87c5db (2^24) := by
  cases neg <;> decide +kernel
theorem scales_mem : (∀ neg : Bool, ∀ k < 25, (neg, true, k+24) ∈ sideScales ∧ sideFirst true (k+24) = 2^23 ∧
      sideLast neg true (k+24) = cond (Nat.beq (k+24) 24) 0xb504f3 (2^24)) ∧
    (∀ neg : Bool, (neg, false, 24) ∈ sideScales ∧ sideFirst false 24 = 0xb504f3 ∧ sideLast neg false 24 = 2^24 ∧
      (neg, false, 23) ∈ sideScales ∧ sideFirst false 23 = 2^23 ∧ sideLast neg false 23 = 2^24 ∧
      (neg, false, 22) ∈ sideScales ∧ sideFirst false 22 = 2^23 ∧ sideLast neg false 22 = cond neg 0x87c5db (2^24)) ∧
    (false, false, 21) ∈ sideScales ∧ sideFirst false 21 = 2^23 ∧ sideLast false false 21 = 0xb00000 :=
  ⟨scales_head, scales_mid, by decide +kernel⟩

theorem seg_nearest {neg : Bool} {a : W} (ha : Mid a) (h0 : 0x3f3504f3 ≤ a.toNat) (h1 : neg = true → a.toNat < 0x4007c5db)
    (h2 : a.toNat < 0x40b00000) (ns : a.toNat ∉ specials) (tab : a ∉ hardAbs neg) : Out neg (area neg (real a)) (main neg a) := by
  have mn := main_seg h0 h1
  have out : ∃ V, 0 < V ∧ Out neg V (main neg a) ∧
      |V - area neg (real a)| ≤ real a*(((AsIf.Gelu.flat neg false : ℕ) : ℝ)/2^60 - 1/2^77) := by
    rw [mn]
    have w (s : ℕ) (h : s ≤ 6 ∧ crossWord (s+1) ≤ a.toNat ∧ a.toNat < crossWord (s+2)) := seg_out ha h.1 h1 h.2.1 h.2.2 ns
    rcases (show a.toNat < 0x3fb504f3 ∨ (0x3fb504f3 ≤ a.toNat ∧ a.toNat < 0x4007c3b7) ∨ (0x4007c3b7 ≤ a.toNat ∧ a.toNat < 0x403504f3) ∨
        (0x403504f3 ≤ a.toNat ∧ a.toNat < 0x40624630) ∨ (0x40624630 ≤ a.toNat ∧ a.toNat < 0x4087c3b7) ∨
        (0x4087c3b7 ≤ a.toNat ∧ a.toNat < 0x409e6455) ∨ 0x409e6455 ≤ a.toNat by omega) with h | h | h | h | h | h | h
    · exact w 0 ⟨by omega, h0, h⟩
    · exact w 1 ⟨by omega, h.1, h.2⟩
    · exact w 2 ⟨by omega, h.1, h.2⟩
    · exact w 3 ⟨by omega, h.1, h.2⟩
    · exact w 4 ⟨by omega, h.1, h.2⟩
    · exact w 5 ⟨by omega, h.1, h.2⟩
    · exact w 6 ⟨by omega, h, by change _ < 0x40b504f3; omega⟩
  obtain ⟨V, -, ⟨s, N⟩, hV⟩ := out
  have hV : |V - area neg (real a)| ≤
      real a*(((AsIf.Gelu.slope false : ℕ)*real a + (AsIf.Gelu.flat neg false : ℕ))/2^60 - 1/2^77) := by
    rw [show AsIf.Gelu.slope false = 0 from rfl, Nat.cast_zero, zero_mul, zero_add]; exact hV
  refine ⟨s, ?_⟩
  have go (g m : ℕ) (g1 : 21 ≤ g) (g2 : g ≤ 24) (mem : (neg, false, g) ∈ sideScales) (ea : a.toNat = (149-g)*2^23 + m)
      (m0 : 2^23 ≤ m) (m3 : m < 2^24) (m1 : sideFirst false g ≤ m) (m2 : m < sideLast neg false g) :=
    patched mem g1 m1 m2 ea (code_real (by omega) (by omega) m0 m3 ea).1 tab N hV
  obtain ⟨-, sc, t1, t2, t3⟩ := scales_mem
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩ := sc neg
  rcases (show a.toNat < 126*2^23+2^23 ∨ (127*2^23 ≤ a.toNat ∧ a.toNat < 128*2^23) ∨ (128*2^23 ≤ a.toNat ∧ a.toNat < 129*2^23) ∨
      129*2^23 ≤ a.toNat by omega) with h | h | h | h
  · exact go 24 (a.toNat - 125*2^23) (by omega) (by omega) a1 (by omega) (by omega) (by omega) (by rw [a2]; omega) (by rw [a3]; omega)
  · exact go 23 (a.toNat - 126*2^23) (by omega) (by omega) b1 (by omega) (by omega) (by omega) (by rw [b2]; omega) (by rw [b3]; omega)
  · refine go 22 (a.toNat - 127*2^23) (by omega) (by omega) c1 (by omega) (by omega) (by omega) (by rw [c2]; omega) ?_
    rw [c3]
    cases neg
    · rw [Bool.cond_false]; omega
    · have := h1 rfl; rw [Bool.cond_true]; omega
  · have nf : neg = false := by
      cases neg
      · rfl
      · have := h1 rfl; omega
    subst nf
    exact go 21 (a.toNat - 128*2^23) (by omega) (by omega) t1 (by omega) (by omega) (by omega) (by rw [t2]; omega) (by rw [t3]; omega)

/-- **The computed word**, for an input that is not in the table. -/
theorem main_out {neg : Bool} {a : W} (ha : Mid a) (lo : 0x33000000 ≤ a.toNat) (pos : neg = false → a.toNat < 0x40b00000)
    (tab : a ∉ hardAbs neg) : Out neg (area neg (real a)) (main neg a) := by
  by_cases ns : a.toNat ∈ specials
  · exact special_out ns
  have hi := ha.hi
  rcases Nat.lt_or_ge a.toNat 0x3f3504f3 with c | c
  · obtain ⟨V, -, ⟨s, N⟩, hV⟩ := head_out ha lo neg c
    rw [← main_head c] at N s
    refine ⟨s, ?_⟩
    have ea : a.toNat = (149-(150-a.toNat/2^23))*2^23 + (2^23 + a.toNat%2^23) := by omega
    have g1 : 24 ≤ 150-a.toNat/2^23 := by omega
    have g2 : 150-a.toNat/2^23 < 49 := by omega
    have sm := scales_mem.1 neg (126-a.toNat/2^23) (by omega)
    rw [show 126-a.toNat/2^23+24 = 150-a.toNat/2^23 by omega] at sm
    obtain ⟨mem, f, l⟩ := sm
    refine patched mem (by omega) (by rw [f]; omega) ?_ ea (code_real (by omega) (by omega) (by omega) (by omega) ea).1 tab N ?_
    · rw [l]
      rcases Nat.eq_or_lt_of_le g1 with e | e
      · rw [← e]; change _ < 0xb504f3; omega
      · rw [show Nat.beq (150-a.toNat/2^23) 24 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false]; omega
    · refine hV.trans (le_of_eq ?_)
      rw [show AsIf.Gelu.slope true = 26600 from rfl, show AsIf.Gelu.flat neg true = 0 from rfl]; push_cast; ring
  by_cases d : neg = true → a.toNat < 0x4007c5db
  · refine seg_nearest ha c d ?_ ns tab
    cases neg
    · exact pos rfl
    · have := d rfl; omega
  cases neg with
  | false => exact absurd (fun h => by cases h) d
  | true =>
    have e : 0x4007c5db ≤ a.toNat := by
      by_contra f
      exact d fun _ => by omega
    have go (g m : ℕ) (g1 : 20 ≤ g) (g2 : g ≤ 22) (ea : a.toNat = (149-g)*2^23 + m) (m0 : 2^23 ≤ m) (m3 : m < 2^24)
        (m1 : tailFirst g ≤ m) (m2 : m < tailLast g) :=
      tail_out ha g1 g2 m1 m2 m3 ea (code_real (by omega) (by omega) m0 m3 ea).1 e ns tab
    have gf : goneFrom < 2^24 := by decide
    rcases (show a.toNat < 129*2^23 ∨ (129*2^23 ≤ a.toNat ∧ a.toNat < 130*2^23) ∨ 130*2^23 ≤ a.toNat by omega) with h | h | h
    · exact go 22 (a.toNat - 127*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 0x87c5db ≤ _; omega)
        (by change _ < 2^24; omega)
    · exact go 21 (a.toNat - 128*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 2^23 ≤ _; omega)
        (by change _ < 2^24; omega)
    · rcases Nat.lt_or_ge (a.toNat - 129*2^23) goneFrom with t | t
      · exact go 20 (a.toNat - 129*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 2^23 ≤ _; omega) t
      · exact gone_out ha t (by omega) (code_real (by omega) (by omega) (by omega) (by omega) (by omega)).1 e ns

/-! ### The table -/

theorem hard_abs {x : W} (tab : x ∉ ASIF_HARD_GELU.map fun l => at1 l 0#32) :
    AsIf.Atan.mag x ∉ hardAbs (decide (2^31 ≤ x.toNat)) := by
  by_cases c : 2^31 ≤ x.toNat
  · rw [decide_eq_true c, hardAbs, Bool.cond_true]
    intro h
    obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    have k : ∀ l ∈ ASIF_HARD_GELU, (at1 l 0#32 ^^^ 0x80000000#32).toNat + 2^31 = (at1 l 0#32).toNat := by decide +kernel
    have k := k l hl
    refine tab (List.mem_map.mpr ⟨l, hl, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    rw [← k, e, AsIf.Atan.mag_toNat]
    have := x.isLt
    omega
  · rw [decide_eq_false c, hardAbs, Bool.cond_false]; exact List.not_mem_nil

theorem area_pos (neg : Bool) {a : ℝ} (a0 : 0 < a) : 0 < area neg a := mul_pos a0 (side_pos neg a0.le).1

theorem hard_value {x y : W} {i g m : ℕ} (h : bellAt true i g m (y &&& 0x7fffffff#32) = true) (sy : 2^31 ≤ y.toNat)
    (hi : i ≤ limOf 1) (g1 : 5 ≤ g) (g2 : g ≤ 149)
    (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ex : x.toNat = 2^31 + (149-g)*2^23 + m) : Rounds (gelu (real x)) y := by
  have n := bellAt_nearest h hi g1 m2.le
  have r := (code_real (a := AsIf.Atan.mag x) (g := g) (m := m) (by omega) g2 m1 m2 (by rw [AsIf.Atan.mag_toNat, ex]; omega)).1
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [signed_real, decide_eq_true (by omega), gelu_area, r]
  exact Out.rounds (area_pos true (by positivity)) ⟨⟨fun _ => rfl, fun _ => sy⟩, n⟩

theorem table_rounds {l : List W} (hl : l ∈ ASIF_HARD_GELU) : Rounds (gelu (real (at1 l 0#32))) (at1 l 1#32) := by
  have ok := AsIf.Gelu.hard_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := ok
  have table : ASIF_HARD_GELU.map (fun l => (at1 l 0#32, at1 l 1#32)) = [(0xbfeff58d#32, 0xbd6992a5#32),
      (0xbff8122b#32, 0xbd50d7a4#32), (0xbffa2f0c#32, 0xbd4ab04b#32), (0xc02fe332#32, 0xbc06e45a#32),
      (0xc0925885#32, 0xb7382e06#32), (0xc09f7c81#32, 0xb5d05f47#32), (0xc1092947#32, 0xa44807e4#32),
      (0xc1159aa2#32, 0x9f410b7e#32), (0xc122c946#32, 0x997e88b6#32), (0xc1231a84#32, 0x994ffc9e#32),
      (0xc127be2a#32, 0x97262089#32)] := by decide +kernel
  have mem := List.mem_map_of_mem (f := fun l => (at1 l 0#32, at1 l 1#32)) hl
  rw [table] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · exact hard_value h1 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h2 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h3 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h4 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h5 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h6 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h7 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h8 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h9 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h10 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h11 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

/-! ### Inputs without arithmetic -/

/-- The part of the function that is not `x/2`. -/
theorem head_far (neg : Bool) {a : ℝ} (a0 : 0 < a) :
    |area neg a - a/2| ≤ 82/100*a*(a/2) ∧ 0 < sg neg*(area neg a - a/2) := by
  have x0 : 0 < a/√2 := div_pos a0 two_pos'
  have x1 : a/√2 ≤ 0.70712*a := by
    have := two_low
    rw [div_le_iff₀ two_pos']
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 0.70712*a by positivity)
    linarith
  have l := erf_lip (x := a/√2) (y := 0) (m := 0) le_rfl x0.le le_rfl
  rw [show -(0:ℝ)^2 = 0 by ring, exp_zero, mul_one, erf_zero, _root_.sub_zero, _root_.sub_zero, abs_of_pos x0] at l
  have e0 : 0 < erf (a/√2) := by rw [← erf_zero]; exact erf_strictMono x0
  have d : area neg a - a/2 = sg neg*(a/2*erf (a/√2)) := by rw [area_half]; ring
  constructor
  · rw [d, abs_mul, sg_abs, one_mul, abs_mul, abs_of_pos (show 0 < a/2 by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right (l.trans ?_) (by positivity)
    norm_num at *; linarith
  · rw [d, ← mul_assoc, sg_sq, one_mul]; positivity

theorem gelu_signed (x : W) : gelu (real x) = sg (decide (2^31 ≤ x.toNat))*area (decide (2^31 ≤ x.toNat)) (real (AsIf.Atan.mag x)) := by
  rw [signed_real x, gelu_area]

/-- Large inputs. -/
theorem big_self {x : W} (s : x.toNat < 2^31) (lo : 0x40b00000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : Rounds (gelu (real x)) x := by
  have r := Atan.real_of_code s
  have le := word_le (a := x) (b := 0x40b00000#32) (by decide) s lo
  rw [show real 0x40b00000#32 = 5.5 by unfold real; rw [show val 0x40b00000#32 = 11*2^148 by decide +kernel]; norm_num] at le
  have s2 := two_high
  have x1 : 97/25 ≤ real x/√2 := by rw [le_div_iff₀ two_pos']; norm_num at *; linarith
  have e := erfc_small x1
  have p := erfc_pos (real x/√2)
  refine Expm1.rounds_self (by omega) (by omega) ?_
  have d : gelu (real x) - real x = -(real x*(1/2*erfc (real x/√2))) := by
    have := gelu_area false (real x)
    rw [Bool.cond_false] at this
    rw [this, sg, Bool.cond_false, area, side, Bool.cond_false, tail_half]; ring
  have x0 : 0 < real x := by linarith
  rw [d, abs_neg, abs_mul, abs_of_pos x0, abs_of_pos (by positivity)]
  calc real x*(1/2*erfc (real x/√2)) < real x*(1/2*(1/2^24)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left e (by norm_num)) x0
    _ = _ := by ring

/-- Small normal inputs. -/
theorem small_half {x : W} (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x33000000) :
    Rounds (gelu (real x)) (fmul x 0x3f000000#32) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have m := AsIf.Atan.mag_toNat x
  have big : 2^24 ≤ (val x).natAbs := by
    rw [(val_code x).1]
    refine le_trans ?_ (value_le.mpr lo)
    decide +kernel
  obtain ⟨f, r⟩ := half_word fx (even_big fx big)
  have v0 : val x ≠ 0 := by omega
  have r0 : real x ≠ 0 := by unfold real; exact div_ne_zero (by exact_mod_cast v0) (by positivity)
  have ab : |real x| = real (AsIf.Atan.mag x) := by
    have := natAbs_eq x
    rw [(val_code x).1, ← m] at this
    rw [Atan.real_of_code (a := AsIf.Atan.mag x) (by omega), this]; field_simp
  have small : real (AsIf.Atan.mag x) < 1/2^25 := by
    rw [Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)]
    have : value F.n (AsIf.Atan.mag x).toNat < value F.n 0x33000000 := Nat.lt_of_not_le fun c => by have := value_le.mp c; omega
    rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at this
    have : (value F.n (AsIf.Atan.mag x).toNat : ℝ) < ((2^124 : ℕ) : ℝ) := by exact_mod_cast this
    rw [div_lt_iff₀ (by positivity)]; push_cast at this; norm_num at *; linarith
  have a0 : 0 < real (AsIf.Atan.mag x) := by rw [← ab]; exact abs_pos.mpr r0
  have code := fun c : (fmul x 0x3f000000#32).toNat % 2^31 = 0 => by
    have h := (val_code (fmul x 0x3f000000#32)).1
    rw [c, show value F.n 0 = 0 by decide] at h
    have : real (fmul x 0x3f000000#32) = 0 := by unfold real; rw [Int.natAbs_eq_zero.mp h]; simp
    rw [r] at this
    exact r0 (by linarith)
  have top : (fmul x 0x3f000000#32).toNat % 2^31 < 0x7f800000 := by
    have := f; unfold finite at this; rwa [F_sign, F_inf] at this
  refine Expm1.rounds_self (Nat.pos_of_ne_zero code) top ?_
  rw [r, gelu_signed]
  have h := (head_far (decide (2^31 ≤ x.toNat)) a0).1
  have sx : real x = sg (decide (2^31 ≤ x.toNat))*real (AsIf.Atan.mag x) := by
    rw [signed_real x]; unfold sg; cases decide (2^31 ≤ x.toNat) <;> simp
  generalize decide (2^31 ≤ x.toNat) = neg at *
  generalize real (AsIf.Atan.mag x) = A at *
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ab, sx, show sg neg*area neg A - sg neg*A/2 = sg neg*(area neg A - A/2) by ring,
    abs_mul, sg_abs, one_mul]
  refine lt_of_le_of_lt h ?_
  rw [show A/2/2^25 = 1/2^25*(A/2) by ring]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  linarith

theorem halved_code (x : W) : (halved (AsIf.Atan.sign x) (AsIf.Atan.mag x)).toNat =
    (if 2^31 ≤ x.toNat then 2^31 else 0) + (x.toNat % 2^31 + if 2^31 ≤ x.toNat then 0 else 1)/2 := by
  have m := AsIf.Atan.mag_toNat x
  have lt := x.isLt
  have key : ∀ (s : Bool) (a : W), a.toNat < 2^31 →
      (halved (cond s 0x80000000#32 0#32) a).toNat = (if s = true then 2^31 else 0) + (a.toNat + if s = true then 0 else 1)/2 := by
    intro s a ha
    have o : (a &&& 1#32).toNat = a.toNat % 2 := by
      rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
    have sh : (a >>> 1).toNat = a.toNat/2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have odd : ((a &&& 1#32) != 0#32) = decide (a.toNat % 2 = 1) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, o]
      change ¬ _ = 0 ↔ _; omega
    cases s with
    | true =>
      unfold halved
      rw [Bool.cond_true, show ((0x80000000#32 : W) == 0#32) = false by decide, Bool.and_false, Bool.cond_false,
        BitVec.toNat_or, sh, ite_eq_left rfl, ite_eq_left rfl, Nat.add_zero, show (0x80000000#32 : W).toNat = 2^31*1 by decide,
        ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
    | false =>
      unfold halved
      rw [Bool.cond_false, show ((0#32 : W) == 0#32) = true by decide, Bool.and_true, odd, ite_eq_right (by decide),
        ite_eq_right (by decide), BitVec.zero_or, Nat.zero_add]
      by_cases c : a.toNat % 2 = 1
      · rw [decide_eq_true c, Bool.cond_true, BitVec.toNat_add, sh]; change (a.toNat/2 + 1) % 2^32 = _; omega
      · rw [decide_eq_false c, Bool.cond_false, sh]; omega
  have s : AsIf.Atan.sign x = cond (decide (2^31 ≤ x.toNat)) 0x80000000#32 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (AsIf.Atan.sign x).toNat = x.toNat/2^31*2^31 from sign_eq x]
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c, Bool.cond_true]; change _ = 2^31; omega
    · rw [decide_eq_false c, Bool.cond_false]; change _ = 0; omega
  rw [s, key _ _ (by omega), m]
  simp only [decide_eq_true_eq]

/-- Inputs below `2^-125`. Half of an odd one is a tie, which the rest of the function breaks. -/
theorem least_half {x : W} (n0 : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000) :
    Rounds (gelu (real x)) (halved (AsIf.Atan.sign x) (AsIf.Atan.mag x)) := by
  have code := halved_code x
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  rw [m, value_low hi] at rm
  obtain ⟨n, hn⟩ : ∃ n, n = x.toNat % 2^31 := ⟨_, rfl⟩
  rw [← hn] at n0 hi code rm
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero n0
  have n2 : (n:ℝ) ≤ 2^24 := by exact_mod_cast hi.le
  have a0 : 0 < real (AsIf.Atan.mag x) := by rw [rm]; positivity
  rw [gelu_signed]
  obtain ⟨h1, h2⟩ := head_far (decide (2^31 ≤ x.toNat)) a0
  have cuts (i : ℕ) (h : i < 2^23+1) : cut i = (2*i+1)/2^150 := by
    unfold cut mid
    rw [value_low (by omega), value_low (by omega)]; push_cast; ring
  have half : real (AsIf.Atan.mag x)/2 = n/2^150 := by rw [rm]; norm_num; ring
  have small : 82/100*real (AsIf.Atan.mag x)*(real (AsIf.Atan.mag x)/2) < 1/2^150 := by
    rw [half, rm]
    calc 82/100*((n:ℝ)/2^149)*(n/2^150) ≤ 82/100*(2^24/2^149)*(2^24/2^150) := by gcongr
      _ < _ := by norm_num
  have h1 := abs_lt.mp (h1.trans_lt small)
  rw [half] at h1 h2
  have p := area_pos (decide (2^31 ≤ x.toNat)) a0
  refine Out.rounds p ?_
  generalize real (AsIf.Atan.mag x) = A at *
  generalize halved (AsIf.Atan.sign x) (AsIf.Atan.mag x) = w at *
  clear a0 rm half small m
  by_cases s : 2^31 ≤ x.toNat
  · rw [decide_eq_true s] at h1 h2 p ⊢
    rw [ite_eq_left s, ite_eq_left s, Nat.add_zero] at code
    rw [sg, Bool.cond_true] at h2
    refine ⟨⟨fun _ => rfl, fun _ => by omega⟩, ?_⟩
    have wm : (w &&& 0x7fffffff#32).toNat = n/2 := by
      rw [show w &&& 0x7fffffff#32 = AsIf.Atan.mag w from rfl, AsIf.Atan.mag_toNat, code]; omega
    generalize w &&& 0x7fffffff#32 = z at *
    have up : (n:ℝ) ≤ 2*(n/2 : ℕ)+1 := by exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
    have hi' : area true A < cut z.toNat := by
      rw [wm, cuts _ (by omega)]
      calc area true A < n/2^150 := by linarith
        _ ≤ _ := by gcongr
    rcases Nat.eq_zero_or_pos z.toNat with z0 | z0
    · have : z = 0#32 := BitVec.eq_of_toNat_eq z0
      rw [this]
      refine nearest_nil (hi'.trans_le (le_of_eq ?_))
      rw [z0, cuts 0 (by omega)]; norm_num
    · refine nearest_of_cuts z0 (by omega) ?_ hi'
      rw [wm, cuts _ (by omega)]
      have : 2*((n/2-1 : ℕ):ℝ)+1 ≤ n-1 := by
        have : 2*(n/2-1)+1+1 ≤ n := by omega
        have : ((2*(n/2-1)+1+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this ⊢; linarith
      calc _ ≤ ((n:ℝ)-1)/2^150 := by gcongr
        _ = n/2^150 - 1/2^150 := by ring
        _ < _ := by linarith
  · rw [decide_eq_false s] at h1 h2 p ⊢
    rw [ite_eq_right s, ite_eq_right s, Nat.zero_add] at code
    rw [sg, Bool.cond_false, one_mul] at h2
    refine ⟨⟨fun c => by omega, fun c => by cases c⟩, ?_⟩
    rw [mag_low (by omega)]
    refine nearest_of_cuts (by omega) (by omega) ?_ ?_
    · rw [code, cuts _ (by omega)]
      have : 2*(((n+1)/2-1 : ℕ):ℝ)+1 ≤ n := by exact_mod_cast (by omega : 2*((n+1)/2-1)+1 ≤ n)
      calc _ ≤ (n:ℝ)/2^150 := by gcongr
        _ < _ := by linarith
    · rw [code, cuts _ (by omega)]
      have : (n:ℝ)+1 ≤ 2*((n+1)/2 : ℕ)+1 := by exact_mod_cast (by omega : n+1 ≤ 2*((n+1)/2)+1)
      calc area false A < n/2^150 + 1/2^150 := by linarith
        _ = (n+1)/2^150 := by ring
        _ ≤ _ := by gcongr

end AsIfReal.Gelu

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **Every finite input.** The zeros keep their signs. -/
theorem geluf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_geluf_cr x = x) ∨ Rounds (gelu (real x)) (as_if_geluf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.Gelu.eq_zero z⟩
    have := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide] at this
    unfold real; rw [Int.natAbs_eq_zero.mp this]; simp
  right
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x1000000 with a | a
  · rw [AsIf.Gelu.eq_halved z a]; exact Gelu.least_half z a
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x33000000 with b | b
  · rw [AsIf.Gelu.eq_half a b]; exact Gelu.small_half a b
  have go (n : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x4169999a) (p : x.toNat < 2^31 → x.toNat < 0x40b00000) :
      Rounds (gelu (real x)) (as_if_geluf_cr x) := by
    rcases AsIf.Gelu.eq_main b n p with ⟨l, hl, e, r⟩ | ⟨t, r⟩
    · rw [r, e]; exact Gelu.table_rounds hl
    · have ha : Normcdf.Mid (AsIf.Atan.mag x) := ⟨by omega, by
        rw [m]
        by_cases s : 2^31 ≤ x.toNat
        · exact n s
        · have := p (by omega); omega⟩
      rw [r, Gelu.gelu_signed]
      refine Gelu.Out.rounds (Gelu.area_pos _ (lt_of_lt_of_le (by positivity) ha.size.1))
        (Gelu.main_out ha (by omega) (fun s => ?_) (Gelu.hard_abs t))
      have s := of_decide_eq_false s
      have := p (by omega); omega
  by_cases s : 2^31 ≤ x.toNat
  · rcases Nat.lt_or_ge (x.toNat % 2^31) 0x4169999a with c | c
    · exact go (fun _ => c) (fun h => by omega)
    · rw [AsIf.Gelu.eq_gone s c f, Gelu.gelu_signed, decide_eq_true s]
      have r : real 0x4169999a#32 = 0xe9999a/2^20 := by
        unfold real; rw [show val 0x4169999a#32 = 0xe9999a*2^129 by decide +kernel]; push_cast; norm_num
      have le := Normcdf.word_le (a := AsIf.Atan.mag x) (b := 0x4169999a#32) (by decide) (by omega) (by rw [m]; exact c)
      rw [r] at le
      have a0 : 0 < real (AsIf.Atan.mag x) := lt_of_lt_of_le (by positivity) le
      have g := Gelu.gone_value (x := real (AsIf.Atan.mag x)) (le_trans (by unfold AsIf.Gelu.goneFrom; norm_num) le)
      have p := Gelu.area_pos true a0
      refine Gelu.Out.rounds p ⟨⟨fun _ => rfl, fun _ => by decide⟩, ?_⟩
      rw [show (0x80000000#32 &&& 0x7fffffff#32 : BitVec 32) = 0#32 by decide]
      refine Erf.nearest_nil ?_
      norm_num at *; linarith
  · rcases Nat.lt_or_ge x.toNat 0x40b00000 with c | c
    · exact go (fun h => by omega) (fun _ => c)
    · rw [AsIf.Gelu.eq_self (by omega) c (by omega)]; exact Gelu.big_self (by omega) c (by omega)

/-- `+∞` is kept, and `-∞` gives the limit with the sign of the function. -/
theorem geluf_infinity : as_if_geluf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_geluf_cr 0xff800000#32 = 0x80000000#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem geluf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_geluf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Gelu.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** The zeros and the positive infinity are kept, and the negative infinity gives -0. A NaN gives the default NaN. -/
theorem geluf_special : as_if_geluf_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_geluf_cr 0x80000000#32 = 0x80000000#32 ∧
    as_if_geluf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_geluf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_geluf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, geluf_infinity.1, geluf_infinity.2, fun _ h => geluf_nan h⟩

end AsIfReal
