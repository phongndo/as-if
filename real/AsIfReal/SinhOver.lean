import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.IntervalCases
import AsIfReal.Sech
import AsIf.MathCore.SinhOverNear
import AsIf.MathCore.SinhOverFar
import AsIf.MathCore.SinhOverBranch
import AsIf.MathCore.SinhOverTable

/-!
**The C function `as_if_sinh_over_xf_cr` rounds `sinh x/x` correctly for every binary32 input.**

The first part, in the namespace `AsIfReal.Quot`, holds for every function of `AsIf.MathCore.SinhOverGrid`.
-/

namespace AsIfReal.Quot
open AsIf AsIf.Hyp AsIf.Quot AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp
open AsIf.Exp (LN taylor units offset inCell wordOf gapOf cellOf)
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! One rounding decides both the computed value `V` and the exact one `F`. -/

theorem piece_nearest {x : Piece} {p r1 : ℕ} {Y K : ℤ} {F V σ e1 e2 : ℝ} {y : BitVec 32} (clear : x.Clear p r1 Y) (hp : 40 ≤ p)
    (F0 : 0 < F) (σ0 : 0 < σ) (D0 : 0 < Poly.eval x.den Y) (N1 : (x.floor : ℤ) ≤ Poly.eval x.num Y)
    (near : |σ*(x.root*((Poly.eval x.num Y : ℝ)/(Poly.eval x.den Y : ℝ))) - F| ≤ e1*F)
    (unit : σ*2^x.expo = half K*2^K) (b1 : 2^K*(1 - 1/2^27) ≤ F) (b2 : F ≤ 2^K*(2*(1 + 1/2^27)))
    (hV : |V - F| ≤ e2*F) (small : e1 + e2 ≤ 1/2^32) (room : e1 + 1.01/2^p + e2 < 0.999*r1/2^50)
    (N : Nearest V y) : Nearest F y := by
  obtain ⟨Q, c1, far⟩ := clear
  have e10 : 0 ≤ e1 := by
    by_contra n
    linarith [(abs_nonneg _).trans near, mul_neg_of_neg_of_pos (not_le.mp n) F0]
  have e20 : 0 ≤ e2 := by
    by_contra n
    linarith [(abs_nonneg _).trans hV, mul_neg_of_neg_of_pos (not_le.mp n) F0]
  have K0 : (0:ℝ) < 2^K := by positivity
  have c1 := (Nat.cast_le (α := ℝ)).mpr c1
  rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c1
  have N1 := (Int.cast_le (R := ℝ)).mpr N1
  rw [Int.cast_natCast] at N1
  have D0 := (Int.cast_pos (R := ℝ)).mpr D0
  have far (z : ℤ) (hz : z % 2 = 1) : (x.root:ℝ)*|(Q:ℝ)| * r1 ≤ 2^50*|(x.root:ℝ)*(Q:ℝ) - (z:ℝ)*2^x.expo| := by
    have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, Int.cast_sub,
      Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at f
  generalize ((Poly.eval x.num Y : ℤ) : ℝ) = n at *
  generalize ((Poly.eval x.den Y : ℤ) : ℝ) = d at *
  have n0 : 0 ≤ n := le_trans (Nat.cast_nonneg _) N1
  have A0 : (0:ℝ) ≤ x.root := Nat.cast_nonneg _
  obtain ⟨G, hG⟩ : ∃ G, G = σ*(x.root*(n/d)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = σ*(x.root*Q) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  rw [← hG] at near
  have near' := abs_le.mp near
  have PG : |P - G| ≤ G/2^p := by
    have e : P - G = -(σ*(x.root*((n - Q*d)/d))) := by rw [hP, hG]; field_simp; ring
    have b : |n - Q*d| ≤ n/2^p := by rw [le_div_iff₀ (by positivity)]; exact c1.trans N1
    rw [e, abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos σ0, abs_of_nonneg A0, abs_of_pos D0, hG]
    calc _ ≤ σ*(x.root*(n/2^p/d)) := by gcongr
      _ = _ := by ring
  have t1 : e1*F ≤ 1/2^32*F := by gcongr; linarith
  have t2 : e2*F ≤ 1/2^32*F := by gcongr; linarith
  have t3 : (1:ℝ)/2^32 ≤ 1/10^9 := by norm_num
  have t4 : 1/2^32*F ≤ 1/10^9*F := by gcongr
  have PF : |P - F| ≤ (e1 + 1.01/2^p)*F := by
    rw [show P - F = (P - G) + (G - F) by ring]
    refine (abs_add_le _ _).trans ?_
    have : G/2^p ≤ 1.01*F/2^p := by gcongr; linarith [near'.2]
    rw [show (e1 + 1.01/2^p)*F = 1.01*F/2^p + e1*F by ring]
    exact add_le_add (PG.trans this) near
  have pf := abs_le.mp PF
  have t5 : (1.01:ℝ)/2^p*F ≤ 1/10^9*F := by
    have a : (2:ℝ)^40 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp
    have b : (1.01:ℝ)/2^p ≤ 1.01/2^40 := by gcongr
    exact mul_le_mul_of_nonneg_right (b.trans (by norm_num)) F0.le
  have P1 : 0.9999*F ≤ P := by linarith [pf.1]
  have P0 : 0 < P := by linarith
  have vf := abs_le.mp hV
  -- The distance from the midpoints, in units of the binade.
  have eV : V = 2^K*(V/2^K) := by field_simp
  have eF : F = 2^K*(F/2^K) := by field_simp
  have n1 : 1 - 1/2^27 ≤ F/2^K := by rw [le_div_iff₀ K0]; linarith
  have n2 : F/2^K ≤ 2*(1 + 1/2^27) := by rw [div_le_iff₀ K0]; linarith
  have dV : |V/2^K - F/2^K| ≤ 1/2^32*(F/2^K) := by
    rw [← sub_div, abs_div, abs_of_pos K0, ← mul_div_assoc]; gcongr; exact hV.trans t2
  have dV := abs_le.mp dV
  rw [eV] at N
  rw [eF]
  norm_num at n1 n2 dV
  refine nearest_of_sides N (by norm_num; linarith [dV.1]) (by norm_num; linarith [dV.2]) (by norm_num; linarith)
    (by norm_num; linarith) fun z hz => ?_
  have away : (e1 + 1.01/2^p + e2)*F < |P - z*half K*2^K| := by
    have f := mul_le_mul_of_nonneg_left (far z hz) σ0.le
    have e : σ*(2^50*|(x.root:ℝ)*(Q:ℝ) - (z:ℝ)*2^x.expo|) = 2^50*|P - z*half K*2^K| := by
      rw [show P - z*half K*2^K = σ*(x.root*Q - z*2^x.expo) by rw [hP]; linear_combination (z:ℝ)*unit, abs_mul,
        abs_of_pos σ0]
      ring
    have p : σ*(x.root*|(Q:ℝ)| * r1) = P*r1 := by
      have : |P| = σ*(x.root*|(Q:ℝ)|) := by rw [hP, abs_mul, abs_mul, abs_of_pos σ0, abs_of_nonneg A0]
      rw [abs_of_pos P0] at this; rw [this]; ring
    rw [e, p] at f
    have r0 : (0:ℝ) ≤ r1 := Nat.cast_nonneg _
    calc _ < 0.999*r1/2^50*F := by gcongr
      _ ≤ (0.9999*F)*r1/2^50 := by
        have : 0 ≤ F*r1 := by positivity
        rw [show 0.999*(r1:ℝ)/2^50*F = 0.999*(F*r1)/2^50 by ring, show 0.9999*F*(r1:ℝ)/2^50 = 0.9999*(F*r1)/2^50 by ring]
        gcongr; norm_num
      _ ≤ P*r1/2^50 := by gcongr
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have em : z*half K = z*half K*2^K/2^K := by field_simp
  rw [em]
  generalize z*half K*2^K = m at *
  rcases le_total 0 (P - m) with pos | neg
  · rw [abs_of_nonneg pos] at away
    left
    constructor <;> apply div_lt_div_of_pos_right _ K0 <;> linarith [pf.1, pf.2, vf.1, vf.2]
  · rw [abs_of_nonpos neg] at away
    right; left
    constructor <;> apply div_lt_div_of_pos_right _ K0 <;> linarith [pf.1, pf.2, vf.1, vf.2]

/-! Single inputs. -/

/-- `F` is the function of `f`: the sign of the mix is that of `F x - m/2^w`. -/
def Means (f : Kind) (F : ℝ → ℝ) : Prop := ∀ (g : ℕ) (s : ℤ) (X : ℝ), 0 < X → X*2^g = s → ∀ (m : ℤ) (w : ℕ),
  (0 < mixAt (f.mix g s m w) X → (m:ℝ)/2^w < F X) ∧ (mixAt (f.mix g s m w) X < 0 → F X < (m:ℝ)/2^w)

theorem positive_real {m m' : Mix} {g : ℕ} {s : ℤ} {X : ℝ} (h : positive m m' g s = true) (hX : X*2^g = s)
    (x : |X| ≤ 128) : 0 < mixAt m X ∧ 0 < mixAt m' X := by
  obtain ⟨c, hg, cell, c1, c2, p, p'⟩ := positive_iff h
  have key {m : Mix} (p : m.slack c < m.precise g s c) : 0 < mixAt m X := by
    have n := (abs_le.mp (mix_point (m := m) hg hX x cell c1 c2)).2
    have p := (Int.cast_lt (R := ℝ)).mpr p
    have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
    generalize (3628800:ℝ)*2^1956 = U at *
    exact (mul_pos_iff_of_pos_right U0).mp (by linarith)
  exact ⟨key p, key p'⟩

theorem mix_neg (m : Mix) (X : ℝ) : mixAt (AsIf.Quot.neg m) X = -mixAt m X := by
  unfold mixAt AsIf.Quot.neg; push_cast; ring

/-- **A single input.** -/
theorem nearest_of_right {f : Kind} {F : ℝ → ℝ} (means : Means f F) {g : ℕ} {s : ℤ} {X : ℝ} {y : BitVec 32} (X0 : 0 < X)
    (hX : X*2^g = s) (x : X ≤ 128) (ok : f.right g s y.toNat = true) : Nearest (F X) y := by
  unfold Kind.right at ok
  rw [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨top, ok⟩ := ok
  obtain ⟨lo, hi⟩ := positive_real ok hX (by rwa [abs_of_pos X0])
  rw [mix_neg] at hi
  have above := (means g s X X0 hX (mid y.toNat) 150).2 (by linarith)
  rw [Int.cast_natCast] at above
  change F X < cut y.toNat at above
  rcases Nat.eq_zero_or_pos y.toNat with z | pos
  · have yz : y = 0#32 := BitVec.eq_of_toNat_eq (by rw [z]; rfl)
    rw [z] at above
    rw [yz]
    refine nearest_zero (above.le.trans (le_of_eq ?_))
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  · rw [show Nat.beq y.toNat 0 = false from by
      cases h : Nat.beq y.toNat 0 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true h; omega, Bool.cond_false] at lo
    have below := (means g s X X0 hX (mid (y.toNat-1)) 150).1 lo
    rw [Int.cast_natCast] at below
    exact nearest_between top pos below above

theorem sits_real {f : Kind} {F : ℝ → ℝ} (means : Means f F) {K : ℤ} {g : ℕ} {s : ℤ} {X : ℝ} (X0 : 0 < X)
    (hX : X*2^g = s) (x : X ≤ 128) (ok : f.sits K g s = true) :
    2^K*(1 - 1/2^27) ≤ F X ∧ F X ≤ 2^K*(2*(1 + 1/2^27)) := by
  unfold Kind.sits at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨lo, hi⟩ := positive_real ok.2 hX (by rwa [abs_of_pos X0])
  rw [mix_neg] at hi
  have a := (means g s X X0 hX _ _).1 lo
  have b := (means g s X X0 hX _ _).2 (show _ < 0 by linarith)
  have e : (2:ℝ)^(160 + K).toNat = 2^160*2^K := split_power (by push_cast; ring) (by omega)
  have c1 : (2:ℝ)^187 = 2^160*2^27 := by rw [← pow_add]
  have c2 : (2:ℝ)^186 = 2^160*2^26 := by rw [← pow_add]
  push_cast at a b
  rw [e, c1] at a
  rw [e, c2] at b
  have K0 : (0:ℝ) < 2^K := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) a.le; field_simp; norm_num
  · refine b.le.trans (le_of_eq ?_); field_simp; norm_num

/-! Spans and patches. -/

/-- The polynomials of the cells give `F X` up to the factor `1 ± e`. -/
def Cellwise (f : Kind) (F : ℝ → ℝ) (X e : ℝ) : Prop := ∀ c Y : ℤ, 0 ≤ c → Inside (X - (2*c+1)*(log 2/64)) →
  |(Y:ℝ)/2^80| ≤ 0.010832 → |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 → (((2*c+1)*LN + Y : ℤ) : ℝ)/2^80 = X →
  0 < Poly.eval (f.den c) Y ∧ (f.floor c : ℤ) ≤ Poly.eval (f.num c) Y ∧
    |(2:ℝ)^f.up c*((f.root c : ℝ)/2^100*((Poly.eval (f.num c) Y : ℝ)/(Poly.eval (f.den c) Y : ℝ))) - F X| ≤ e*F X

/-- The polynomials near 0 give `F X` up to the factor `1 ± e`. -/
def Patchwise (f : Kind) (F : ℝ → ℝ) (g : ℕ) (lo s : ℤ) (X e : ℝ) : Prop :=
  0 < Poly.eval (f.pden g) s ∧ (f.pfloor g lo : ℤ) ≤ Poly.eval (f.pnum g) s ∧
    |(Poly.eval (f.pnum g) s : ℝ)/(Poly.eval (f.pden g) s : ℝ) - F X| ≤ e*F X

theorem half_unit {K : ℤ} (h : -126 ≤ K) : half K*2^K = 2^(K - 24) := by
  rw [half_normal h, zpow_sub₀ (by norm_num)]; norm_num; ring

/-- **An input in a span.** `V` is the computed value and `y` the computed word. -/
theorem span_nearest {f : Kind} {F : ℝ → ℝ} (means : Means f F) (hd : ∀ c, f.den c ≠ []) {r : Quot.Span} {hard : List W}
    {e : W → (W → Bool) → Bool} {s : ℤ} {X V e1 e2 : ℝ} {x y : W} (X0 : 0 < X) (x128 : X ≤ 128) (hX : X*2^r.g = s)
    (g60 : r.g ≤ 60) (hp : 40 ≤ r.p) (swept : r.part f 0 r.count = true)
    (points : r.points f hard e 0 r.skip.length = true) (ok : r.sound f = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (hx : wordOf r.g s = x) (soft : x ∉ hard) (fast : ∀ p : W → Bool, e x p = true → p y = true) (F0 : 0 < F X)
    (b1 : 2^r.K*(1 - 1/2^27) ≤ F X) (b2 : F X ≤ 2^r.K*(2*(1 + 1/2^27))) (cell : Cellwise f F X e1)
    (hV : |V - F X| ≤ e2*F X) (small : e1 + e2 ≤ 1/2^32) (room : e1 + 1.01/2^r.p + e2 < 0.999*r.r1/2^50)
    (N : Nearest V y) : Nearest (F X) y := by
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := AsIf.Quot.of_pointRange points sk lo hi
    unfold AsIf.Quot.pointOk at p
    rw [forceWord_eq, hx, Bool.or_eq_true] at p
    exact nearest_of_right means X0 hX x128 (fast _ (p.resolve_left fun m => soft (List.contains_iff_mem.mp m)))
  obtain ⟨c, c1, c2, whole, clear⟩ := Quot.Span.clear ok swept hd lo hi sk
  have step : (r.step:ℝ)*s/2^80 = X := by
    unfold Quot.Span.step
    rw [← hX, show (2:ℝ)^80 = 2^(80-r.g)*2^r.g by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  obtain ⟨inside, size, near⟩ := cell_at (by rwa [abs_of_pos X0]) step c1 c2
  have c0 : 0 ≤ c := by
    have a : (0:ℝ) < r.step*s := by
      have : (0:ℝ) < r.step*s/2^80 := by rw [step]; exact X0
      by_contra n
      linarith [div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (show (0:ℝ) ≤ 2^80 by positivity)]
    have a : (0:ℤ) < r.step*s := by exact_mod_cast a
    have L : (0:ℤ) < LN := by decide
    by_contra n
    have : 2*(c+1)*(LN:ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) L.le
    omega
  obtain ⟨D0, N1, close⟩ := cell c _ c0 inside size near (by
    rw [show (2*c+1)*(LN:ℤ) + (r.step*s - (2*c+1)*LN) = r.step*s by ring]; push_cast; exact step)
  have P0 : (0:ℝ) < 2^(80*r.n) := by positivity
  have num : Poly.eval (r.piece f c).num (r.step*s - (2*c+1)*LN) =
      Poly.eval (f.num c) (r.step*s - (2*c+1)*LN)*2^(80*r.n) := eval_scale _ _ _
  refine piece_nearest (σ := 2^f.up c/2^100/2^(80*r.n)) clear hp F0 (by positivity) D0 ?_ ?_ ?_ b1 b2 hV small room N
  · rw [num]
    show ((f.floor c*2^(80*r.n) : ℕ) : ℤ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_right N1 (by positivity)
  · rw [num]
    refine le_trans (le_of_eq ?_) close
    show |2^f.up c/2^100/2^(80*r.n)*((f.root c : ℝ)*(_/(Poly.eval (f.den c) _ : ℝ))) - F X| = _
    push_cast
    congr 2
    field_simp
  · show 2^f.up c/2^100/2^(80*r.n)*(2:ℝ)^(gapOf r.K - 448 + r.K - f.up c + 80*r.n : ℤ).toNat = _
    rw [split_power (m := 80*r.n) (F := gapOf r.K - 448 + r.K - f.up c) (by push_cast; ring) whole]
    unfold half
    rw [show (gapOf r.K : ℤ) - 448 + r.K - f.up c = 100 + ((gapOf r.K : ℤ) - 548) + r.K - f.up c by ring,
      zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      show (2:ℝ)^(100:ℤ) = 2^100 by norm_cast]
    field_simp

/-- **An input in a patch.** -/
theorem patch_nearest {f : Kind} {F : ℝ → ℝ} (means : Means f F) {r : Quot.Patch} (hd : f.pden r.g ≠ []) {hard : List W}
    {e : W → (W → Bool) → Bool} {s : ℤ} {X V e1 e2 : ℝ} {x y : W} (X0 : 0 < X) (x128 : X ≤ 128) (hX : X*2^r.g = s)
    (hp : 40 ≤ r.p) (K0 : -40 ≤ r.K) (swept : r.swept f = true) (points : r.points f hard e 0 r.skip.length = true)
    (lo : r.lo ≤ s) (hi : s < r.hi)
    (hx : wordOf r.g s = x) (soft : x ∉ hard) (fast : ∀ p : W → Bool, e x p = true → p y = true) (F0 : 0 < F X)
    (b1 : 2^r.K*(1 - 1/2^27) ≤ F X) (b2 : F X ≤ 2^r.K*(2*(1 + 1/2^27))) (patch : Patchwise f F r.g r.lo s X e1)
    (hV : |V - F X| ≤ e2*F X) (small : e1 + e2 ≤ 1/2^32) (room : e1 + 1.01/2^r.p + e2 < 0.999*r.r1/2^50)
    (N : Nearest V y) : Nearest (F X) y := by
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := AsIf.Quot.of_pointRange points sk lo hi
    unfold AsIf.Quot.pointOk at p
    rw [forceWord_eq, hx, Bool.or_eq_true] at p
    exact nearest_of_right means X0 hX x128 (fast _ (p.resolve_left fun m => soft (List.contains_iff_mem.mp m)))
  obtain ⟨D0, N1, close⟩ := patch
  have num : Poly.eval (r.piece f).num s = Poly.eval (f.pnum r.g) s*2^(24*r.n + 64) := eval_scale _ _ _
  refine piece_nearest (σ := 1/2^(24*r.n + 64)) (Quot.Patch.clear swept hd lo hi sk) hp F0 (by positivity) D0 ?_ ?_ ?_ b1 b2
    hV small room N
  · rw [num]
    show ((f.pfloor r.g r.lo*2^(24*r.n + 64) : ℕ) : ℤ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_right N1 (by positivity)
  · rw [num]
    refine le_trans (le_of_eq ?_) close
    show |1/2^(24*r.n + 64)*(((1 : ℕ) : ℝ)*(_/(Poly.eval (f.pden r.g) _ : ℝ))) - F X| = _
    push_cast
    congr 2
    field_simp
  · show 1/2^(24*r.n + 64)*(2:ℝ)^(24*r.n + 40 + r.K : ℤ).toNat = _
    rw [split_power (m := 24*r.n + 64) (F := r.K - 24) (by push_cast; ring) (by omega), half_unit (by omega)]
    field_simp

/-! The polynomials of a cell. `z` is the centre. -/

/-- The table entries: `e^z` and `2e^-z` without their powers of 2. -/
theorem grow_near (c : ℤ) : |(2:ℝ)^(c/32)*((grow c : ℝ)/2^100) - exp ((2*c+1)*(log 2/64))| ≤
    1/2^99*exp ((2*c+1)*(log 2/64)) := by
  obtain ⟨n, l1, l2⟩ := lead_near c
  have M0 : (0:ℝ) < 2^(c/32) := by positivity
  have e : exp ((2*c+1)*(log 2/64)) = 2^(c/32)*(2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) := by
    have e : (c:ℝ) = 32*((c/32 : ℤ) : ℝ) + ((c%32).toNat : ℝ) := by
      exact_mod_cast (by omega : c = 32*(c/32) + ((c%32).toNat : ℤ))
    rw [← rpow_intCast, rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), ← exp_add]
    congr 1
    push_cast
    rw [e]; ring
  have a := abs_le.mp n
  have t : (1:ℝ)/2^100 ≤ 1/2^99*(1 - 1/2^100) := by norm_num
  rw [e]
  unfold grow
  generalize (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) = p at *
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = q at *
  rw [← mul_sub, abs_mul, abs_of_pos M0, abs_sub_comm]
  calc 2^(c/32)*|p - q| ≤ 2^(c/32)*(1/2^99*p) := by
        gcongr
        have : 1/2^99*(1 - 1/2^100) ≤ 1/2^99*p := by gcongr; linarith [a.1]
        linarith
    _ = _ := by ring

theorem fall_near (c : ℤ) : |(2:ℝ)^(-(c/32))*((Sech.root c : ℝ)/2^100) - 2*exp (-((2*c+1)*(log 2/64)))| ≤
    1/2^99*(2*exp (-((2*c+1)*(log 2/64)))) := by
  obtain ⟨n, l1, l2⟩ := Sech.root_near c
  have M0 : (0:ℝ) < 2^(-(c/32)) := by positivity
  have e : 2*exp (-((2*c+1)*(log 2/64))) = 2^(-(c/32))*(2*exp (-((2*c+1)*(log 2/64)))*2^(c/32)) := by
    rw [zpow_neg]; field_simp
  have a := abs_le.mp n
  have t : (1:ℝ)/2^100 ≤ 1/2^99*(1 - 1/2^100) := by norm_num
  rw [e]
  generalize 2*exp (-((2*c+1)*(log 2/64)))*2^(c/32) = p at *
  generalize (Sech.root c : ℝ)/2^100 = q at *
  rw [← mul_sub, abs_mul, abs_of_pos M0, abs_sub_comm]
  calc 2^(-(c/32))*|p - q| ≤ 2^(-(c/32))*(1/2^99*p) := by
        gcongr
        have : 1/2^99*(1 - 1/2^100) ≤ 1/2^99*p := by gcongr; linarith [a.1]
        linarith
    _ = _ := by ring

/-- **The two sums** `e^-z*(e^X ± e^-X)`, up to the error of the Taylor polynomials. -/
theorem sums_near {c Y : ℤ} {X : ℝ} (c0 : 0 ≤ c) (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56) :
    |(Poly.eval (AsIf.Quot.minus c) Y : ℝ)/2^548 - exp (-((2*c+1)*(log 2/64)))*(exp X - exp (-X))| ≤
        0.7605/2^48*(exp (-((2*c+1)*(log 2/64)))*(exp X + exp (-X))) ∧
      |(Poly.eval (plus c) Y : ℝ)/2^548 - exp (-((2*c+1)*(log 2/64)))*(exp X + exp (-X))| ≤
        0.7605/2^48*(exp (-((2*c+1)*(log 2/64)))*(exp X + exp (-X))) ∧
      exp (-((2*c+1)*(log 2/64)))*exp X = exp (X - (2*c+1)*(log 2/64)) := by
  have n2 := Sech.rho_near c0
  have l := ln2_bounds
  have C1 := exp_close inside near (by norm_num)
  have near' : |((-Y : ℤ) : ℝ)/2^80 - -(X - (2*c+1)*(log 2/64))| ≤ 1/2^56 := by
    push_cast; rw [neg_div, ← neg_sub', abs_neg]; exact near
  have C2 := exp_close (by unfold Inside at *; rwa [abs_neg]) near' (by norm_num)
  have T1 := join_near (t := 0.75/2^48) (taylor_near rfl hY) C1 (by norm_num)
  have T2 := join_near (t := 0.75/2^48) (taylor_near (Y := -Y) rfl (by push_cast; rwa [neg_div, abs_neg])) C2
    (by norm_num)
  have s1 := exp_inside inside
  have s2 := exp_inside (d := -(X - (2*c+1)*(log 2/64))) (by unfold Inside at *; rwa [abs_neg])
  have e1 : exp (-((2*c+1)*(log 2/64)))*exp X = exp (X - (2*c+1)*(log 2/64)) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-((2*c+1)*(log 2/64)))*exp (-X) =
      exp (-((2*c+1)*(log 2/64)))*exp (-((2*c+1)*(log 2/64)))*exp (-(X - (2*c+1)*(log 2/64))) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  have p5 : (2:ℝ)^548 = 2^100*2^448 := by rw [← pow_add]
  have hh : (((2^100 : ℕ) : ℤ) : ℝ) = 2^100 := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have d1 : ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ)/2^548 = (Poly.eval taylor Y : ℝ)/2^448 -
      (Sech.rho c : ℝ)/2^100*((Poly.eval taylor (-Y) : ℝ)/2^448) := by
    unfold AsIf.Quot.minus
    rw [eval_pairOf, Int.cast_add, Int.cast_mul, Int.cast_mul, hh, Int.cast_neg, Int.cast_natCast, p5]; field_simp; ring
  have d2 : ((Poly.eval (plus c) Y : ℤ) : ℝ)/2^548 = (Poly.eval taylor Y : ℝ)/2^448 +
      (Sech.rho c : ℝ)/2^100*((Poly.eval taylor (-Y) : ℝ)/2^448) := by
    unfold plus
    rw [eval_pairOf, Int.cast_add, Int.cast_mul, Int.cast_mul, hh, Int.cast_natCast, p5]; field_simp
  rw [d1, d2, mul_sub, mul_add, e2, e1]
  have R0 : (0:ℝ) ≤ (Sech.rho c : ℝ)/2^100 := by positivity
  have r0 : (0:ℝ) ≤ exp (-((2*c+1)*(log 2/64)))*exp (-((2*c+1)*(log 2/64))) := by positivity
  generalize exp (-((2*c+1)*(log 2/64)))*exp (-((2*c+1)*(log 2/64))) = r at *
  generalize exp (X - (2*c+1)*(log 2/64)) = p at *
  generalize exp (-(X - (2*c+1)*(log 2/64))) = i at *
  generalize (Poly.eval taylor Y : ℝ)/2^448 = T at *
  generalize (Poly.eval taylor (-Y) : ℝ)/2^448 = S at *
  generalize (Sech.rho c : ℝ)/2^100 = R at *
  have low : |R*S - r*i| ≤ 0.75/2^48*r + 0.0001/2^48 := by
    have h1 : |S - i| ≤ 0.75/2^48 := T2
    rw [show R*S - r*i = R*(S - i) + -((r - R)*i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg R0, abs_of_nonneg (show 0 ≤ i by linarith [s2.1])]
    have b := abs_le.mp n2
    calc _ ≤ (r + 1/2^98)*(0.75/2^48) + 1/2^98*1.0111 := by gcongr <;> linarith [b.1, s2.2]
      _ = 0.75/2^48*r + (1/2^98*(0.75/2^48) + 1/2^98*1.0111) := by ring
      _ ≤ _ := by gcongr; norm_num
  have T1 : |T - p| ≤ 0.75/2^48 := T1
  have a := abs_le.mp low
  have b := abs_le.mp T1
  have ri := mul_le_mul_of_nonneg_left s2.1 r0
  have bound : 0.75/2^48*(1 + r) + 0.0001/2^48 ≤ 0.7605/2^48*(p + r*i) := by
    have : 0.989*(1 + r) ≤ p + r*i := by linarith [s1.1]
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_, rfl⟩
  · rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- `e^X + e^-X ≤ q*(e^X - e^-X)` from a lower bound of `X`. -/
theorem coth_bound {X x q : ℝ} (h : x ≤ X) (hq : 1 ≤ q) (e : q + 1 ≤ (q - 1)*exp (2*x)) :
    exp X + exp (-X) ≤ q*(exp X - exp (-X)) := by
  have M0 := exp_pos (-X)
  have a : exp (2*x) ≤ exp X*exp X := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have b := inverse_exp X
  have c : (q + 1)*exp (-X) ≤ (q - 1)*exp X := by
    calc (q + 1)*exp (-X) ≤ (q - 1)*exp (2*x)*exp (-X) := by gcongr
      _ ≤ (q - 1)*(exp X*exp X)*exp (-X) := by
        have : 0 ≤ q - 1 := by linarith
        gcongr
      _ = (q - 1)*exp X := by linear_combination (q - 1)*exp X*b
  linarith

/-- The Maclaurin polynomials near 0. -/
theorem series_near {m : Mix} {g : ℕ} {s : ℤ} {X : ℝ} (h : |X| ≤ 1/4) (hX : X*2^g = s) :
    |((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) - mixAt m X| ≤
      (|(m.a:ℝ)| + |(m.b:ℝ)|)*(|X|^3/2^63) := by
  have G0 : (0:ℝ) < 2^g := by positivity
  have len : inverse.length = 15 := rfl
  have val : ((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) = macl m X 0 inverse/2^100 := by
    have h := series_real (m := m) hX inverse 0
    rw [len, show g*15 = 14*g + g by ring, pow_add] at h
    have h : ((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ) = 2^(14*g)*macl m X 0 inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h]; ring
    rw [h, pow_add]; field_simp
  rw [val, macl_split]
  have p := macl_near h
  have q := macl_near (X := -X) (by rwa [abs_neg])
  rw [abs_neg] at q
  unfold mixAt
  generalize macl ⟨1, 0, 0⟩ X 0 inverse/2^100 = u at *
  generalize macl ⟨1, 0, 0⟩ (-X) 0 inverse/2^100 = v at *
  rw [show m.a*u + m.b*v + m.c - (m.a*exp X + m.b*exp (-X) + m.c) = m.a*(u - exp X) + m.b*(v - exp (-X)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  gcongr

/-! The last steps of the functions. -/

theorem sum_nearest {h l : W} (fh : finite h) (fl : finite l) (pos : 0 < realPair ⟨h, l⟩) :
    Nearest (realPair ⟨h, l⟩) (fadd h l) := by
  have e : realPair ⟨h, l⟩ = ((val h + val l : ℤ) : ℝ)/2^149 := by unfold realPair real; push_cast; ring
  have k : 0 < val h + val l := by
    rw [e] at pos
    by_contra n
    have : ((val h + val l : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp n
    linarith [div_nonpos_of_nonpos_of_nonneg this (show (0:ℝ) ≤ 2^149 by positivity)]
  have c := AsIf.Hyp.add_code fh fl (by omega)
  rw [ite_eq_right (by omega), Nat.add_zero] at c
  have N := nearest_code (y := fadd h l) (S := (val h + val l).natAbs) (p := 0) (q := 0)
    (by rw [c, Nat.pow_zero, Nat.mul_one])
  have a : (((val h + val l).natAbs : ℕ) : ℝ) = ((val h + val l : ℤ) : ℝ) := by
    have : (((val h + val l).natAbs : ℕ) : ℤ) = val h + val l := by omega
    rw [← Int.cast_natCast, this]
  rw [a, pow_zero, div_one, mul_one] at N
  rw [e]; exact N

/-- The scaling step for a value down to `2^-20`. -/
theorem scale_wide {t : DF} {k : W} (p : Exp.Pair t.hi t.lo) (lo : 1/2^20 ≤ realPair t)
    (hi : realPair t ≤ 2^28) (hk : k.toInt.natAbs ≤ 512) :
    Nearest (realPair t*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 t k) := by
  have S : realPair t = ((val t.hi + val t.lo : ℤ) : ℝ)/2^149 := by
    unfold realPair real; push_cast; ring
  have pos : 0 < realPair t := lt_of_lt_of_le (by positivity) lo
  have A : ((val t.hi + val t.lo).natAbs : ℝ) = |realPair t| * 2^149 := by
    rw [S, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), Nat.cast_natAbs, Int.cast_abs]; field_simp
  rw [abs_of_pos pos] at A
  have b1 : 2^100 ≤ (val t.hi + val t.lo).natAbs := by
    have : ((2^100 : ℕ) : ℝ) ≤ (val t.hi + val t.lo).natAbs := by
      rw [A]
      calc ((2^100 : ℕ) : ℝ) ≤ 1/2^20*2^149 := by norm_num
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have b2 : (val t.hi + val t.lo).natAbs ≤ 2^200 := by
    have : ((val t.hi + val t.lo).natAbs : ℝ) ≤ ((2^200 : ℕ) : ℝ) := by
      rw [A]
      calc realPair t*2^149 ≤ 2^28*2^149 := by gcongr
        _ ≤ _ := by norm_num
    exact_mod_cast this
  have c := scale_code (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) p b1 b2 (by omega) (by omega) (by omega)
  have r := rounds_code (by intro z; rw [z] at b1; norm_num at b1) c
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  refine plain (by positivity) ?_
  rw [S, e]; exact r

end AsIfReal.Quot

namespace AsIfReal

/-- `sinh x/x`, with its limit 1 at 0. -/
noncomputable def sinhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x/x

end AsIfReal

namespace AsIfReal.SinhOver
open AsIf AsIf.Hyp AsIf.Quot AsIf.SinhOver AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Quot
open AsIf.Exp (LN taylor wordOf gapOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! The function. -/

/-- The definition is one power series, also at 0. -/
theorem sinhc_series (x : ℝ) : HasSum (fun n : ℕ => x^(2*n)/((2*n+1).factorial : ℝ)) (sinhc x) := by
  unfold sinhc
  split
  · rename_i z
    subst z
    have h := hasSum_single (f := fun n : ℕ => (0:ℝ)^(2*n)/((2*n+1).factorial : ℝ)) 0 fun n hn => by
      rw [zero_pow (by omega), zero_div]
    simpa using h
  · rename_i ne
    have h := (Real.hasSum_sinh x).div_const x
    convert h using 1
    funext n
    rw [pow_succ]; field_simp

theorem sinhc_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : sinhc x ≤ sinhc y :=
  hasSum_le (fun n => by gcongr) (sinhc_series x) (sinhc_series y)

theorem sinhc_zero : sinhc 0 = 1 := by unfold sinhc; rw [ite_eq_left rfl]

theorem one_le {x : ℝ} (h : 0 ≤ x) : 1 ≤ sinhc x := by rw [← sinhc_zero]; exact sinhc_mono le_rfl h

theorem of_pos {x : ℝ} (h : 0 < x) : sinhc x = sinh x/x := by unfold sinhc; rw [ite_eq_right h.ne']

theorem sinhc_abs (x : ℝ) : sinhc |x| = sinhc x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; unfold sinhc
    by_cases z : x = 0
    · rw [z]; simp
    · rw [ite_eq_right (by simpa using z), ite_eq_right z, sinh_neg, neg_div_neg_eq]

/-- Twice the numerator. -/
theorem of_exp {x : ℝ} (h : 0 < x) : sinhc x = (exp x - exp (-x))/(2*x) := by
  rw [of_pos h, sinh_eq]; field_simp

theorem means : Means sinhOver sinhc := by
  intro g s X X0 hX m w
  have G0 : (0:ℝ) < 2^g := by positivity
  have W0 : (0:ℝ) < 2^w := by positivity
  have e : mixAt (sinhOver.mix g s m w) X = 2*(2^w*2^g*X)*(sinhc X - m/2^w) := by
    rw [of_exp X0]
    show ((((2^(w+g) : ℕ) : ℤ) : ℤ) : ℝ)*exp X + ((-((2^(w+g) : ℕ) : ℤ) : ℤ) : ℝ)*exp (-X) + ((-(2*m*s) : ℤ) : ℝ) = _
    push_cast
    rw [← hX, pow_add]; field_simp; ring
  rw [e]
  have k : 0 < 2*(2^w*2^g*X) := by positivity
  constructor
  · intro h; linarith [pos_of_mul_pos_right h k.le]
  · intro h
    by_contra n
    linarith [mul_nonneg k.le (show 0 ≤ sinhc X - m/2^w by linarith)]

theorem den_ne (c : ℤ) : sinhOver.den c ≠ [] := by simp [sinhOver]

/-! The polynomials. -/

/-- **A cell.** `q` bounds `coth X`. -/
theorem cell_near {X q : ℝ} (X0 : 0 < X) (hq : 1 ≤ q) (q5 : q ≤ 5)
    (C : exp X + exp (-X) ≤ q*(exp X - exp (-X))) : Cellwise sinhOver sinhc X (0.761*q/2^48) := by
  intro c Y c0 inside hY near whole
  obtain ⟨M1, -, e1⟩ := sums_near c0 inside hY near
  have s1 := exp_inside inside
  have g1 := grow_near c
  have T : (0:ℝ) < 2^548 := by positivity
  have den : ((Poly.eval (sinhOver.den c) Y : ℤ) : ℝ) = X*2*2^548 := by
    have : Poly.eval (sinhOver.den c) Y = ((2*c+1)*LN + Y)*2^469 := by
      show (2*c+1)*(LN:ℤ)*2^469 + Y*(1*2^469 + Y*0) = _; ring
    rw [this, ← whole, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, show (2:ℝ)^548 = 2^79*2^469 by rw [← pow_add]]
    norm_num; ring
  have num : sinhOver.num c = AsIf.Quot.minus c := rfl
  rw [num]
  have up : sinhOver.up c = c/32 := rfl
  have root : sinhOver.root c = grow c := rfl
  rw [up, root, den]
  have ez : exp ((2*c+1)*(log 2/64))*exp (-((2*c+1)*(log 2/64))) = 1 := by rw [← exp_add]; simp
  have E0 := exp_pos (-((2*c+1)*(log 2/64)))
  have Z0 := exp_pos ((2*c+1)*(log 2/64))
  rw [of_exp X0]
  generalize exp (-((2*c+1)*(log 2/64))) = E at *
  generalize exp ((2*c+1)*(log 2/64)) = Z at *
  generalize exp (X - (2*c+1)*(log 2/64)) = p at *
  obtain ⟨S, hS⟩ : ∃ S, S = exp X - exp (-X) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = exp X + exp (-X) := ⟨_, rfl⟩
  have m0 := exp_pos (-X)
  have x0 := exp_pos X
  rw [← hS, ← hP] at C M1
  rw [← hS]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ)/2^548 := ⟨_, rfl⟩
  have hN : ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ) = M*2^548 := by rw [hM]; field_simp
  rw [← hM] at M1
  have P0 : 0 < P := by linarith
  have S0 : 0 < S := by
    by_contra n
    linarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ -S by linarith)]
  have sum : S*(1 + q) ≥ 2*exp X := by linarith
  have ES : 0.3295 ≤ E*S := by
    have a : E*(2*exp X) ≤ E*(S*(1 + q)) := by gcongr
    have b : E*S*(1 + q) ≤ E*S*6 := by gcongr; linarith
    linarith [s1.1]
  have EP : E*P ≤ q*(E*S) := by
    calc E*P ≤ E*(q*S) := by gcongr
      _ = _ := by ring
  have EP5 : E*P ≤ 5*(E*S) := EP.trans (by gcongr)
  have m := abs_le.mp M1
  have M2 : M ≤ 2*(E*S) := by norm_num at m EP5 ⊢; linarith [m.2]
  have M3 : 1/4 ≤ M := by norm_num at m EP5 ES ⊢; linarith [m.1]
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval (sinhOver.den c) Y : ℤ) : ℝ) := by rw [den]; positivity
    exact_mod_cast this
  · have fl : sinhOver.floor c = 2^546 := rfl
    rw [fl]
    have : (((2^546 : ℕ) : ℤ) : ℝ) ≤ ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ) := by
      rw [hN, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^548 = 4*2^546 by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]]
      have : (0:ℝ) < 2^546 := by positivity
      generalize (2:ℝ)^546 = t at *
      calc t = 1/4*(4*t) := by ring
        _ ≤ M*(4*t) := by gcongr
    exact_mod_cast this
  · rw [hN]
    have shape : (2:ℝ)^(c/32)*((grow c : ℝ)/2^100*(M*2^548/(X*2*2^548))) - S/(2*X) =
        ((2:ℝ)^(c/32)*((grow c : ℝ)/2^100)*M - S)/(2*X) := by
      generalize (2:ℝ)^548 = t at *
      field_simp
    rw [shape, abs_div, abs_of_pos (show 0 < 2*X by linarith), show 0.761*q/2^48*(S/(2*X)) = 0.761*q/2^48*S/(2*X) by ring]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    generalize (2:ℝ)^(c/32)*((grow c : ℝ)/2^100) = G at *
    have M0 : 0 < M := by linarith
    have ZM : Z*M ≤ 2*S := by
      calc Z*M ≤ Z*(2*(E*S)) := by gcongr
        _ = 2*S := by linear_combination 2*S*ez
    rw [show G*M - S = (G - Z)*M + Z*(M - E*S) by linear_combination S*ez]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos M0, abs_of_pos Z0]
    have PS : P ≤ q*S := C
    calc |G - Z| * M + Z * |M - E*S| ≤ 1/2^99*Z*M + Z*(0.7605/2^48*(E*P)) := by gcongr
      _ = 1/2^99*(Z*M) + 0.7605/2^48*P := by linear_combination 0.7605/2^48*P*ez
      _ ≤ 1/2^99*(2*S) + 0.7605/2^48*(q*S) := by gcongr
      _ ≤ 0.0005/2^48*(1*S) + 0.7605/2^48*(q*S) := by
        have : (1:ℝ)/2^99*(2*S) ≤ 0.0005/2^48*(1*S) := by
          rw [show (1:ℝ)/2^99*(2*S) = 1/2^98*S by ring, one_mul]
          exact mul_le_mul_of_nonneg_right (by norm_num) S0.le
        linarith
      _ ≤ 0.0005/2^48*(q*S) + 0.7605/2^48*(q*S) := by gcongr
      _ = _ := by ring

/-- **The polynomial near 0.** -/
theorem patch_near {g : ℕ} {lo s : ℤ} {X : ℝ} (X0 : 0 < X) (X4 : X ≤ 1/4) (hX : X*2^g = s) :
    Patchwise sinhOver sinhc g lo s X (1/2^60) := by
  have n := AsIfReal.Quot.series_near (m := ⟨1, -1, 0⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  rw [abs_of_pos X0] at n
  have G0 : (0:ℝ) < 2^g := by positivity
  have T0 : (0:ℝ) < 2^(100 + 13*g) := by positivity
  have head : Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s = s*Poly.eval (sinhOver.pnum g) s := by
    show (Mix.sign ⟨1, -1, 0⟩ 0*_ + s*Poly.eval (sinhOver.pnum g) s : ℤ) = _
    rw [show Mix.sign ⟨1, -1, 0⟩ 0 = 0 from rfl, zero_mul, zero_add]
  have den : ((Poly.eval (sinhOver.pden g) s : ℤ) : ℝ) = 2*2^(100 + 13*g) := by
    show (((2^(101 + 13*g) + s*0 : ℤ)) : ℝ) = _
    push_cast; rw [mul_zero, add_zero, show 101 + 13*g = 1 + (100 + 13*g) by ring, pow_add]; norm_num
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((Poly.eval (sinhOver.pnum g) s : ℤ) : ℝ) := ⟨_, rfl⟩
  rw [head, Int.cast_mul, ← hN, ← hX, show (2:ℝ)^(100 + 14*g) = 2^g*2^(100 + 13*g) by rw [← pow_add]; congr 1; ring,
    show X*2^g*N/(2^g*2^(100 + 13*g)) = X*(N/2^(100 + 13*g)) by field_simp] at n
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = N/2^(100 + 13*g) := ⟨_, rfl⟩
  have eN : N = W*2^(100 + 13*g) := by rw [hW]; field_simp
  rw [← hW] at n
  have F : sinhc X = mixAt ⟨1, -1, 0⟩ X/(2*X) := by rw [of_exp X0]; unfold mixAt; push_cast; ring_nf
  have F1 := one_le X0.le
  have close : |W/2 - sinhc X| ≤ 1/2^66 := by
    have e : W/2 - sinhc X = (X*W - mixAt ⟨1, -1, 0⟩ X)/(2*X) := by rw [F]; field_simp
    rw [e, abs_div, abs_of_pos (show 0 < 2*X by linarith), div_le_iff₀ (by linarith)]
    refine n.trans ?_
    have x2 : X^2 ≤ (1/4)^2 := by gcongr
    norm_num
    calc _ = X^2*X*(1/2^62) := by ring
      _ ≤ (1/4)^2*X*(1/2^62) := by gcongr
      _ ≤ _ := by linarith
  have c := abs_le.mp close
  have W1 : 1 ≤ W := by norm_num at c ⊢; linarith [c.1]
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval (sinhOver.pden g) s : ℤ) : ℝ) := by rw [den]; positivity
    exact_mod_cast this
  · show ((2^(100 + 13*g) : ℕ) : ℤ) ≤ _
    have : (((2^(100 + 13*g) : ℕ) : ℤ) : ℝ) ≤ ((Poly.eval (sinhOver.pnum g) s : ℤ) : ℝ) := by
      rw [← hN, eN]; push_cast
      exact le_mul_of_one_le_left T0.le W1
    exact_mod_cast this
  · rw [den, ← hN, eN, show W*2^(100 + 13*g)/(2*2^(100 + 13*g)) = W/2 by field_simp]
    refine close.trans ?_
    calc (1:ℝ)/2^66 ≤ 1/2^60*1 := by norm_num
      _ ≤ _ := by gcongr

/-! The computed values. -/

/-- The computed value for `2^-13 ≤ x ≤ 1/2`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 < real a) (half : real a ≤ 1/2) :
    ∃ V : ℝ, Nearest V (near a) ∧ |V - sinhc (real a)| ≤ 3/2^48*sinhc (real a) := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  obtain ⟨pair, near⟩ := near_pair fa lo hi
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, poly_cast] at near
  push_cast at near
  rw [ra] at near
  have s := Sinh.series_near pos half
  have F1 := one_le pos.le
  have split : poly AsIf.SinhOver.coeffs (real a*real a) = 1 + real a*real a*poly AsIf.Sinh.coeffs (real a*real a) := by
    show ((2^100 : ℕ) : ℝ)/2^100 + _ = _
    push_cast; congr 1; norm_num
  have series_ok : |poly AsIf.SinhOver.coeffs (real a*real a) - sinhc (real a)| ≤ 0.02/2^48 := by
    rw [split, of_pos pos, show 1 + real a*real a*poly AsIf.Sinh.coeffs (real a*real a) - sinh (real a)/real a =
      (real a + real a*real a*real a*poly AsIf.Sinh.coeffs (real a*real a) - sinh (real a))/real a by field_simp,
      abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact s
  have total : |realPair (series (asif_df_2prod a a)) - sinhc (real a)| ≤ 2.99/2^48 := by
    have a1 := abs_le.mp near
    have a2 := abs_le.mp series_ok
    unfold realPair
    norm_num at a1 a2 ⊢
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have V0 : 0 < realPair (series (asif_df_2prod a a)) := by
    have := (abs_le.mp total).1
    norm_num at this ⊢; linarith
  refine ⟨_, sum_nearest pair.hi pair.lo V0, total.trans ?_⟩
  calc (2.99:ℝ)/2^48 ≤ 3/2^48*1 := by norm_num
    _ ≤ _ := by gcongr

/-- **Division by the argument, and the scaling.** `T` is the numerator with its power of 2. -/
theorem shared_value {d : DF} {a k : W} {T : ℝ} (p : Exp.Pair d.hi d.lo) (fa : finite a) (lo : 1/2 ≤ real a)
    (hi : real a ≤ 128) (h1 : 0.35 ≤ real d.hi) (h2 : real d.hi ≤ 2.1) (hk : k.toInt.natAbs ≤ 250)
    (hT : T = realPair d*(2:ℝ)^k.toInt) :
    ∃ V : ℝ, Nearest V (shared d a k) ∧ |V - T/(2*real a)| ≤ 16.001/2^48*(T/(2*real a)) := by
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have rd : ((Real32.rv d.hi : ℚ) : ℝ) = real d.hi := real_rv _
  obtain ⟨q, near⟩ := over_near p fa (cast_le (by rw [ra]; push_cast; norm_num; linarith))
    (cast_le (by rw [ra]; push_cast; norm_num; linarith)) (cast_le (by rw [rd]; push_cast; norm_num at h1 ⊢; linarith))
    (cast_le (by rw [rd]; push_cast; norm_num at h2 ⊢; linarith))
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, real_rv, real_rv, real_rv] at near
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = realPair (asif_df_div d ⟨a, 0#32⟩) := ⟨_, rfl⟩
  have near : |Q*real a - realPair d| ≤ real d.hi/2^44 := by rw [hQ]; exact near
  have hd := abs_le.mp (pair_ratio p)
  rw [abs_of_pos (by linarith)] at hd
  have D1 : 0.9999*real d.hi ≤ realPair d := by unfold realPair; norm_num at hd h1 ⊢; linarith [hd.1]
  have D2 : realPair d ≤ 1.0001*real d.hi := by unfold realPair; norm_num at hd h1 ⊢; linarith [hd.2]
  have n := abs_le.mp near
  have A0 : 0 < real a := by linarith
  have low : 0.3 ≤ Q*real a := by norm_num at n D1 h1 ⊢; linarith [n.1]
  have high : Q*real a ≤ 3 := by norm_num at n D2 h2 ⊢; linarith [n.2]
  have Q1 : 1/2^20 ≤ Q := by
    by_contra m
    have : Q*real a ≤ 1/2^20*128 := by
      calc Q*real a ≤ 1/2^20*real a := by gcongr; exact (not_le.mp m).le
        _ ≤ _ := by gcongr
    norm_num at this low; linarith
  have Q2 : Q ≤ 2^28 := by
    by_contra m
    have : 2^28*(1/2) ≤ Q*real a := by gcongr; exact (not_le.mp m).le
    norm_num at this high; linarith
  have kk : (k - 1#32).toInt = k.toInt - 1 := AsIf.SinhOver.toInt_pred (by omega) (by omega)
  have N := scale_wide (k := k - 1#32) q (by rw [← hQ]; exact Q1) (by rw [← hQ]; exact Q2) (by rw [kk]; omega)
  rw [← hQ, kk, zpow_sub₀ (by norm_num), zpow_one] at N
  refine ⟨_, N, ?_⟩
  have M0 : (0:ℝ) < 2^k.toInt := by positivity
  have D0 : 0 < realPair d := by norm_num at D1 h1; linarith
  rw [hT]
  generalize (2:ℝ)^k.toInt = M at *
  rw [show Q*(M/2) - realPair d*M/(2*real a) = M/(2*real a)*(Q*real a - realPair d) by field_simp, abs_mul,
    abs_of_pos (show 0 < M/(2*real a) by positivity)]
  have b : real d.hi/2^44 ≤ 16.001/2^48*realPair d := by
    unfold realPair at D0 ⊢
    norm_num at hd h1 ⊢; linarith [hd.1]
  calc _ ≤ M/(2*real a)*(16.001/2^48*realPair d) := by gcongr; exact near.trans b
    _ = _ := by ring

/-- The exponents of the two cores for `1/2 ≤ x ≤ 20`. -/
theorem both_range {X : ℝ} {k j : ℤ} (lo : 1/2 ≤ X) (hi : X ≤ 20) (low : 0.98 ≤ exp X*(2:ℝ)^(-k))
    (high : exp X*(2:ℝ)^(-k) ≤ 2.02) (low' : 0.98 ≤ exp (-X)*(2:ℝ)^(-j))
    (high' : exp (-X)*(2:ℝ)^(-j) ≤ 2.02) : 0 ≤ k ∧ k ≤ 30 ∧ -32 ≤ j ∧ j ≤ 0 := by
  have l := ln2_bounds
  have two (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]
  rw [two, ← exp_add] at low high low' high'
  have small {y : ℝ} (h : y ≤ -1) : exp y ≤ 1/2 := by
    refine (exp_le_exp.mpr h).trans ?_
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra n
  · have c : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have a : 1.19 ≤ X + log 2*((-k : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    linarith [add_one_le_exp (X + log 2*((-k : ℤ) : ℝ))]
  · have c : (31:ℝ) ≤ k := by exact_mod_cast (by omega : 31 ≤ k)
    have a : X + log 2*((-k : ℤ) : ℝ) ≤ -1 := by push_cast; nlinarith [l.1]
    linarith [small a]
  · have c : (j:ℝ) ≤ -33 := by exact_mod_cast (by omega : j ≤ -33)
    have a : 1.4 ≤ -X + log 2*((-j : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    linarith [add_one_le_exp (-X + log 2*((-j : ℤ) : ℝ))]
  · have c : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have a : -X + log 2*((-j : ℤ) : ℝ) ≤ -1 := by push_cast; nlinarith [l.1]
    linarith [small a]

/-- **The difference of the two exponentials**, normalized. -/
theorem difference {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (lo : 1/2 ≤ real a) (hi : real a ≤ 20) {d : DF} {k : W}
    (hd : d = AsIf.Coshm1.minus (core a).1 (core (fneg a)).1 ((core (fneg a)).2 - (core a).2)) (hk : k = (core a).2) :
    Exp.Pair d.hi d.lo ∧ k.toInt.natAbs ≤ 250 ∧ 0.35 ≤ real d.hi ∧ real d.hi ≤ 2.1 ∧
      |realPair d*(2:ℝ)^k.toInt - (exp (real a) - exp (-real a))| ≤
        ((17 + 5*2^e)*(exp (real a) + exp (-real a)) + 3.0404*exp (real a))/2^48 := by
  have C := computed fa he h
  have fn : finite (fneg a) := finite_neg fa
  have vn : val (fneg a) = -val a := neg_val _
  have rn : real (fneg a) = -real a := by unfold real; rw [vn]; push_cast; ring
  have C' := computed fn he (by rw [vn, Int.natAbs_neg]; exact h)
  rw [rn] at C'
  unfold core at hd hk
  generalize asif_exp_df_scaled ⟨a, 0#32⟩ = r at *
  generalize asif_exp_df_scaled ⟨fneg a, 0#32⟩ = r' at *
  obtain ⟨v, k'⟩ := r
  obtain ⟨w, j⟩ := r'
  dsimp only at *
  subst hk
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  obtain ⟨w1, w2, w3, w4⟩ := core_words C'
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  obtain ⟨pair', small', -, err', low', high'⟩ := C'
  obtain ⟨k0, k1, j0, j1⟩ := both_range lo hi low high low' high'
  have kj : (j - k).toInt = j.toInt - k.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> omega
  -- `P = 2^(j-k)` as a rational number.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k.toInt - j.toInt := ⟨(k.toInt - j.toInt).toNat, by omega⟩
  have en : (-(j - k).toInt).toNat = n := by rw [kj]; omega
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^n := ⟨_, rfl⟩
  have cP : (P:ℝ) = (2:ℝ)^(j.toInt - k.toInt) := by
    rw [hP, show j.toInt - k.toInt = -(n:ℤ) by omega, zpow_neg, zpow_natCast]; push_cast; rw [one_div]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2:ℝ)^k.toInt := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = exp (real a)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = exp (-real a)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have P0 : (0:ℝ) < P := by rw [cP]; positivity
  have back : exp (-real a)*(2:ℝ)^(-j.toInt)*P = β := by
    rw [cP, hβ, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [← hα] at err low high
  have inv : (2:ℝ)^(-k.toInt)*N = 1 := by rw [hN, ← zpow_add₀ (by norm_num)]; simp
  have aa : exp (real a) = α*N := by rw [hα, mul_assoc, inv, mul_one]
  have bb : exp (-real a) = β*N := by rw [hβ, mul_assoc, inv, mul_one]
  have A0 : 0 < α := by linarith
  have B0 : 0 < β := by rw [hβ]; positivity
  -- `e^-2a ≤ 1/2`.
  have ratio : β ≤ 0.5*α := by
    have m : exp (-real a)*2 ≤ exp (real a) := by
      have a1 := add_one_le_exp (2*real a)
      have a2 : exp (real a) = exp (-real a)*exp (2*real a) := by rw [← exp_add]; congr 1; ring
      rw [a2]; gcongr; linarith
    rw [aa, bb] at m
    have : β*2 ≤ α := by
      by_contra n
      linarith [mul_lt_mul_of_pos_right (not_le.mp n) N0]
    linarith
  have rv1 : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rv2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have rw1 : ((Real32.rv w.hi : ℚ) : ℝ) = real w.hi := real_rv _
  have rw2 : ((Real32.rv w.lo : ℚ) : ℝ) = real w.lo := real_rv _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^e)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err err' q1
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have er := abs_le.mp err
  have qa : q*α ≤ 1/2^38*α := by gcongr
  have qb : q*β ≤ 1/2^38*β := by gcongr
  have H : real v.hi ≤ 1.0001*α := by
    have := abs_le.mp v3
    norm_num at this qa ⊢; linarith [this.1, er.2]
  have errP : |realPair w*P - β| ≤ q*β := by
    rw [← back, ← sub_mul, abs_mul, abs_of_pos P0, ← mul_assoc]
    gcongr
  have erP := abs_le.mp errP
  have room : real w.hi*P ≤ 0.7*real v.hi := by
    have a1 : real w.hi*P ≤ 1.0001*(realPair w*P) := by
      rw [← mul_assoc]; gcongr
      have := abs_le.mp w3
      norm_num at this ⊢; linarith [this.1]
    have a2 : 0.9999*α ≤ real v.hi := by
      have := abs_le.mp v3
      norm_num at this qa ⊢; linarith [this.2, er.1]
    norm_num at qb a1 a2 ratio ⊢; linarith [erP.2]
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have near := AsIf.Coshm1.minus_near (k := j - k) (P := P) pair pair' (by omega) (by omega)
    (cast_le (by rw [rv1]; push_cast; norm_num at v1 ⊢; linarith)) (cast_le (by rw [rv1]; push_cast; norm_num at v2 ⊢; linarith))
    (cast_le (by rw [rw1]; push_cast; norm_num at w1 ⊢; linarith)) (cast_le (by rw [rw1]; push_cast; norm_num at w2 ⊢; linarith))
    (by rw [en, hP]; field_simp) (cast_le (by push_cast; rw [rv1, rw1]; norm_num at room ⊢; linarith))
  rw [← hd] at near
  obtain ⟨sp, near⟩ := near
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, rv1, rv2, rw1, rw2] at near
  have near : |realPair d - (realPair v - realPair w*P)| ≤ 3.0404*α/2^48 := by
    refine le_trans (le_of_eq (by unfold realPair; rfl)) (near.trans ?_)
    calc _ ≤ 304/100*(1.0001*α)/2^48 := by gcongr
      _ ≤ _ := by gcongr ?_/2^48; linarith
  have diff : |realPair d - (α - β)| ≤ q*(α + β) + 3.0404*α/2^48 := by
    rw [show realPair d - (α - β) = (realPair d - (realPair v - realPair w*P)) + ((realPair v - α) - (realPair w*P - β)) by
      ring]
    refine (abs_add_le _ _).trans ?_
    have := (abs_sub (realPair v - α) (realPair w*P - β))
    linarith
  have tiny : q*(α + β) + 3.0404*α/2^48 ≤ 1/2^35*α := by
    norm_num at qa qb ratio ⊢; linarith
  have df := abs_le.mp (diff.trans tiny)
  have hd := abs_le.mp (pair_ratio sp)
  have s : realPair d = real d.hi + real d.lo := rfl
  have d0 : 0 < real d.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hd
    norm_num at hd df low ratio; linarith [hd.2, df.1]
  rw [abs_of_pos d0] at hd
  refine ⟨sp, by omega, ?_, ?_, ?_⟩
  · norm_num at hd df low ratio ⊢; linarith [hd.2, df.1]
  · norm_num at hd df high ⊢; linarith [hd.1, df.2]
  · rw [← hN, aa, bb, show realPair d*N - (α*N - β*N) = (realPair d - (α - β))*N by ring, abs_mul, abs_of_pos N0]
    calc _ ≤ (q*(α + β) + 3.0404*α/2^48)*N := by gcongr
      _ = _ := by rw [hq]; ring

/-- The largest error of `T` that still counts as small. -/
theorem small_error {c : ℝ} (h : c ≤ 4000) : c/2^48 ≤ 1/2^36 := by
  calc c/2^48 ≤ 4000/2^48 := by gcongr
    _ ≤ _ := by norm_num

/-- A computed numerator within `c/2^48` of `S`, after the division. -/
theorem after_division {S T V X c : ℝ} (X0 : 0 < X) (S0 : 0 < S) (hc : c ≤ 4000)
    (h : |T - S| ≤ c/2^48*S) (hV : |V - T/(2*X)| ≤ 16.001/2^48*(T/(2*X))) :
    |V - S/(2*X)| ≤ (c + 16.002)/2^48*(S/(2*X)) := by
  have k : 0 < 2*X := by linarith
  have t := small_error hc
  have hS : c/2^48*S ≤ 1/2^36*S := by gcongr
  have T1 : T ≤ 1.00001*S := by
    have := (abs_le.mp h).2
    norm_num at hS this ⊢; linarith
  rw [show V - S/(2*X) = (V - T/(2*X)) + (T - S)/(2*X) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos k]
  calc _ ≤ 16.001/2^48*(1.00001*S/(2*X)) + c/2^48*S/(2*X) := by
        gcongr
        exact hV.trans (by gcongr)
    _ = (c + 16.00116001)/2^48*(S/(2*X)) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **The computed value for `1/2 ≤ a ≤ 20`.** `q` bounds `coth a`. -/
theorem middle_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (lo : 1/2 ≤ real a) (hi : real a ≤ 20) {q : ℝ} (hq : 1 ≤ q) (q5 : q ≤ 5)
    (C : exp (real a) + exp (-real a) ≤ q*(exp (real a) - exp (-real a))) :
    ∃ V : ℝ, Nearest V (middle a) ∧
      |V - sinhc (real a)| ≤ ((17 + 5*2^e)*q + 1.5202*(1 + q) + 16.002)/2^48*sinhc (real a) := by
  obtain ⟨p, k, h1, h2, near⟩ := difference fa he h lo hi rfl rfl
  obtain ⟨V, N, hV⟩ := shared_value p fa lo (hi.trans (by norm_num)) h1 h2 k rfl
  refine ⟨V, N, ?_⟩
  have m0 := exp_pos (-real a)
  have x0 := exp_pos (real a)
  rw [of_exp (by linarith)]
  have S0 : 0 < exp (real a) - exp (-real a) := by
    by_contra n
    linarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ -(exp (real a) - exp (-real a)) by linarith)]
  have E1 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
      _ = 128 := by norm_num
  have E0 : (0:ℝ) < 2^e := by positivity
  refine after_division (by linarith) S0 ?_ (near.trans ?_) hV
  · calc (17 + 5*2^e)*q + 1.5202*(1 + q) ≤ (17 + 5*128)*5 + 1.5202*(1 + 5) := by gcongr
      _ ≤ _ := by norm_num
  · generalize exp (real a) = x at *
    generalize exp (-real a) = m at *
    have x1 : x ≤ (1 + q)/2*(x - m) := by linarith
    calc _ ≤ ((17 + 5*2^e)*(q*(x - m)) + 3.0404*((1 + q)/2*(x - m)))/2^48 := by gcongr
      _ = _ := by ring

/-- `e^n` from below. -/
theorem exp_nat (n : ℕ) : (2.718:ℝ)^n ≤ exp n := by
  have e : exp (n:ℝ) = exp 1^n := by rw [← exp_natCast_mul, mul_one]
  have := Real.exp_one_gt_d9
  rw [e]; gcongr; norm_num at this ⊢; linarith

/-- **The computed value from 20 on**, where `e^-a` is left out. -/
theorem top_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (lo : 20 ≤ real a) (hi : real a ≤ 128) :
    ∃ V : ℝ, Nearest V (AsIf.SinhOver.top a) ∧
      |V - sinhc (real a)| ≤ (17 + 5*2^e + 0.02 + 16.002)/2^48*sinhc (real a) := by
  have C := computed fa he h
  unfold AsIf.SinhOver.top core
  generalize asif_exp_df_scaled ⟨a, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have ks : k.toInt.natAbs ≤ 250 := by
    have l := ln2_bounds
    have two (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]
    rw [two, ← exp_add] at low high
    by_contra n
    rcases (by omega : 251 ≤ k.toInt ∨ k.toInt ≤ -251) with c | c
    · have c : (251:ℝ) ≤ k.toInt := by exact_mod_cast c
      have t : real a + log 2*((-k.toInt : ℤ) : ℝ) ≤ -1 := by push_cast; nlinarith [l.1]
      have d : exp (-1) ≤ 1/2 := by
        rw [exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
      linarith [exp_le_exp.mpr t]
    · have c : (k.toInt:ℝ) ≤ -251 := by exact_mod_cast c
      have t : 2 ≤ real a + log 2*((-k.toInt : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
      linarith [add_one_le_exp (real a + log 2*((-k.toInt : ℤ) : ℝ))]
  obtain ⟨V, N, hV⟩ := shared_value pair fa (by linarith) hi (by norm_num at w1 ⊢; linarith) (by norm_num at w2 ⊢; linarith) ks rfl
  refine ⟨V, N, ?_⟩
  have m0 := exp_pos (-real a)
  have x0 := exp_pos (real a)
  have E1 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
      _ = 128 := by norm_num
  have E0 : (0:ℝ) < 2^e := by positivity
  have M0 : (0:ℝ) < 2^k.toInt := by positivity
  have near : |realPair v*(2:ℝ)^k.toInt - exp (real a)| ≤ (17 + 5*2^e)/2^48*exp (real a) := by
    have inv : (2:ℝ)^(-k.toInt)*(2:ℝ)^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    have aa : exp (real a) = exp (real a)*(2:ℝ)^(-k.toInt)*(2:ℝ)^k.toInt := by rw [mul_assoc, inv, mul_one]
    rw [aa, ← sub_mul, abs_mul, abs_of_pos M0, ← mul_assoc]
    gcongr
  -- `e^-a` against `e^a`.
  have rest : exp (-real a) ≤ 1/2^54*exp (real a) := by
    have a1 : exp (real a) = exp (-real a)*exp (2*real a) := by rw [← exp_add]; congr 1; ring
    have a2 : (2.718:ℝ)^40 ≤ exp (2*real a) := (exp_nat 40).trans (exp_le_exp.mpr (by push_cast; linarith))
    have a3 : (2:ℝ)^54 ≤ 2.718^40 := by norm_num
    rw [a1]
    calc exp (-real a) = 1/2^54*(exp (-real a)*2^54) := by field_simp
      _ ≤ _ := by gcongr; exact a3.trans a2
  rw [of_exp (by linarith)]
  have S0 : 0 < exp (real a) - exp (-real a) := by norm_num at rest ⊢; linarith
  refine after_division (by linarith) S0 ?_ ?_ hV
  · calc (17:ℝ) + 5*2^e + 0.02 ≤ 17 + 5*128 + 0.02 := by gcongr
      _ ≤ _ := by norm_num
  · generalize exp (real a) = x at *
    generalize exp (-real a) = m at *
    generalize realPair v*(2:ℝ)^k.toInt = T at *
    have x1 : x ≤ (1 + 1/2^53)*(x - m) := by norm_num at rest ⊢; linarith
    have c0 : (17:ℝ) + 5*2^e ≤ 657 := by linarith
    calc |T - (x - m)| = |(T - x) + m| := by congr 1; ring
      _ ≤ (17 + 5*2^e)/2^48*x + 1/2^54*x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos m0]; exact add_le_add near rest
      _ = (17 + 5*2^e + 1/2^6)/2^48*x := by ring
      _ ≤ (17 + 5*2^e + 1/2^6)/2^48*((1 + 1/2^53)*(x - m)) := by gcongr
      _ = (17 + 5*2^e + 1/2^6 + (17 + 5*2^e + 1/2^6)/2^53)/2^48*(x - m) := by ring
      _ ≤ (17 + 5*2^e + 0.02)/2^48*(x - m) := by
        have : ((17:ℝ) + 5*2^e + 1/2^6)/2^53 ≤ 1000/2^53 := by gcongr; norm_num; linarith
        have t : (1:ℝ)/2^6 + 1000/2^53 ≤ 0.02 := by norm_num
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) S0.le
        linarith

/-! Ranges. -/

/-- A bound of `coth` for the inputs of each span. -/
noncomputable def coth (g : ℕ) : ℝ :=
  if g = 25 then 4.1 else if g = 24 then 2.165 else if g = 23 then 1.3135 else if g = 22 then 1.038 else 1.001

theorem coth_ok {g : ℕ} {X : ℝ} (g1 : 17 ≤ g) (g2 : g ≤ 25) (h : 2^23/2^g ≤ X) :
    1 ≤ coth g ∧ coth g ≤ 5 ∧ exp X + exp (-X) ≤ coth g*(exp X - exp (-X)) := by
  have half : (1.6458:ℝ) ≤ exp (1/2) := by
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have one : (2.718:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have two : (2.718:ℝ)^2 ≤ exp 2 := by simpa using exp_nat 2
  have four : (2.718:ℝ)^4 ≤ exp 4 := by simpa using exp_nat 4
  have eight : (2.718:ℝ)^8 ≤ exp 8 := by simpa using exp_nat 8
  unfold coth
  split
  · rename_i e; subst e
    refine ⟨by norm_num, by norm_num, coth_bound (x := 1/4) (le_trans (by norm_num) h) (by norm_num) ?_⟩
    rw [show (2:ℝ)*(1/4) = 1/2 by norm_num]; norm_num at half ⊢; linarith
  split
  · rename_i e; subst e
    refine ⟨by norm_num, by norm_num, coth_bound (x := 1/2) (le_trans (by norm_num) h) (by norm_num) ?_⟩
    rw [show (2:ℝ)*(1/2) = 1 by norm_num]; norm_num at one ⊢; linarith
  split
  · rename_i e; subst e
    refine ⟨by norm_num, by norm_num, coth_bound (x := 1) (le_trans (by norm_num) h) (by norm_num) ?_⟩
    rw [show (2:ℝ)*1 = 2 by norm_num]; norm_num at two ⊢; linarith
  split
  · rename_i e; subst e
    refine ⟨by norm_num, by norm_num, coth_bound (x := 2) (le_trans (by norm_num) h) (by norm_num) ?_⟩
    rw [show (2:ℝ)*2 = 4 by norm_num]; norm_num at four ⊢; linarith
  · refine ⟨by norm_num, by norm_num, coth_bound (x := 4) (le_trans ?_ h) (by norm_num) ?_⟩
    · have : (2:ℝ)^g ≤ 2^21 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [le_div_iff₀ (by positivity)]
      calc 4*(2:ℝ)^g ≤ 4*2^21 := by gcongr
        _ = _ := by norm_num
    · rw [show (2:ℝ)*4 = 8 by norm_num]; norm_num at eight ⊢; linarith

/-- The inputs of a binade. -/
theorem inputs {X : ℝ} {g : ℕ} {s : ℤ} (hX : X*2^g = s) (s1 : 2^23 ≤ s) (s2 : s ≤ 2^24) :
    0 < X ∧ 2^23/2^g ≤ X ∧ X ≤ 2^24/2^g := by
  have G : (0:ℝ) < 2^g := by positivity
  have a : (2:ℝ)^23 ≤ s := by exact_mod_cast s1
  have b : (s : ℝ) ≤ 2^24 := by exact_mod_cast s2
  rw [← hX] at a b
  have c : 2^23/2^g ≤ X := by rw [div_le_iff₀ G]; exact a
  exact ⟨lt_of_lt_of_le (by positivity) c, c, by rw [le_div_iff₀ G]; exact b⟩

theorem below_128 {X : ℝ} {g : ℕ} (g1 : 17 ≤ g) (h : X ≤ 2^24/2^g) : X ≤ 128 := by
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc (2:ℝ)^24 = 128*2^17 := by norm_num
    _ ≤ _ := by gcongr; norm_num

/-- The binade of the values between two inputs of the same binade. -/
theorem binade {g : ℕ} {K lo hi s : ℤ} {X : ℝ} (g1 : 17 ≤ g) (hX : X*2^g = s) (l0 : 0 < lo) (h24 : hi ≤ 2^24)
    (h1 : lo ≤ s) (h2 : s < hi) (o1 : sinhOver.sits K g lo = true) (o2 : sinhOver.sits K g (hi-1) = true) :
    2^K*(1 - 1/2^27) ≤ sinhc X ∧ sinhc X ≤ 2^K*(2*(1 + 1/2^27)) := by
  have G : (0:ℝ) < 2^g := by positivity
  have at' {t : ℤ} (t0 : 0 < t) (t1 : t ≤ 2^24) : 0 < (t:ℝ)/2^g ∧ (t:ℝ)/2^g*2^g = t ∧ (t:ℝ)/2^g ≤ 128 := by
    have a : (0:ℝ) < t := by exact_mod_cast t0
    have b : (t:ℝ) ≤ 2^24 := by exact_mod_cast t1
    exact ⟨by positivity, by field_simp, below_128 g1 (by gcongr)⟩
  have l := at' l0 (by omega)
  have u := at' (t := hi-1) (by omega) (by omega)
  have X1 : (lo:ℝ)/2^g ≤ X := by
    rw [div_le_iff₀ G, hX]; exact_mod_cast h1
  have X2 : X ≤ ((hi-1 : ℤ) : ℝ)/2^g := by
    rw [le_div_iff₀ G, hX]; exact_mod_cast (by omega : s ≤ hi-1)
  exact ⟨(sits_real means l.1 l.2.1 l.2.2 o1).1.trans (sinhc_mono l.1.le X1),
    (sinhc_mono (l.1.le.trans X1) X2).trans (sits_real means u.1 u.2.1 u.2.2 o2).2⟩

/-- What a span proves about a computed value. -/
theorem of_span {a y : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 17 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s) (s2 : s < last g)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - sinhc (real a)| ≤ e2*sinhc (real a))
    (small : 0.761*coth g/2^48 + e2 ≤ 1/2^32)
    (room : 0.761*coth g/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + e2 < 0.999*rate g/2^50)
    (N : Nearest V y) : Nearest (sinhc (real a)) y := by
  have s24 : s < 2^24 := by unfold last limit at s2; split at s2 <;> omega
  obtain ⟨r, mem, rg, lo, hi⟩ := find_span g1 g2 s1 s2
  obtain ⟨swept, points, ok⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  simp only [spanFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨r1, rp⟩, l0⟩, h24⟩ := fit
  simp only [Quot.Span.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨sound, o1⟩, o2⟩ := ok
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := inputs hX s1 s24.le
  obtain ⟨q1, q5, C⟩ := coth_ok g1 g2 X1
  subst rg
  have F0 : 0 < sinhc (real a) := by linarith [one_le X0.le]
  obtain ⟨b1, b2⟩ := binade g1 hX l0 h24 lo hi o1 o2
  have P : (40 ≤ r.p) ∧ (r.p = if r.g ≤ 20 then 46 else 52) := ⟨by rw [rp]; split <;> omega, rp⟩
  refine span_nearest means den_ne X0 (below_128 g1 X2) hX (by omega) P.1 swept points sound lo hi w soft
    (fun p h => by rw [← o]; exact fast_sound h) F0 b1 b2 (cell_near X0 q1 q5 C) hV small ?_ N
  rw [r1, P.2]; exact room

/-- What a patch proves about a computed value. -/
theorem of_patch {a y : W} {g : ℕ} {s : ℤ} {V : ℝ} (g1 : 26 ≤ g) (g2 : g ≤ 36) (s1 : 2^23 ≤ s) (s2 : s < 2^24)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - sinhc (real a)| ≤ 3/2^48*sinhc (real a)) (N : Nearest V y) : Nearest (sinhc (real a)) y := by
  obtain ⟨r, mem, rg, lo, hi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points, ok⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  simp only [patchFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨r1, rp⟩, l0⟩, h24⟩ := fit
  simp only [Quot.Patch.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨K0, o1⟩, o2⟩ := ok
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := inputs hX s1 s2.le
  subst rg
  have F0 : 0 < sinhc (real a) := by linarith [one_le X0.le]
  obtain ⟨b1, b2⟩ := binade (by omega) hX l0 h24 lo hi o1 o2
  have X4 : real a ≤ 1/4 := by
    refine X2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  refine patch_nearest means (by simp [sinhOver]) X0 (X4.trans (by norm_num)) hX (by rw [rp]; norm_num) K0 swept points
    lo hi w soft (fun p h => by rw [← o]; exact fast_sound h) F0 b1 b2 (patch_near X0 X4 hX) hV (by norm_num) ?_ N
  rw [r1, rp]; norm_num

theorem fle_nat {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    fle a b = decide (a.toNat ≤ b.toNat) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have fb : finite b := by unfold finite; rw [F_sign, F_inf]; omega
  have ca := val_code a
  have cb := val_code b
  rw [Nat.mod_eq_of_lt (by omega)] at ca cb
  have a0 := ca.2.1 (by omega)
  have b0 := cb.2.1 (by omega)
  rw [Bool.eq_iff_iff, fle_iff fa fb, decide_eq_true_eq, ← value_le]
  omega

theorem outcome_eq {a : W} (h : a.toNat < 0x7f800000) : outcome a =
    if a.toNat ≤ 0x3f000000 then near a else if 0x41a00000 ≤ a.toNat then AsIf.SinhOver.top a else middle a := by
  unfold outcome
  rw [fle_nat h (by decide), fle_nat (by decide) h, show (0x3f000000#32 : W).toNat = 0x3f000000 from rfl,
    show (0x41a00000#32 : W).toNat = 0x41a00000 from rfl]
  by_cases p : a.toNat ≤ 0x3f000000
  · rw [decide_eq_true p, cond_t, ite_eq_left p]
  · rw [decide_eq_false p, cond_f, ite_eq_right p]
    by_cases q : 0x41a00000 ≤ a.toNat
    · rw [decide_eq_true q, cond_t, ite_eq_left q]
    · rw [decide_eq_false q, cond_f, ite_eq_right q]

/-- The room of the spans from `1/2` on. -/
theorem rooms {g : ℕ} (g1 : 17 ≤ g) (g2 : g ≤ 24) :
    0.761*coth g/2^48 + ((17 + 5*2^(24-g))*coth g + 1.5202*(1 + coth g) + 16.002)/2^48 ≤ (1:ℝ)/2^32 ∧
    0.761*coth g/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) +
      ((17 + 5*2^(24-g))*coth g + 1.5202*(1 + coth g) + 16.002)/2^48 < (0.999*rate g/2^50 : ℝ) := by
  interval_cases g <;> norm_num [coth, rate]

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x39000000 ≤ a.toNat)
    (h2 : a.toNat < 0x42bbeaee) (soft : a ∉ hardWords) : Nearest (sinhc (real a)) (outcome a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have o := outcome_eq (a := a) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := inputs hX (by omega) (by omega)
  have sl : s < last g := by unfold last limit; split <;> omega
  by_cases n : a.toNat ≤ 0x3f000000
  · rw [ite_eq_left n] at o
    have half : real a ≤ 1/2 := by
      by_cases g24 : g = 24
      · have : s = 2^23 := by omega
        subst g24 this
        have : real a*2^24 = 2^23 := by rw [hX]; norm_num
        norm_num at this ⊢; linarith
      · refine X2.trans ?_
        have : (2:ℝ)^25 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    have v := val_code a
    rw [Nat.mod_eq_of_lt low] at v
    obtain ⟨V, N, hV⟩ := near_value fa
      (by rw [v.1, show 2^136 = value F.n 0x39000000 by decide +kernel]; exact value_le.mpr h1)
      (by rw [v.1, show 2^148 = value F.n 0x3f000000 by decide +kernel]; exact value_le.mpr n) X0 half
    rw [o]
    by_cases g26 : 26 ≤ g
    · exact of_patch g26 (by omega) (by omega) (by omega) e w soft o hV N
    · have g45 : g = 25 ∨ g = 24 := by omega
      refine of_span (by omega) (by omega) (by omega) sl e w soft o hV ?_ ?_ N
      · rcases g45 with rfl | rfl <;> norm_num [coth]
      · rcases g45 with rfl | rfl <;> norm_num [coth, rate]
  rw [ite_eq_right n] at o
  have g17 : 17 ≤ g := by omega
  have g24 : g ≤ 24 := by omega
  have size := size_bound (n := 149 + (24-g)) e (by omega) (by omega)
  have lo : 1/2 ≤ real a := by
    refine le_trans ?_ X1
    rw [le_div_iff₀ (by positivity)]
    calc 1/2*(2:ℝ)^g ≤ 1/2*2^24 := by gcongr; norm_num
      _ = _ := by norm_num
  obtain ⟨q1, q5, C⟩ := coth_ok g17 (by omega) X1
  obtain ⟨r1, r2⟩ := rooms g17 g24
  -- 20 in the units of the binade.
  have twenty : value F.n 0x41a00000 = 20*2^149 := by decide +kernel
  have v := val_code a
  rw [Nat.mod_eq_of_lt low] at v
  have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by
    unfold real; rw [show val a = ((value F.n a.toNat : ℕ) : ℤ) by have := v.2.1 low; omega, Int.cast_natCast]
  by_cases m : 0x41a00000 ≤ a.toNat
  · rw [ite_eq_left m] at o
    have big : 20 ≤ real a := by
      rw [ra, le_div_iff₀ (by positivity)]
      have : 20*2^149 ≤ value F.n a.toNat := by rw [← twenty]; exact value_le.mpr m
      exact_mod_cast this
    obtain ⟨V, N, hV⟩ := top_value fa (by omega) size big (below_128 g17 X2)
    rw [o]
    refine of_span g17 (by omega) (by omega) sl e w soft o (hV.trans ?_) r1 r2 N
    have F0 := one_le X0.le
    have E0 : (0:ℝ) < 2^(24-g) := by positivity
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by linarith)
    have : (17 + 5*(2:ℝ)^(24-g))*1 ≤ (17 + 5*(2:ℝ)^(24-g))*coth g := by gcongr
    linarith
  · rw [ite_eq_right m] at o
    have hi : real a ≤ 20 := by
      rw [ra, div_le_iff₀ (by positivity)]
      have : value F.n a.toNat ≤ 20*2^149 := by rw [← twenty]; exact value_le.mpr (by omega)
      exact_mod_cast this
    obtain ⟨V, N, hV⟩ := middle_value fa (by omega) size lo hi q1 q5 C
    rw [o]
    exact of_span g17 (by omega) (by omega) sl e w soft o hV r1 r2 N

/-- `|x| < 2^-13`: the result is 1. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (sinhc (real x)) 0x3f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have up : (val x).natAbs ≤ 2^136 := by
    rw [(val_code x).1, show 2^136 = value F.n 0x39000000 by decide +kernel]
    exact value_le.mpr h.le
  have x1 : |real x| ≤ 1/2^13 := by
    unfold real
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, ← Int.cast_abs, ← Nat.cast_natAbs]
    have : ((val x).natAbs : ℝ) ≤ ((2^136 : ℕ) : ℝ) := by exact_mod_cast up
    refine this.trans ?_
    norm_num
  rw [← sinhc_abs]
  have m := sinhc_mono (abs_nonneg _) x1
  have l := one_le (abs_nonneg (real x))
  have p : sinhc (1/2^13) < 1 + 1/2^24 := by
    have s := (abs_le.mp (Sinh.series_near (X := 1/2^13) (by norm_num) (by norm_num))).1
    rw [of_pos (by norm_num), div_lt_iff₀ (by norm_num)]
    simp only [AsIf.Sinh.coeffs, poly] at s
    norm_num at s ⊢; linarith
  exact nearest_one (by norm_num at l ⊢; linarith) (by linarith)

/-- `x ≥ 93.96`: overflow. -/
theorem high_value {a : W} (h : 0x42bbeaee ≤ a.toNat) (h' : a.toNat < 2^31) : (2:ℝ)^128*(1 + 1/2^20) ≤ sinhc (real a) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xbbeaee*2^132 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42bbeaee ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42bbeaee = 0xbbeaee*2^132 by decide +kernel, ← c] at this
    omega
  have X : ((limit : ℤ) : ℝ)/2^17 ≤ real a := by
    unfold real limit
    rw [le_div_iff₀ T]
    have : ((0xbbeaee*2^132 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have X0 : 0 < ((limit : ℤ) : ℝ)/2^17 := by unfold limit; push_cast; positivity
  refine le_trans ?_ (sinhc_mono X0.le X)
  have p := (positive_real (X := ((limit : ℤ) : ℝ)/2^17) limit_top (by field_simp) (by
    rw [abs_of_pos X0]; unfold limit; push_cast; norm_num)).1
  have := (means 17 limit _ X0 (by field_simp) _ _).1 p
  refine le_trans (le_of_eq ?_) this.le
  push_cast; norm_num

theorem high_rounds {a : W} (h : 0x42bbeaee ≤ a.toNat) (h' : a.toNat < 2^31) :
    Nearest (sinhc (real a)) 0x7f800000#32 := by
  have := high_value h h'
  exact nearest_top (by norm_num at this ⊢; linarith)

/-- Between the overflow of the function and the branch for it, the arithmetic overflows. -/
theorem top_infinite {a : W} (fa : finite a) (h : 0x42bbeaee ≤ a.toNat) (h' : a.toNat < 0x42bc0000) :
    outcome a = 0x7f800000#32 := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have g17 : g = 17 := by omega
  subst g17
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := inputs hX (by omega) (by omega)
  rw [outcome_eq (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨V, N, hV⟩ := top_value (e := 7) fa (by omega) (size_bound e (by omega) (by omega))
    (le_trans (by norm_num) X1) (X2.trans (by norm_num))
  have big := high_value h (by omega)
  refine N.unique (nearest_top ?_)
  have := (abs_le.mp hV).1
  norm_num at this big ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (sinhc |real x|) (as_if_sinh_over_xf_cr x) := by
  have m := hard_mag h
  have ok := List.all_eq_true.mp entries_ok _ m
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, even⟩ := ok
  have same : as_if_sinh_over_xf_cr x = as_if_sinh_over_xf_cr (x &&& 0x7fffffff#32) := by
    have e := mag_eq x
    have lt := x.isLt
    by_cases s : x.toNat < 2^31
    · exact congrArg _ (BitVec.eq_of_toNat_eq (by rw [e]; omega))
    · rw [← even]; refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega
  rw [same, ← mag_real]
  generalize x &&& 0x7fffffff#32 = a at *
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨X0, -, X2⟩ := inputs hX (by omega) (by omega)
  exact AsIfReal.Quot.nearest_of_right means X0 hX (below_128 g17 X2) b

end AsIfReal.SinhOver

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.SinhOver AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.SinhOver

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-- **`as_if_sinh_over_xf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `sinh x/x`, ties to even, with overflow to infinity. At 0 the function is 1. -/
theorem sinh_over_xf_correct {x : BitVec 32} (fx : finite x) : Nearest (sinhc (real x)) (as_if_sinh_over_xf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← sinhc_abs]
  by_cases top : 0x42bc0000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega), ← ra]; exact high_rounds (by omega) (by omega)
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact hard_rounds hard
  rw [AsIf.SinhOver.ordinary (by omega) (by omega) hard, ← ra]
  have soft : x &&& 0x7fffffff#32 ∉ hardWords := fun h => hard (hard_both h)
  by_cases high : 0x42bbeaee ≤ x.toNat % 2^31
  · rw [top_infinite fa (by omega) (by omega)]
    exact high_rounds (by omega) (by omega)
  · exact ordinary_rounds fa (by omega) (by omega) (by omega) soft

/-- The remaining inputs: both infinities give `+inf`, and a NaN gives a NaN. -/
theorem sinh_over_xf_special : as_if_sinh_over_xf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_sinh_over_xf_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sinh_over_xf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  rw [AsIf.SinhOver.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
