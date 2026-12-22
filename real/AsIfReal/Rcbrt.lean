import AsIfReal.Rsqrt1p
import AsIf.MathCore.RcbrtMain
import AsIf.MathCore.RcbrtPoints
import AsIf.MathCore.RcbrtSeed

/-!
**The C function `as_if_rcbrtf_cr` rounds `1/cbrt x` correctly for every binary32 input.**

For `X = 2^r*m` with `m` in `[1,2)`, the arithmetic of the core gives a value `v` with
`|X*v^3 - 1| ≤ 7/2^47` and rounds it once. `Rcbrt.far_all` keeps `X^(-1/3)` at least `2^-44`
from every midpoint outside the listed inputs, so `v` rounds like `X^(-1/3)`; `Rcbrt.listed`
checks the listed inputs. Both end in the integer comparisons of `Rcbrt.Right`.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace RcbrtReal
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p

variable {a b q : W} {r : DF}

theorem mono {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A word of at least `2^-40` is a multiple of `2^-63`. -/
theorem dvd_big (h : 1/2^40 ≤ real a) : (2^86 : ℤ) ∣ val a := by
  apply Program.dvd_of_large
  rw [real_rv] at h
  have h' : ((1/2^40 : ℚ) : ℝ) ≤ ((Real32.rv a : ℚ) : ℝ) := by push_cast; exact h
  exact Rat.cast_le.mp h'

/-- `TwoProd` of factors of at least `2^-40` is exact, and its low part is at most half a unit
of its high part. -/
theorem prod_ok (ha : finite a) (hb : finite b) (hp : finite (fmul a b)) (la : 1/2^40 ≤ real a)
    (lb : 1/2^40 ≤ real b) : Ok (asif_df_2prod a b) ∧ dv (asif_df_2prod a b) = real a * real b := by
  have r := product_result ha hb hp
  obtain ⟨x, hx⟩ := dvd_big la
  obtain ⟨y, hy⟩ := dvd_big lb
  have eq := r.exact.mpr ⟨2^23*x*y, by rw [hx, hy]; change _ = (2^149 : Int)*_; grind⟩
  change val a * val b = (2^149 : ℤ) * (val (fmul a b) + val (prodError a b)) at eq
  have bd := r.product.bound
  have mg := r.product.mag
  generalize round F (Product.scale F) (val a * val b).natAbs = i at bd mg
  change 2 * (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs ≤ 2^149 * spacing F.n i
    at bd
  have k : (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs =
      2^149 * (val (prodError a b)).natAbs := by
    rw [eq, show (2^149 : ℤ) * (val (fmul a b) + val (prodError a b)) -
      ((2^149 : ℕ) : ℤ) * val (fmul a b) = (2^149 : ℤ) * val (prodError a b) by push_cast; ring,
      Int.natAbs_mul]
    rfl
  rw [k] at bd
  have two : 2 * (val (prodError a b)).natAbs ≤ spacing F.n i := by
    generalize (val (prodError a b)).natAbs = E at bd
    generalize spacing F.n i = S at bd ⊢
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.two_pow_pos 149)
  have small : 2^24 * (val (prodError a b)).natAbs ≤ (val (fmul a b)).natAbs := by
    change _ ≤ (val (mul a b)).natAbs
    rw [← mg]
    rcases Real32.spacing_le i with h | h <;> omega
  refine ⟨⟨hp, r.low, ?_⟩, ?_⟩
  · unfold real; exact natAbs_real small
  · have eqR : (val a : ℝ) * val b = 2^149 * (val (fmul a b) + val (prodError a b)) := by
      exact_mod_cast eq
    unfold dv real
    change (val (fmul a b) : ℝ)/2^149 + (val (prodError a b) : ℝ)/2^149 =
      (val a : ℝ)/2^149 * ((val b : ℝ)/2^149)
    rw [div_mul_div_comm, eqR]
    field_simp

/-- `p - 1` for a pair `p` near 1, like `residual_real` with the other sign. -/
theorem residual_neg {p : DF} (o : Ok p) (h : |dv p - 1| ≤ 1/2^21) :
    let d := asif_df_add_f p (fneg 0x3f800000#32)
    finite d.hi ∧ finite d.lo ∧ |real d.hi| ≤ 1/2^20 ∧ |real d.lo| ≤ 1/2^40 ∧
      |dv d - (dv p - 1)| ≤ 303/100/2^48 := by
  obtain ⟨one, r1⟩ := real_one
  have ps := ok_parts o
  have dp : dv p = real p.hi + real p.lo := rfl
  have h' := abs_le.mp h
  have dpa : |dv p| = dv p := abs_of_pos (by norm_num at *; linarith)
  rw [dpa] at ps
  have q := o.small
  rw [abs_of_pos (hi_pos o (by norm_num at *; linarith))] at ps q
  have L := abs_le.mp q
  have f1 : finite (fneg 0x3f800000#32) := finite_neg one
  have v1 : real (fneg 0x3f800000#32) = -1 := by rw [real_neg, r1]
  intro d
  change finite (asif_df_add_f _ _).hi ∧ finite (asif_df_add_f _ _).lo ∧
    |real (asif_df_add_f _ _).hi| ≤ _ ∧ |real (asif_df_add_f _ _).lo| ≤ _ ∧
    |dv (asif_df_add_f _ _) - _| ≤ _
  unfold asif_df_add_f
  dsimp only
  clear d
  generalize fneg 0x3f800000#32 = c at *
  have sz : |real p.hi + real c| ≤ 5/4/2^21 := by
    rw [v1, abs_le]; constructor <;> norm_num at * <;> linarith
  have Ab : |real p.hi| ≤ 2 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have Bb : |real p.lo| ≤ 1/2^24*(1+1/2^20) := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨o1, e1⟩ := two_real o.hi f1 (by rw [v1, abs_neg, abs_one]; norm_num at *; linarith)
  have p1 := ok_parts o1
  have q1 := o1.small
  rw [e1] at p1
  rw [v1] at e1
  generalize asif_df_2sum p.hi c = S at *
  clear ps q L h' dpa
  have t1 := abs_add_le (real S.lo) (real p.lo)
  obtain ⟨f3, e3⟩ := add_real o1.lo o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n3 := abs_near e3
  generalize fadd S.lo p.lo = N at *
  have Nb : |real N| ≤ 1/2^24*(1+1/2^16) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨f4, f5, e4, h4, l4⟩ := fast_crude o1.hi f3 (by norm_num [-abs_nonneg] at *; linarith)
  have t2 := abs_add_le (real S.hi) (real N)
  generalize asif_df_fast2sum S.hi N = V at *
  refine ⟨f4, f5, ?_, ?_, ?_⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · have a1 := abs_add_le (dv V - (real S.hi + real N)) (real N - (real S.lo + real p.lo))
    rw [show dv V - (real S.hi + real N) + (real N - (real S.lo + real p.lo)) = dv V - (dv p - 1) by
      have : dv S = real S.hi + real S.lo := rfl
      linarith] at a1
    norm_num [-abs_nonneg] at *; linarith

/-- `asif_df_mul_f` for a pair that is small in absolute terms, with any low part. -/
theorem mulf_loose {D : ℝ} (r1 : finite r.hi) (r2 : finite r.lo) (hq : finite q)
    (rh : |real r.hi| ≤ D) (rl : |real r.lo| ≤ 1/2^20 * D) (qb : |real q| ≤ 2) (D1 : D ≤ 1) :
    finite (asif_df_mul_f r q).hi ∧ finite (asif_df_mul_f r q).lo ∧
      |dv (asif_df_mul_f r q) - dv r * real q| ≤ 1/2^40 * D + 1/2^146 ∧
      |real (asif_df_mul_f r q).hi| ≤ 3 * D + 1/2^146 ∧
      |real (asif_df_mul_f r q).lo| ≤ 1/2^21 * D + 1/2^146 := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans rh
  have m1 : |real r.hi * real q| ≤ 2 * D := (mono rh qb).trans (by linarith)
  have m2 : |real r.lo * real q| ≤ 1/2^19 * D := (mono rl qb).trans (by norm_num; linarith)
  obtain ⟨fp, fe, sum, ph, pl⟩ := prod_real r1 hq (by norm_num at *; linarith)
  unfold asif_df_mul_f
  dsimp only
  have dr : dv r * real q = real r.hi * real q + real r.lo * real q := by unfold dv; ring
  generalize asif_df_2prod r.hi q = P at *
  have dP : dv P = real P.hi + real P.lo := rfl
  have T0 := abs_nonneg (real r.hi * real q)
  have L := abs_add_le (real r.lo * real q) (real P.lo)
  obtain ⟨fl, el⟩ := fma_real r2 hq fe (by crunch)
  have ll := abs_near el
  generalize fmaf r.lo q P.lo = l at *
  have near := abs_near ph
  obtain ⟨f1, f2, d, vh, vl⟩ := fast_crude fp fl (by crunch)
  have t3 := abs_add_le (real P.hi) (real l)
  generalize asif_df_fast2sum P.hi l = v at *
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · have t := abs_add_le (dv v - (real P.hi + real l)) (real P.hi + real l - dv r * real q)
    rw [sub_add_sub_cancel] at t
    have u := abs_add_le (dv P - real r.hi * real q) (real l - (real r.lo * real q + real P.lo))
    rw [show dv P - real r.hi * real q + (real l - (real r.lo * real q + real P.lo)) =
      real P.hi + real l - dv r * real q by rw [dP, dr]; ring] at u
    clear dr dP vh vl
    crunch
  · clear dr dP d vl
    crunch
  · clear dr dP d vh
    crunch

/-- A cube that moves by `γ`. -/
theorem cube_shift {Z c γ δ : ℝ} (hZ : |Z - 1| ≤ δ) (hc : |c - 1| ≤ δ) (hγ : |γ| ≤ δ)
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/4) :
    |Z*(c - γ)^3 - 1| ≤ |Z*c^3 - 1| + (1+δ)*(3*(1+δ)^2 + 4*δ)*|γ| := by
  have e : Z*(c - γ)^3 - 1 = (Z*c^3 - 1) - γ*(Z*(3*c^2 - 3*(c*γ) + γ^2)) := by ring
  rw [e]
  have Zb : |Z| ≤ 1+δ := by have := abs_le.mp hZ; rw [abs_le]; constructor <;> linarith
  have cb : |c| ≤ 1+δ := by have := abs_le.mp hc; rw [abs_le]; constructor <;> linarith
  have c2 : |c^2| ≤ (1+δ)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) cb 2
  have cg : |c*γ| ≤ (1+δ)*δ := mono cb hγ
  have g2 : |γ^2| ≤ δ^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have dd : δ*δ ≤ δ*(1/4) := mul_le_mul_of_nonneg_left δ1 δ0
  have Q : |3*c^2 - 3*(c*γ) + γ^2| ≤ 3*(1+δ)^2 + 4*δ := by
    have t1 := abs_add_le (3*c^2 - 3*(c*γ)) (γ^2)
    have t2 := abs_sub (3*c^2) (3*(c*γ))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_mul (3:ℝ),
      abs_of_pos (by norm_num : (0:ℝ) < 3)] at t2
    linarith
  have ZQ := mono Zb Q
  have t3 := abs_sub (Z*c^3 - 1) (γ*(Z*(3*c^2 - 3*(c*γ) + γ^2)))
  rw [abs_mul γ] at t3
  have t4 := mul_le_mul_of_nonneg_left ZQ (abs_nonneg γ)
  linarith

/-- The Newton step without errors leaves `-2/3*e^2`. -/
theorem newton_h {e : ℝ} (he : |e| ≤ 1/2^14) : |(1+e)*(1 - e/3)^3 - 1| ≤ 1/2^28 := by
  have k : (1+e)*(1 - e/3)^3 - 1 = -2/3*e^2 + 8/27*e^3 - 1/27*e^4 := by ring
  rw [k]
  have e2 : |e^2| ≤ (1/2^14)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have e3 : |e^3| ≤ (1/2^14)^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he 3
  have e4 : |e^4| ≤ (1/2^14)^4 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he 4
  have := abs_le.mp e2
  have := abs_le.mp e3
  have := abs_le.mp e4
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- The Halley step without errors leaves `14/27*R^3`. -/
theorem halley_h {R : ℝ} (hR : |R| ≤ 6/2^24) :
    |(1+R)*(1 - (R/3 - 2*R^2/9))^3 - 1| ≤ 1/2^62 := by
  have k : (1+R)*(1 - (R/3 - 2*R^2/9))^3 - 1 =
      14/27*R^3 - 7/27*R^4 + 14/81*R^5 - 28/729*R^6 + 8/729*R^7 := by ring
  rw [k]
  have e3 : |R^3| ≤ (6/2^24)^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 3
  have e4 : |R^4| ≤ (6/2^24)^4 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 4
  have e5 : |R^5| ≤ (6/2^24)^5 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 5
  have e6 : |R^6| ≤ (6/2^24)^6 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 6
  have e7 : |R^7| ≤ (6/2^24)^7 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 7
  have := abs_le.mp e3
  have := abs_le.mp e4
  have := abs_le.mp e5
  have := abs_le.mp e6
  have := abs_le.mp e7
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-! Single roundings, constants and the significand. -/

/-- `x` within its rounding error of `X`, as two linear bounds. -/
theorem near_of {x X B : ℝ} (e : |x - X| ≤ 8388609/2^47 * |X| + 1/2^149) (hB : |X| ≤ B) :
    X - (8388609/2^47*B + 1/2^149) ≤ x ∧ x ≤ X + (8388609/2^47*B + 1/2^149) := by
  have := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 8388609/2^47)
  have := abs_le.mp e
  constructor <;> linarith

theorem prod_close {a b A B ea eb Bb AA : ℝ} (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb)
    (hbb : |b| ≤ Bb) (hA : |A| ≤ AA) : |a*b - A*B| ≤ ea*Bb + AA*eb := by
  rw [show a*b - A*B = (a - A)*b + A*(b - B) by ring]
  exact (abs_add_le _ _).trans (add_le_add (mono ha hbb) (mono hA hb))

theorem real_of {w : W} {k : ℤ} (h : val w = k) : real w = (k : ℝ)/2^149 := by
  unfold real; rw [h]

theorem fin_consts : finite 0x3f800000#32 ∧ finite 0x40000000#32 ∧ finite 0x40800000#32 ∧
    finite 0xbffc6c70#32 ∧ finite 0x3ff03567#32 ∧ finite 0xbfa0459b#32 ∧ finite 0x3ffa16b7#32 ∧
    finite 0xbddc2a58#32 ∧ finite 0x3efb7aad#32 ∧ finite 0x3c24eee1#32 ∧ finite 0x3f4b2ff5#32 ∧
    finite 0x3f214518#32 ∧ finite 0x3eaaaaab#32 ∧ finite 0xb22aaaab#32 ∧ finite 0x3f2aaaab#32 := by
  unfold finite; decide +kernel

theorem real_consts : real 0xbffc6c70#32 = -1033927/2^19 ∧ real 0x3ff03567#32 = 15742311/2^23 ∧
    real 0xbfa0459b#32 = -10503579/2^23 ∧ real 0x3ffa16b7#32 = 16389815/2^23 ∧
    real 0xbddc2a58#32 = -1803595/2^24 ∧ real 0x3efb7aad#32 = 16480941/2^25 ∧
    real 0x3c24eee1#32 = 10809057/2^30 ∧ real 0x3f4b2ff5#32 = 13316085/2^24 ∧
    real 0x3f214518#32 = 1321123/2^21 ∧ real 0x3eaaaaab#32 = 11184811/2^25 ∧
    real 0xb22aaaab#32 = -11184811/2^50 ∧ real 0x3f2aaaab#32 = 11184811/2^24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_of (k := -16542832*2^126) (by decide +kernel)]; norm_num
  · rw [real_of (k := 15742311*2^126) (by decide +kernel)]; norm_num
  · rw [real_of (k := -10503579*2^126) (by decide +kernel)]; norm_num
  · rw [real_of (k := 16389815*2^126) (by decide +kernel)]; norm_num
  · rw [real_of (k := -14428760*2^122) (by decide +kernel)]; norm_num
  · rw [real_of (k := 16480941*2^124) (by decide +kernel)]; norm_num
  · rw [real_of (k := 10809057*2^119) (by decide +kernel)]; norm_num
  · rw [real_of (k := 13316085*2^125) (by decide +kernel)]; norm_num
  · rw [real_of (k := 10568984*2^125) (by decide +kernel)]; norm_num
  · rw [real_of (k := 11184811*2^124) (by decide +kernel)]; norm_num
  · rw [real_of (k := -11184811*2^99) (by decide +kernel)]; norm_num
  · rw [real_of (k := 11184811*2^125) (by decide +kernel)]; norm_num

/-- The constants that depend on the residue `r` of the exponent. -/
theorem kconst {r : ℕ} (hr : r < 3) : ∃ kw sw : W,
    cond (BitVec.ofNat 32 r == 0#32) 0x3f800000#32
      (cond (BitVec.ofNat 32 r == 1#32) 0x40000000#32 0x40800000#32) = kw ∧
    cond (BitVec.ofNat 32 r == 0#32) 0x3f800000#32
      (cond (BitVec.ofNat 32 r == 1#32) 0x3f4b2ff5#32 0x3f214518#32) = sw ∧
    finite kw ∧ val kw = 2^(149+r) ∧ finite sw ∧ |2^r * real sw^3 - 1| ≤ 1/2^22 ∧
    1/2 ≤ real sw ∧ real sw ≤ 1 := by
  obtain ⟨c0, c1, c2, -, -, -, -, -, -, -, c10, c11, -, -, -⟩ := fin_consts
  obtain ⟨-, -, -, -, -, -, -, s1, s2, -⟩ := real_consts
  obtain ⟨-, r1⟩ := real_one
  match r, hr with
  | 0, _ => exact ⟨0x3f800000#32, 0x3f800000#32, by decide, by decide, c0, by decide +kernel, c0,
      by rw [r1]; norm_num, by rw [r1]; norm_num, by rw [r1]⟩
  | 1, _ => exact ⟨0x40000000#32, 0x3f4b2ff5#32, by decide, by decide, c1, by decide +kernel, c10,
      by rw [s1, abs_le]; constructor <;> norm_num, by rw [s1]; norm_num, by rw [s1]; norm_num⟩
  | 2, _ => exact ⟨0x40800000#32, 0x3f214518#32, by decide, by decide, c2, by decide +kernel, c11,
      by rw [s2, abs_le]; constructor <;> norm_num, by rw [s2]; norm_num, by rw [s2]; norm_num⟩

/-- The seed polynomial with the binary32 coefficients of the source. -/
noncomputable def poly (μ : ℝ) : ℝ := 15742311/2^23 + μ*(-1033927/2^19 + μ*(16389815/2^23 +
  μ*(-10503579/2^23 + μ*(16480941/2^25 + μ*(-1803595/2^24 + μ*(10809057/2^30))))))

theorem poly_eq (M : ℕ) : ((Poly.eval Rcbrt.seedQ M : ℤ) : ℝ)/2^168 = poly (M/2^23) := by
  simp only [Rcbrt.seedQ, Poly.eval]
  push_cast
  unfold poly
  ring

/-- `Rcbrt.seed_sound` on real numbers. -/
theorem seed_kernel {M : ℕ} (lo : 2^23 ≤ M) (hi : M < 2^24) :
    1/2^18 ≤ poly (M/2^23) ∧
    (M:ℝ)/2^23*(poly (M/2^23) + 1/2^18)*(poly (M/2^23) + 1/2^18)*(poly (M/2^23) + 1/2^18) ≤
      1 + 1/2^15 ∧
    1 - 1/2^15 ≤
      (M:ℝ)/2^23*(poly (M/2^23) - 1/2^18)*(poly (M/2^23) - 1/2^18)*(poly (M/2^23) - 1/2^18) := by
  have ks := Rcbrt.seed_sound lo hi
  dsimp only at ks
  obtain ⟨k1, k2, k3⟩ := ks
  have c1 := (Rat.cast_le (K := ℝ)).mpr k1
  have c2 := (Rat.cast_le (K := ℝ)).mpr k2
  have c3 := (Rat.cast_le (K := ℝ)).mpr k3
  push_cast at c1 c2 c3
  rw [poly_eq] at c1 c2 c3
  exact ⟨c1, c2, c3⟩

theorem sig_real {M : ℕ} (lo : 2^23 ≤ M) (hi : M < 2^24) :
    finite (Rcbrt.sig M) ∧ val (Rcbrt.sig M) = M*2^126 ∧ real (Rcbrt.sig M) = M/2^23 := by
  have v : value F.n (126*2^23 + M) = M*2^126 := RsqrtReal.value_at' lo hi.le
  have c := val_code (Rcbrt.sig M)
  have t : (Rcbrt.sig M).toNat = 126*2^23 + M := by
    unfold Rcbrt.sig; rw [BitVec.toNat_ofNat]; omega
  rw [t, Nat.mod_eq_of_lt (by omega), v] at c
  have vv : val (Rcbrt.sig M) = M*2^126 := by
    rw [← Int.natAbs_of_nonneg (c.2.1 (by omega)), c.1]; push_cast; ring
  refine ⟨?_, vv, ?_⟩
  · unfold finite; rw [F_sign, F_inf, t]; omega
  · rw [real_of vv]; push_cast; ring

/-- `X*y^3` near 1 puts `y` near `X^(-1/3)`, in `[1/2, 1]`. -/
theorem range_of {X y e : ℝ} (X1 : 1 ≤ X) (X8 : X ≤ 8) (y0 : 0 ≤ y) (h : |X*y^3 - 1| ≤ e)
    (e1 : e ≤ 1/2^14) : 49/100 ≤ y ∧ y ≤ 101/100 := by
  have h := abs_le.mp h
  constructor
  · by_contra n
    have c := pow_lt_pow_left₀ (not_le.mp n) y0 (by norm_num : (3:ℕ) ≠ 0)
    have := mul_le_mul_of_nonneg_right X8 (pow_nonneg y0 3)
    norm_num at *; linarith
  · by_contra n
    have c := pow_lt_pow_left₀ (not_le.mp n) (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
    have := mul_le_mul_of_nonneg_right X1 (pow_nonneg y0 3)
    norm_num at *; linarith

/-! The seed. -/

theorem seed_stage {M : ℕ} (lo : 2^23 ≤ M) (hi : M < 2^24) {m m2 p01 p23 p45 p46 i y0 : W}
    (hm : m = Rcbrt.sig M) (h2 : m2 = fmul m m) (h01 : p01 = fmaf 0xbffc6c70#32 m 0x3ff03567#32)
    (h23 : p23 = fmaf 0xbfa0459b#32 m 0x3ffa16b7#32)
    (h45 : p45 = fmaf 0xbddc2a58#32 m 0x3efb7aad#32) (h46 : p46 = fmaf 0x3c24eee1#32 m2 p45)
    (hi' : i = fmaf p46 m2 p23) (hy : y0 = fmaf i m2 p01) :
    finite y0 ∧ |real y0 - poly (M/2^23)| ≤ 29/2^23 := by
  obtain ⟨fm, -, rm⟩ := sig_real lo hi
  rw [← hm] at fm rm
  obtain ⟨-, -, -, f1, f0, f3, f2, f5, f4, f6, -, -, -, -, -⟩ := fin_consts
  obtain ⟨r1, r0, r3, r2, r5, r4, r6, -⟩ := real_consts
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = M/2^23 := ⟨_, rfl⟩
  rw [← hμ] at rm ⊢
  have loR : (2:ℝ)^23 ≤ M := by exact_mod_cast lo
  have hiR : (M:ℝ) < 2^24 := by exact_mod_cast hi
  have μ1 : 1 ≤ μ := by rw [hμ, le_div_iff₀ (by positivity)]; linarith
  have μ2 : μ ≤ 2 := by rw [hμ, div_le_iff₀ (by positivity)]; linarith
  have q1 : 1 ≤ μ*μ := by nlinarith
  have q2 : μ*μ ≤ 4 := by nlinarith
  have qa : |μ*μ| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  -- `m*m`
  obtain ⟨g2, e2⟩ := mul_real fm fm (by rw [rm]; linarith)
  rw [← h2, rm] at e2
  rw [← h2] at g2
  obtain ⟨n2a, n2b⟩ := near_of e2 qa
  have d2 : |real m2 - μ*μ| ≤ 4001/1000/2^24 := by rw [abs_le]; constructor <;> linarith
  have m2b : |real m2| ≤ 40001/10000 := by rw [abs_le]; constructor <;> linarith
  -- The three linear terms.
  obtain ⟨A01, hA01⟩ : ∃ x : ℝ, x = -1033927/2^19*μ + 15742311/2^23 := ⟨_, rfl⟩
  obtain ⟨A23, hA23⟩ : ∃ x : ℝ, x = -10503579/2^23*μ + 16389815/2^23 := ⟨_, rfl⟩
  obtain ⟨A45, hA45⟩ : ∃ x : ℝ, x = -1803595/2^24*μ + 16480941/2^25 := ⟨_, rfl⟩
  have b01 : |A01| ≤ 207/100 := by rw [abs_le]; constructor <;> linarith
  have b23 : |A23| ≤ 71/100 := by rw [abs_le]; constructor <;> linarith
  have b45 : |A45| ≤ 39/100 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨g01, e01⟩ := fma_real f1 fm f0 (by rw [r1, rm, r0, ← hA01]; linarith)
  rw [← h01, r1, rm, r0, ← hA01] at e01
  rw [← h01] at g01
  obtain ⟨n01a, n01b⟩ := near_of e01 b01
  obtain ⟨g23, e23⟩ := fma_real f3 fm f2 (by rw [r3, rm, r2, ← hA23]; linarith)
  rw [← h23, r3, rm, r2, ← hA23] at e23
  rw [← h23] at g23
  obtain ⟨n23a, n23b⟩ := near_of e23 b23
  obtain ⟨g45, e45⟩ := fma_real f5 fm f4 (by rw [r5, rm, r4, ← hA45]; linarith)
  rw [← h45, r5, rm, r4, ← hA45] at e45
  rw [← h45] at g45
  obtain ⟨n45a, n45b⟩ := near_of e45 b45
  obtain ⟨b01a, b01b⟩ := abs_le.mp b01
  obtain ⟨b23a, b23b⟩ := abs_le.mp b23
  -- `p46`
  have x46 : |10809057/2^30 * real m2 + real p45| ≤ 44/100 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨g46, e46⟩ := fma_real f6 g2 g45 (by rw [r6]; linarith)
  rw [← h46, r6] at e46
  rw [← h46] at g46
  obtain ⟨n46a, n46b⟩ := near_of e46 x46
  obtain ⟨A46, hA46⟩ : ∃ x : ℝ, x = 10809057/2^30*(μ*μ) + A45 := ⟨_, rfl⟩
  have b46 : |A46| ≤ 43/100 := by rw [abs_le]; constructor <;> linarith
  have d46 : |real p46 - A46| ≤ 9/10/2^24 := by rw [abs_le]; constructor <;> linarith
  -- `i`
  obtain ⟨P1a, P1b⟩ := abs_le.mp (prod_close d46 d2 m2b b46)
  obtain ⟨Q1a, Q1b⟩ := abs_le.mp (mono b46 qa)
  have xi : |real p46 * real m2 + real p23| ≤ 244/100 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨gi, ei⟩ := fma_real g46 g2 g23 (by linarith)
  rw [← hi'] at ei gi
  obtain ⟨nia, nib⟩ := near_of ei xi
  obtain ⟨I, hI⟩ : ∃ x : ℝ, x = A46*(μ*μ) + A23 := ⟨_, rfl⟩
  have bI : |I| ≤ 243/100 := by rw [abs_le]; constructor <;> linarith
  have dI : |real i - I| ≤ 85/10/2^24 := by rw [abs_le]; constructor <;> linarith
  -- `y0`
  obtain ⟨P2a, P2b⟩ := abs_le.mp (prod_close dI d2 m2b bI)
  obtain ⟨Q2a, Q2b⟩ := abs_le.mp (mono bI qa)
  have xy : |real i * real m2 + real p01| ≤ 118/10 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨gy, ey⟩ := fma_real gi g2 g01 (by linarith)
  rw [← hy] at ey gy
  obtain ⟨nya, nyb⟩ := near_of ey xy
  have pe : poly μ = I*(μ*μ) + A01 := by rw [hI, hA46, hA45, hA23, hA01]; unfold poly; ring
  refine ⟨gy, ?_⟩
  rw [pe, abs_le]
  constructor <;> linarith

/-- The scaled seed `y0*s` has `|X*y0^3 - 1| ≤ 2^-14` for `X = 2^r*m`, which is exact. -/
theorem scale_stage {r M : ℕ} (lo : 2^23 ≤ M) (hi : M < 2^24) {m y0 kw sw X y0s : W}
    (hm : m = Rcbrt.sig M) (fy0 : finite y0) (ey : |real y0 - poly (M/2^23)| ≤ 29/2^23)
    (fk : finite kw) (vk : val kw = 2^(149+r)) (hr : r < 3) (fs : finite sw)
    (rs : |2^r * real sw^3 - 1| ≤ 1/2^22) (s1 : 1/2 ≤ real sw) (s2 : real sw ≤ 1)
    (hX : X = fmul m kw) (hs : y0s = fmul y0 sw) :
    finite X ∧ real X = 2^r * (M/2^23) ∧ finite y0s ∧ |real X * real y0s^3 - 1| ≤ 1/2^14 ∧
      49/100 ≤ real y0s ∧ real y0s ≤ 101/100 := by
  obtain ⟨fm, vm, rm⟩ := sig_real lo hi
  rw [← hm] at fm vm rm
  have fit : Fits F ((M*2^(126+r) : ℕ) : ℤ) :=
    fits_of M (126+r) (Int.natAbs_natCast _) (by omega) (by omega)
  obtain ⟨fX, vX⟩ := mul_exact fm fk (y := ((M*2^(126+r) : ℕ) : ℤ))
    (by rw [vm, vk]; push_cast; ring) fit
  change finite (fmul m kw) at fX
  change val (fmul m kw) = _ at vX
  rw [← hX] at fX vX
  have rX : real X = 2^r * (M/2^23) := by rw [real_of vX]; push_cast; rw [pow_add]; ring
  obtain ⟨K1, K2, K3⟩ := seed_kernel lo hi
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = M/2^23 := ⟨_, rfl⟩
  rw [← hμ] at rm rX ey K1 K2 K3 ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = poly μ := ⟨_, rfl⟩
  rw [← hP] at ey K1 K2 K3
  have loR : (2:ℝ)^23 ≤ M := by exact_mod_cast lo
  have hiR : (M:ℝ) < 2^24 := by exact_mod_cast hi
  have μ1 : 1 ≤ μ := by rw [hμ, le_div_iff₀ (by positivity)]; linarith
  have μ2 : μ ≤ 2 := by rw [hμ, div_le_iff₀ (by positivity)]; linarith
  have e2 : μ*(P + 1/2^18)^3 = μ*(P + 1/2^18)*(P + 1/2^18)*(P + 1/2^18) := by ring
  have e3 : μ*(P - 1/2^18)^3 = μ*(P - 1/2^18)*(P - 1/2^18)*(P - 1/2^18) := by ring
  rw [← e2] at K2
  rw [← e3] at K3
  obtain ⟨eya, eyb⟩ := abs_le.mp ey
  have yl : P - 1/2^18 ≤ real y0 := by linarith
  have yh : real y0 ≤ P + 1/2^18 := by linarith
  have pl : 0 ≤ P - 1/2^18 := by linarith
  have Y0 : 0 ≤ real y0 := by linarith
  have c1 : 1 - 1/2^15 ≤ μ*real y0^3 :=
    K3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl yl 3) (by linarith))
  have c2 : μ*real y0^3 ≤ 1 + 1/2^15 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Y0 yh 3) (by linarith)).trans K2
  have y79 : 79/100 ≤ real y0 := by
    by_contra n
    have c := pow_lt_pow_left₀ (not_le.mp n) Y0 (by norm_num : (3:ℕ) ≠ 0)
    have := mul_le_mul_of_nonneg_right μ2 (pow_nonneg Y0 3)
    norm_num at c
    linarith
  have y101 : real y0 ≤ 101/100 := by
    by_contra n
    have c := pow_lt_pow_left₀ (not_le.mp n) (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
    have := mul_le_mul_of_nonneg_right μ1 (pow_nonneg Y0 3)
    norm_num at c
    linarith
  -- `y0*s`
  have ys : 79/200 ≤ real y0 * real sw := by nlinarith
  have ys' : real y0 * real sw ≤ 101/100 := by nlinarith
  obtain ⟨gs, es⟩ := mul_real fy0 fs (by rw [abs_le]; constructor <;> nlinarith)
  rw [← hs] at gs es
  rw [abs_of_pos (by linarith : 0 < real y0 * real sw)] at es
  obtain ⟨esa, esb⟩ := abs_le.mp es
  have sl : real y0 * real sw * (1 - 1/2^24*(1+1/2^22)) ≤ real y0s := by linarith
  have sh : real y0s ≤ real y0 * real sw * (1 + 1/2^24*(1+1/2^22)) := by linarith
  have s0 : 0 ≤ real y0 * real sw * (1 - 1/2^24*(1+1/2^22)) := by
    have : (0:ℝ) ≤ 1 - 1/2^24*(1+1/2^22) := by norm_num
    positivity
  obtain ⟨rsa, rsb⟩ := abs_le.mp rs
  have k0 : 0 ≤ 2^r * real sw^3 := by positivity
  have X0 : 0 ≤ real X := by rw [rX]; positivity
  have v0 : 0 ≤ μ*real y0^3 := mul_nonneg (by linarith) (pow_nonneg Y0 3)
  have lowr : 1 - 1/2^14 ≤ real X * real y0s^3 := by
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 sl 3) X0
    have e : real X * (real y0 * real sw * (1 - 1/2^24*(1+1/2^22)))^3 =
        (2^r * real sw^3) * (μ*real y0^3) * (1 - 1/2^24*(1+1/2^22))^3 := by rw [rX]; ring
    rw [e] at c
    have d := mul_le_mul (by linarith : 1 - 1/2^22 ≤ 2^r * real sw^3) c1 (by norm_num) k0
    have d := mul_le_mul_of_nonneg_right d (by norm_num : (0:ℝ) ≤ (1 - 1/2^24*(1+1/2^22))^3)
    have n : (1:ℝ) - 1/2^14 ≤ (1 - 1/2^22) * (1 - 1/2^15) * (1 - 1/2^24*(1+1/2^22))^3 := by
      norm_num
    linarith
  have highr : real X * real y0s^3 ≤ 1 + 1/2^14 := by
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s0.trans sl) sh 3) X0
    have e : real X * (real y0 * real sw * (1 + 1/2^24*(1+1/2^22)))^3 =
        (2^r * real sw^3) * (μ*real y0^3) * (1 + 1/2^24*(1+1/2^22))^3 := by rw [rX]; ring
    rw [e] at c
    have d := mul_le_mul (by linarith : 2^r * real sw^3 ≤ 1 + 1/2^22) c2 v0 (by norm_num)
    have d := mul_le_mul_of_nonneg_right d (by norm_num : (0:ℝ) ≤ (1 + 1/2^24*(1+1/2^22))^3)
    have n : (1 + 1/2^22) * (1 + 1/2^15) * (1 + 1/2^24*(1+1/2^22))^3 ≤ (1:ℝ) + 1/2^14 := by
      norm_num
    linarith
  have e0 : |real X * real y0s^3 - 1| ≤ 1/2^14 := by
    rw [abs_le]; constructor <;> linarith
  have p1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have X1 : 1 ≤ real X := by
    rw [rX]; have := mul_le_mul p1 μ1 (by norm_num) (by positivity); linarith
  have X8 : real X ≤ 8 := by
    rw [rX]
    have : (2:ℝ)^r ≤ 4 := by
      calc (2:ℝ)^r ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have := mul_le_mul this μ2 (by linarith) (by norm_num)
    linarith
  obtain ⟨y1, y2⟩ := range_of X1 X8 (s0.trans sl) e0 le_rfl
  exact ⟨fX, rX, gs, e0, y1, y2⟩

/-- `y` between `W*(1-u')` and `W*(1+u')` moves `x*W^3` by at most `3u'` more. -/
theorem cube_round {x W v G : ℝ} (x0 : 0 ≤ x) (W0 : 0 ≤ W) (hG : |x*W^3 - 1| ≤ G)
    (lo : W*(1 - 1/2^24*(1+1/2^22)) ≤ v) (hi : v ≤ W*(1 + 1/2^24*(1+1/2^22))) :
    (1 - G)*(1 - 1/2^24*(1+1/2^22))^3 ≤ x*v^3 ∧ x*v^3 ≤ (1 + G)*(1 + 1/2^24*(1+1/2^22))^3 := by
  obtain ⟨ga, gb⟩ := abs_le.mp hG
  have l0 : 0 ≤ W*(1 - 1/2^24*(1+1/2^22)) := mul_nonneg W0 (by norm_num)
  have c1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 lo 3) x0
  have c2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l0.trans lo) hi 3) x0
  have e1 : x*(W*(1 - 1/2^24*(1+1/2^22)))^3 = (x*W^3)*(1 - 1/2^24*(1+1/2^22))^3 := by ring
  have e2 : x*(W*(1 + 1/2^24*(1+1/2^22)))^3 = (x*W^3)*(1 + 1/2^24*(1+1/2^22))^3 := by ring
  rw [e1] at c1
  rw [e2] at c2
  have d1 := mul_le_mul_of_nonneg_right ga (by norm_num : (0:ℝ) ≤ (1 - 1/2^24*(1+1/2^22))^3)
  have d2 := mul_le_mul_of_nonneg_right gb (by norm_num : (0:ℝ) ≤ (1 + 1/2^24*(1+1/2^22))^3)
  constructor <;> linarith

/-! The Newton step. -/

set_option maxHeartbeats 1000000 in
theorem newton_stage {X y a b r0 t y1 : W} (fX : finite X) (X1 : 1 ≤ real X) (X8 : real X ≤ 8)
    (fy : finite y) (e0 : |real X * real y^3 - 1| ≤ 1/2^14) (yl : 49/100 ≤ real y)
    (yh : real y ≤ 101/100) (ha : a = fmul y y) (hb : b = fmul a y)
    (hr : r0 = fmaf X b (fneg 0x3f800000#32)) (ht : t = fmul (fneg y) 0x3eaaaaab#32)
    (h1 : y1 = fmaf t r0 y) :
    finite y1 ∧ |real X * real y1^3 - 1| ≤ 6/2^24 ∧ 49/100 ≤ real y1 ∧ real y1 ≤ 101/100 := by
  obtain ⟨one, r1⟩ := real_one
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, f3, -, -⟩ := fin_consts
  obtain ⟨-, -, -, -, -, -, -, -, -, r3, -, -⟩ := real_consts
  have fn1 : finite (fneg 0x3f800000#32) := finite_neg one
  have rn1 : real (fneg 0x3f800000#32) = -1 := by rw [real_neg, r1]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = real y := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = real X := ⟨_, rfl⟩
  rw [← hY] at e0 yl yh
  rw [← hx] at X1 X8 e0 ⊢
  have X0 : 0 ≤ x := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = x*Y^3 - 1 := ⟨_, rfl⟩
  rw [← he] at e0
  obtain ⟨e0a, e0b⟩ := abs_le.mp e0
  have Y0 : 0 < Y := by linarith
  have Y2a : 49/100*(49/100) ≤ Y*Y := by nlinarith
  have Y2b : Y*Y ≤ 101/100*(101/100) := by nlinarith
  -- `a = y*y` and `b = a*y`
  obtain ⟨fa, ea⟩ := mul_real fy fy (by rw [← hY, abs_le]; constructor <;> nlinarith)
  rw [← ha, ← hY, abs_of_pos (by nlinarith : 0 < Y*Y)] at ea
  rw [← ha] at fa
  obtain ⟨eaa, eab⟩ := abs_le.mp ea
  have aY0 : 0 < real a * Y := by nlinarith
  obtain ⟨fb, eb⟩ := mul_real fa fy (by rw [← hY, abs_le]; constructor <;> nlinarith)
  rw [← hb, ← hY, abs_of_pos aY0] at eb
  rw [← hb] at fb
  obtain ⟨eba, ebb⟩ := abs_le.mp eb
  have m1 := mul_le_mul_of_nonneg_right eab Y0.le
  have m2 := mul_le_mul_of_nonneg_right eaa Y0.le
  have bY : |real b - Y^3| ≤ (2*(8388609/2^47) + (8388609/2^47)^2) * Y^3 + 3/2^149 := by
    rw [abs_le]; constructor <;> linarith
  have xb : |x * real b - x * Y^3| ≤ 20002/10000/2^24 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg X0]
    have := mul_le_mul_of_nonneg_left bY X0
    linarith
  obtain ⟨xba, xbb⟩ := abs_le.mp xb
  -- `r0`
  have rb : |x * real b + -1| ≤ 1/2^14 + 20002/10000/2^24 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨fr, er⟩ := fma_real fX fb fn1 (by rw [← hx, rn1]; linarith)
  rw [← hr, ← hx, rn1] at er
  rw [← hr] at fr
  obtain ⟨era, erb⟩ := near_of er rb
  have re : |real r0 - e| ≤ 201/100/2^24 := by rw [abs_le]; constructor <;> linarith
  have rr : |real r0| ≤ 1/2^14 + 201/100/2^24 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨rea, reb⟩ := abs_le.mp re
  obtain ⟨rra, rrb⟩ := abs_le.mp rr
  -- `t = -y/3`
  have tb : |-Y * (11184811/2^25)| ≤ 35/100 := by rw [abs_le]; constructor <;> linarith
  have fny : finite (fneg y) := finite_neg fy
  obtain ⟨ft, et⟩ := mul_real fny f3 (by rw [real_neg, ← hY, r3, abs_le]; constructor <;> linarith)
  rw [← ht, real_neg, ← hY, r3] at et
  rw [← ht] at ft
  obtain ⟨eta, etb⟩ := near_of et tb
  have dt : |real t + Y * (11184811/2^25)| ≤ 36/100/2^24 := by
    rw [abs_le]; constructor <;> linarith
  have tt : |real t| ≤ 36/100 := by rw [abs_le]; constructor <;> linarith
  -- `y1`
  have tr := mono tt rr
  obtain ⟨tra, trb⟩ := abs_le.mp tr
  have wb : |real t * real r0 + Y| ≤ 102/100 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨f1, e1⟩ := fma_real ft fr fy (by rw [← hY]; linarith)
  rw [← h1, ← hY] at e1
  rw [← h1] at f1
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = 1 - e/3 - (real t * real r0 + Y)/Y := ⟨_, rfl⟩
  have hW : real t * real r0 + Y = Y*(1 - e/3 - ζ) := by rw [hζ]; field_simp; ring
  have K1 : |11184811/2^25 * real r0 - e/3| ≤ 6701/10000/2^24 := by
    rw [abs_le]; constructor <;> linarith
  have Yζ : |Y*ζ| ≤ Y*(6701/10000/2^24) + 36/100/2^24*(1/2^14 + 201/100/2^24) := by
    have k : Y*ζ = Y*(11184811/2^25 * real r0 - e/3) - (real t + Y*(11184811/2^25))*real r0 := by
      linear_combination hW
    rw [k]
    refine (abs_sub _ _).trans (add_le_add ?_ (mono dt rr))
    rw [abs_mul, abs_of_pos Y0]
    exact mul_le_mul_of_nonneg_left K1 Y0.le
  have hz : |ζ| ≤ 68/100/2^24 := by
    rw [abs_mul, abs_of_pos Y0] at Yζ
    have : Y*|ζ| ≤ Y*(68/100/2^24) := by linarith
    exact le_of_mul_le_mul_left this Y0
  have cs := cube_shift (Z := 1 + e) (c := 1 - e/3) (γ := ζ) (δ := 1/2^14)
    (by rw [add_sub_cancel_left]; exact e0) (by rw [abs_le]; constructor <;> linarith)
    (hz.trans (by norm_num)) (by norm_num) (by norm_num)
  have nh := newton_h e0
  have kz := mul_le_mul_of_nonneg_left hz
    (by positivity : (0:ℝ) ≤ (1 + 1/2^14)*(3*(1 + 1/2^14)^2 + 4*(1/2^14)))
  have XW : |x * (Y*(1 - e/3 - ζ))^3 - 1| ≤ 211/100/2^24 := by
    have k : x * (Y*(1 - e/3 - ζ))^3 = (1 + e)*(1 - e/3 - ζ)^3 := by
      rw [show x * (Y*(1 - e/3 - ζ))^3 = (x*Y^3)*(1 - e/3 - ζ)^3 by ring]
      congr 1; linarith
    rw [k]
    have n : (1 + 1/2^14)*(3*(1 + 1/2^14)^2 + 4*(1/2^14))*(68/100/2^24) + 1/2^28 ≤
      (211/100/2^24 : ℝ) := by norm_num
    linarith
  rw [hW] at e1 wb
  have W0 : 0 < Y*(1 - e/3 - ζ) := by
    have : 0 < 1 - e/3 - ζ := by
      obtain ⟨za, zb⟩ := abs_le.mp hz
      linarith
    positivity
  rw [abs_of_pos W0] at e1
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  have wl : 48/100 ≤ Y*(1 - e/3 - ζ) := by
    obtain ⟨za, zb⟩ := abs_le.mp hz
    nlinarith
  have vl : Y*(1 - e/3 - ζ)*(1 - 1/2^24*(1+1/2^22)) ≤ real y1 := by linarith
  have vh : real y1 ≤ Y*(1 - e/3 - ζ)*(1 + 1/2^24*(1+1/2^22)) := by linarith
  obtain ⟨c1, c2⟩ := cube_round X0 W0.le XW vl vh
  have n1 : (1:ℝ) - 6/2^24 ≤ (1 - 211/100/2^24)*(1 - 1/2^24*(1+1/2^22))^3 := by norm_num
  have n2 : (1 + 211/100/2^24)*(1 + 1/2^24*(1+1/2^22))^3 ≤ (1:ℝ) + 6/2^24 := by norm_num
  have R : |x * real y1^3 - 1| ≤ 6/2^24 := by rw [abs_le]; constructor <;> linarith
  have v0 : 0 ≤ real y1 := le_trans (mul_nonneg W0.le (by norm_num)) vl
  obtain ⟨q1, q2⟩ := range_of X1 X8 v0 R (by norm_num)
  exact ⟨f1, R, q1, q2⟩

/-! The Halley step. -/

/-- The Halley step with its errors: `σ` is close to `Y*(R/3 - 2*R^2/9)`. -/
theorem halley_err {x Y ρ A d h f σ : ℝ} (Yl : 49/100 ≤ Y)
    (hR : |x*Y^3 - 1| ≤ 6/2^24) (hρ : |ρ - (x*Y^3 - 1)| ≤ 704/100/2^48)
    (hA : |A - Y/3| ≤ Y/2^48) (hd : |d - A*ρ| ≤ Y/2^59) (hh : |h - ρ| ≤ 1/2^40)
    (hf : |f - (1 - 11184811/2^24*h)| ≤ 10001/10000/2^24) (hσ : |σ - d*f| ≤ Y/2^59) :
    |x*(Y - σ)^3 - 1| ≤ 7/2^47 := by
  have Yp : 0 < Y := by linarith
  obtain ⟨R, hRd⟩ : ∃ R, R = x*Y^3 - 1 := ⟨_, rfl⟩
  rw [← hRd] at hR hρ
  obtain ⟨ψ, hψ⟩ : ∃ p : ℝ, p = R/3 - 2*R^2/9 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ g : ℝ, g = σ/Y - ψ := ⟨_, rfl⟩
  obtain ⟨ef, hef⟩ : ∃ e : ℝ, e = f - (1 - 11184811/2^24*h) := ⟨_, rfl⟩
  rw [← hef] at hf
  have ρb : |ρ| ≤ 6001/1000/2^24 := by have := abs_near hρ; linarith
  have hb : |h| ≤ 1/2^20 := by have := abs_near hh; linarith
  have fb : |f| ≤ 1001/1000 := by
    obtain ⟨a1, a2⟩ := abs_le.mp hf
    obtain ⟨b1, b2⟩ := abs_le.mp hb
    rw [abs_le]; constructor <;> linarith
  have k1 : ρ*f - (R - 2*R^2/3) = (ρ - R) + ρ*ef - 11184811/2^24*(ρ*(h - ρ)) -
      (11184811/2^24 - 2/3)*(ρ*ρ) - 2/3*((ρ - R)*(ρ + R)) := by rw [hef]; ring
  have T2 := mono ρb hf
  have T3 := mono ρb hh
  have T4 := mono ρb ρb
  have Rρ : |ρ + R| ≤ 12001/1000/2^24 := by have := abs_add_le ρ R; linarith
  have T5 := mono hρ Rρ
  have K : |ρ*f - (R - 2*R^2/3)| ≤ 1306/100/2^48 := by
    rw [k1]
    obtain ⟨a1, a2⟩ := abs_le.mp hρ
    obtain ⟨b1, b2⟩ := abs_le.mp T2
    obtain ⟨c1, c2⟩ := abs_le.mp T3
    obtain ⟨d1, d2⟩ := abs_le.mp T4
    obtain ⟨e1, e2⟩ := abs_le.mp T5
    rw [abs_le]; constructor <;> linarith
  have k2 : Y*γ = (σ - d*f) + (d - A*ρ)*f + (A - Y/3)*(ρ*f) +
      Y/3*(ρ*f - (R - 2*R^2/3)) := by
    rw [hγ, hψ]; field_simp; ring
  have ρf : |ρ*f| ≤ 6001/1000/2^24*(1001/1000) := mono ρb fb
  have B2 := mono hd fb
  have B3 := mono hA ρf
  obtain ⟨ka, kb⟩ := abs_le.mp K
  have Y3 : (0:ℝ) ≤ Y/3 := by linarith
  have B4a := mul_le_mul_of_nonneg_left ka Y3
  have B4b := mul_le_mul_of_nonneg_left kb Y3
  have gb : |γ| ≤ 44/10/2^48 := by
    obtain ⟨a1, a2⟩ := abs_le.mp hσ
    obtain ⟨b1, b2⟩ := abs_le.mp B2
    obtain ⟨c1, c2⟩ := abs_le.mp B3
    have u1 : Y*γ ≤ Y*(44/10/2^48) := by linarith
    have u2 : Y*(-(44/10/2^48)) ≤ Y*γ := by linarith
    exact abs_le.mpr ⟨le_of_mul_le_mul_left u2 Yp, le_of_mul_le_mul_left u1 Yp⟩
  have R2 := mono hR hR
  have ψb : |ψ| ≤ 1/2^20 := by
    obtain ⟨a1, a2⟩ := abs_le.mp R2
    obtain ⟨b1, b2⟩ := abs_le.mp hR
    rw [hψ, abs_le]; constructor <;> linarith
  have cs := cube_shift (Z := 1 + R) (c := 1 - ψ) (γ := γ) (δ := 1/2^20)
    (by rw [add_sub_cancel_left]; exact hR.trans (by norm_num))
    (by rw [show 1 - ψ - 1 = -ψ by ring, abs_neg]; exact ψb) (gb.trans (by norm_num))
    (by norm_num) (by norm_num)
  have hh2 := halley_h hR
  rw [← hψ] at hh2
  have e : x*(Y - σ)^3 = (1 + R)*(1 - ψ - γ)^3 := by
    rw [hγ, hRd]; field_simp; ring
  rw [e]
  have n : (1 + 1/2^20)*(3*(1 + 1/2^20)^2 + 4*(1/2^20))*(44/10/2^48) + 1/2^62 ≤
    (7/2^47 : ℝ) := by norm_num
  have m := mul_le_mul_of_nonneg_left gb
    (by positivity : (0:ℝ) ≤ (1 + 1/2^20)*(3*(1 + 1/2^20)^2 + 4*(1/2^20)))
  linarith

set_option maxHeartbeats 1000000 in
/-- `x*y^3` as a pair, from `TwoProd` and two products of a pair and a word. -/
theorem cube_pair {X y : W} (fX : finite X) (X1 : 1 ≤ real X) (X8 : real X ≤ 8) (fy : finite y)
    (e1 : |real X * real y^3 - 1| ≤ 6/2^24) (yl : 49/100 ≤ real y) (yh : real y ≤ 101/100) :
    Ok (asif_df_mul_f (asif_df_mul_f (asif_df_2prod y y) y) X) ∧
      |dv (asif_df_mul_f (asif_df_mul_f (asif_df_2prod y y) y) X) - real X * real y^3| ≤
        4001/1000/2^48 := by
  obtain ⟨fm, -⟩ := mul_real fy fy (by rw [abs_le]; constructor <;> nlinarith)
  obtain ⟨o2, d2⟩ := prod_ok fy fy fm (by linarith) (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = real y := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = real X := ⟨_, rfl⟩
  rw [← hY] at e1 yl yh d2 ⊢
  rw [← hx] at X1 X8 e1 ⊢
  have Y0 : 0 < Y := by linarith
  have X0 : 0 ≤ x := by linarith
  have YY : 0 < Y*Y := by positivity
  have Y3h : Y*Y*Y ≤ 104/100 := by nlinarith
  have Y3l : 11/100 ≤ Y*Y*Y := by nlinarith
  generalize asif_df_2prod y y = p2 at *
  obtain ⟨u2, l2, -⟩ := ok_parts o2
  have h2 := hi_pos o2 (by rw [d2]; exact YY)
  rw [d2, abs_of_pos YY, abs_of_pos h2] at u2 l2
  have P2 : 0 < real p2.hi * Y := by positivity
  have mu := mul_le_mul_of_nonneg_right u2 Y0.le
  have ml := mul_le_mul_of_nonneg_right l2 Y0.le
  have g := mulf_real o2 fy (by rw [← hY, abs_of_pos P2]; linarith)
    (by rw [← hY, abs_of_pos P2]; linarith)
  rw [← hY, abs_of_pos P2] at g
  obtain ⟨⟨_, pr3⟩, n3, d3⟩ := g
  rw [d2] at d3
  obtain ⟨o3, -⟩ := ok_of_pair pr3
  generalize asif_df_mul_f p2 y = p3 at *
  obtain ⟨n3a, n3b⟩ := abs_le.mp n3
  obtain ⟨q1, q2⟩ := abs_le.mp d3
  have h3 : 0 < real p3.hi := by linarith
  have P3 : 0 < real p3.hi * x := by positivity
  have m3 := mul_le_mul_of_nonneg_right n3b X0
  have g' := mulf_real o3 fX (by rw [← hx, abs_of_pos P3]; nlinarith)
    (by rw [← hx, abs_of_pos P3]; nlinarith)
  rw [← hx, abs_of_pos P3] at g'
  obtain ⟨⟨_, pr4⟩, -, d4⟩ := g'
  obtain ⟨o4, -⟩ := ok_of_pair pr4
  refine ⟨o4, ?_⟩
  obtain ⟨w1, w2⟩ := abs_le.mp d4
  have m2 := mul_le_mul_of_nonneg_right mu X0
  have q1' := mul_le_mul_of_nonneg_right q1 X0
  have q2' := mul_le_mul_of_nonneg_right q2 X0
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  rw [abs_le]; constructor <;> linarith

/-- The rounded integer `round F 1 |x|` as the word of `|x|/2^149`. -/
theorem nearest_word {x : ℤ} {w : W} (hw : w.toNat = round F 1 x.natAbs) :
    Nearest (|(x:ℝ)|/2^149) w := by
  have p : (0:ℝ) < 2^149 := by positivity
  have c := round_correct F (d := 1) (by decide) x.natAbs
  rw [F_inf] at c
  refine ⟨by rw [hw]; exact c.1, fun i hi => ?_⟩
  rw [hw, c.2 i hi]
  unfold Above
  rw [Nat.one_mul, Nat.one_mul, abs_int]
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have r : (x.natAbs : ℝ) = ((2*x.natAbs : ℕ) : ℝ)/2 := by push_cast; ring
  rw [key, r, div_lt_div_iff_of_pos_right p, div_lt_div_iff_of_pos_right (by norm_num),
    div_left_inj₀ p.ne', div_left_inj₀ (by norm_num), Nat.cast_lt, Nat.cast_inj]
  exact Iff.rfl

theorem nat_small {a b c : W} (h : 32*(|real b| + |real c|) ≤ |real a|) :
    32*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs := by
  unfold real at h
  rw [abs_div, abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int, abs_int,
    abs_int] at h
  have e : 32*(((val b).natAbs : ℝ)/2^149 + ((val c).natAbs : ℝ)/2^149) =
      ((32*((val b).natAbs + (val c).natAbs) : ℕ) : ℝ)/2^149 := by push_cast; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

theorem nat_le {a : W} {B : ℕ} (h : |real a| ≤ (B : ℝ)/2^149) : (val a).natAbs ≤ B := by
  unfold real at h
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int,
    div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
/-- The Halley correction and the final rounding of `y1 - step`. -/
theorem halley_stage {X y1 f yf : W} {xy3 res a3 d1 step s : DF} (fX : finite X)
    (X1 : 1 ≤ real X) (X8 : real X ≤ 8) (fy : finite y1)
    (e1 : |real X * real y1^3 - 1| ≤ 6/2^24) (yl : 49/100 ≤ real y1) (yh : real y1 ≤ 101/100)
    (hp : xy3 = asif_df_mul_f (asif_df_mul_f (asif_df_2prod y1 y1) y1) X)
    (hr : res = asif_df_add_f xy3 (fneg 0x3f800000#32))
    (ha : a3 = asif_df_mul_f ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ y1) (hd : d1 = asif_df_mul a3 res)
    (hf : f = fmaf (fneg 0x3f2aaaab#32) res.hi 0x3f800000#32) (hs : step = asif_df_mul_f d1 f)
    (hss : s = asif_df_2sum y1 (fneg step.hi))
    (hy : yf = asif_mc_rto_add3 s.hi s.lo (fneg step.lo)) :
    ∃ v : ℝ, 0 < v ∧ Nearest v yf ∧ |real X * v^3 - 1| ≤ 7/2^47 := by
  obtain ⟨one, r1⟩ := real_one
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, f3, fl, f23⟩ := fin_consts
  obtain ⟨-, -, -, -, -, -, -, -, -, r3, rl, r23⟩ := real_consts
  obtain ⟨ox, ex⟩ := cube_pair fX X1 X8 fy e1 yl yh
  rw [← hp] at ox ex
  -- `res = x*y1^3 - 1`
  have g := residual_neg ox (by
    obtain ⟨a1, a2⟩ := abs_le.mp e1
    obtain ⟨b1, b2⟩ := abs_le.mp ex
    rw [abs_le]; constructor <;> linarith)
  dsimp only at g
  rw [← hr] at g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  -- `a3 = y1/3`
  obtain ⟨T, hT⟩ : ∃ T : DF, T = ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ := ⟨_, rfl⟩
  rw [← hT] at ha
  have th : T.hi = 0x3eaaaaab#32 := by rw [hT]
  have tl : T.lo = 0xb22aaaab#32 := by rw [hT]
  have oT : Ok T := ⟨by rw [th]; exact f3, by rw [tl]; exact fl, by rw [th, tl, r3, rl]; norm_num⟩
  have dT : dv T = 11184811/2^25 - 11184811/2^50 := by unfold dv; rw [th, tl, r3, rl]; ring
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = real y1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = real X := ⟨_, rfl⟩
  rw [← hY] at e1 yl yh ex
  rw [← hx] at X1 X8 e1 ex
  have Y0 : 0 < Y := by linarith
  have tY : 0 < real T.hi * real y1 := by rw [th, r3, ← hY]; positivity
  have ga := mulf_real oT fy (by rw [abs_of_pos tY, th, r3, ← hY]; linarith)
    (by rw [abs_of_pos tY, th, r3, ← hY]; linarith)
  rw [← ha, abs_of_pos tY, th, r3, dT, ← hY] at ga
  obtain ⟨⟨_, pa⟩, na, da⟩ := ga
  obtain ⟨oa, -⟩ := ok_of_pair pa
  obtain ⟨na1, na2⟩ := abs_le.mp na
  have ap : 0 < real a3.hi := by linarith
  -- `d1 = a3*res`
  have gd := df_mul_crude (D := 1/2^20) oa (by rw [abs_of_pos ap]; linarith)
    (by rw [abs_of_pos ap]; linarith) (by norm_num) (by norm_num) g1 g2 g3
    (g4.trans (by norm_num))
  rw [← hd, abs_of_pos ap] at gd
  obtain ⟨fd1, fd2, dh, dl, dd⟩ := gd
  -- `f = 1 - 2/3*res.hi`
  have fn : finite (fneg 0x3f2aaaab#32) := finite_neg f23
  have rn : real (fneg 0x3f2aaaab#32) = -(11184811/2^24) := by rw [real_neg, r23]
  have hb : |-(11184811/2^24) * real res.hi + 1| ≤ 1 + 1/2^20 := by
    obtain ⟨a1, a2⟩ := abs_le.mp g3
    rw [abs_le]; constructor <;> linarith
  have gf := fma_real fn g1 one (by rw [rn, r1]; linarith)
  rw [← hf, rn, r1] at gf
  obtain ⟨ff, ef⟩ := gf
  obtain ⟨ef1, ef2⟩ := near_of ef hb
  have fb : |real f| ≤ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.mp g3
    rw [abs_le]; constructor <;> linarith
  -- `step = d1*f`
  have gs := mulf_loose (D := 1/2^21) fd1 fd2 ff (by linarith) (by linarith) fb (by norm_num)
  rw [← hs] at gs
  obtain ⟨fs1, fs2, ds, sh, sl⟩ := gs
  -- `s = y1 - step.hi`
  have fns : finite (fneg step.hi) := finite_neg fs1
  have gt := two_real fy fns (by rw [real_neg, abs_neg, ← hY, abs_of_pos Y0]; linarith)
  rw [← hss, real_neg, ← hY] at gt
  obtain ⟨os, dsv⟩ := gt
  have dsp : |dv s| = dv s := abs_of_pos (by
    obtain ⟨a1, a2⟩ := abs_le.mp sh
    linarith)
  obtain ⟨su, sl', slo⟩ := ok_parts os
  rw [dsp] at su sl' slo
  obtain ⟨a1, a2⟩ := abs_le.mp sh
  -- the final rounding
  have fnl : finite (fneg step.lo) := finite_neg fs2
  have k := LogTools.rto_sum os.hi os.lo fnl
    (nat_small (by rw [real_neg, abs_neg]; linarith))
    (by
      intro z
      have : real s.hi = 0 := by unfold real; rw [z]; simp
      rw [this, abs_zero] at sl'
      linarith)
    (nat_le (by norm_num; linarith))
  dsimp only at k
  rw [← hy] at k
  obtain ⟨S0, hw, -⟩ := k
  have Sv : ((val s.hi + val s.lo + val (fneg step.lo) : ℤ) : ℝ)/2^149 = Y - dv step := by
    have e1' : dv s = real s.hi + real s.lo := rfl
    have e2' : dv step = real step.hi + real step.lo := rfl
    have e4 : ((val s.hi + val s.lo + val (fneg step.lo) : ℤ) : ℝ)/2^149 =
        real s.hi + real s.lo + real (fneg step.lo) := by unfold real; push_cast; ring
    rw [e4, real_neg]
    linarith
  generalize val s.hi + val s.lo + val (fneg step.lo) = S at *
  obtain ⟨b1, b2⟩ := abs_le.mp sl
  obtain ⟨c1, c2⟩ := abs_le.mp ds
  have vp : 0 < Y - dv step := by
    obtain ⟨u1, u2⟩ := abs_le.mp dh
    have e2' : dv step = real step.hi + real step.lo := rfl
    linarith
  have Sp : (0:ℝ) < S := by
    have h : (0:ℝ) < (S:ℝ)/2^149 := by rw [Sv]; exact vp
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  rw [ite_eq_right (by exact_mod_cast not_lt.mpr Sp.le), Nat.add_zero] at hw
  have nw := nearest_word hw
  rw [abs_of_pos Sp, Sv] at nw
  refine ⟨Y - dv step, vp, nw, ?_⟩
  rw [← hx]
  have dres : dv res = real res.hi + real res.lo := rfl
  apply halley_err (ρ := dv res) (A := dv a3) (d := dv d1) (h := real res.hi) (f := real f) yl e1
  · rw [abs_le]
    obtain ⟨u1, u2⟩ := abs_le.mp g5
    obtain ⟨v1, v2⟩ := abs_le.mp ex
    constructor <;> linarith
  · rw [abs_le]
    obtain ⟨u1, u2⟩ := abs_le.mp da
    constructor <;> linarith
  · exact dd.trans (by linarith)
  · rw [dres, show real res.hi - (real res.hi + real res.lo) = -real res.lo by ring, abs_neg]
    exact g4
  · rw [abs_le]; constructor <;> linarith
  · exact ds.trans (by linarith)

/-! The core and the integer comparisons of `Rcbrt.Right`. -/

/-- The core rounds a value `v` with `|a*v^3 - 1| ≤ 7/2^47`, for `a = 2^r*M/2^23`. -/
theorem core_close {r M : ℕ} (hr : r < 3) (lo : 2^23 ≤ M) (hi : M < 2^24) :
    ∃ v : ℝ, 0 < v ∧ Nearest v (Rcbrt.core r M) ∧ |2^r*((M:ℝ)/2^23)*v^3 - 1| ≤ 7/2^47 := by
  obtain ⟨kw, sw, hk, hs, fk, vk, fs, rs, s1, s2⟩ := kconst hr
  obtain ⟨fy0, ey0⟩ := seed_stage lo hi rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨fX, rX, fys, e0, yl, yh⟩ := scale_stage lo hi rfl fy0 ey0 fk vk hr fs rs s1 s2 rfl rfl
  have p1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have p4 : (2:ℝ)^r ≤ 4 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> norm_num
  have M1 : ((2^23 : ℕ) : ℝ) ≤ M := by exact_mod_cast lo
  have M2 : (M : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast hi.le
  push_cast at M1 M2
  have m1 : (1:ℝ) ≤ (M:ℝ)/2^23 := by rw [le_div_iff₀ (by positivity)]; linarith
  have m2 : (M:ℝ)/2^23 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have X1 : 1 ≤ real (fmul (Rcbrt.sig M) kw) := by rw [rX]; nlinarith
  have X8 : real (fmul (Rcbrt.sig M) kw) ≤ 8 := by rw [rX]; nlinarith
  obtain ⟨f1, R1, q1, q2⟩ := newton_stage fX X1 X8 fys e0 yl yh rfl rfl rfl rfl rfl
  obtain ⟨v, vp, nv, ev⟩ := halley_stage fX X1 X8 f1 R1 q1 q2 rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨v, vp, ?_, by rw [rX] at ev; exact ev⟩
  subst hk hs
  exact nv

/-- With `Far`, a close `v` lies on the same side of `t` as `a^(-1/3)`. -/
theorem far_side {a v u w t : ℝ} (a1 : 1 ≤ a) (hu : a*u*u*u ≤ 1)
    (hw : 1 ≤ a*w*w*w) (uw : w - u ≤ 1/2^49) (v0 : 0 < v) (hv : |a*v^3 - 1| ≤ 7/2^47)
    (t0 : 0 ≤ t) (ht : t + 1/2^44 ≤ u ∨ w + 1/2^44 ≤ t) :
    (t < v ∧ a*t^3 < 1) ∨ (v < t ∧ 1 < a*t^3) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have a0 : 0 < a := by linarith
  have u1 : u ≤ 1 := by
    by_contra n
    have c := one_lt_pow₀ (not_le.mp n) (by norm_num : (3:ℕ) ≠ 0)
    have := mul_le_mul_of_nonneg_right a1 (by positivity : (0:ℝ) ≤ u^3)
    linarith
  rcases ht with ht | ht
  · left
    constructor
    · by_contra n
      replace n := not_lt.mp n
      obtain ⟨d, hd⟩ : ∃ d, d = u - v := ⟨_, rfl⟩
      have d1 : 1/2^44 ≤ d := by linarith
      have d0 : (0:ℝ) ≤ d := by linarith
      have v1 : v ≤ 1 := by linarith
      have av : 0 ≤ a*v^2 := by positivity
      have av2 := mul_le_mul_of_nonneg_left v1 av
      have k : a*(v + d)^3 = a*v^3 + 3*(a*v^2)*d + (3*(a*v)*d^2 + a*d^3) := by ring
      have p1 : 0 ≤ 3*(a*v)*d^2 := by positivity
      have p2 : 0 ≤ a*d^3 := mul_nonneg a0.le (pow_nonneg d0 3)
      have m := mul_le_mul (show 1 - 7/2^47 ≤ a*v^2 by linarith) d1 (by norm_num) av
      have e : v + d = u := by linarith
      rw [e] at k
      linarith
    · have c := pow_lt_pow_left₀ (show t < u by linarith) t0 (by norm_num : (3:ℕ) ≠ 0)
      have := mul_lt_mul_of_pos_left c a0
      linarith
  · right
    have w0 : 0 < w := by
      by_contra n
      have := mul_nonneg (mul_nonneg a0.le (sq_nonneg w)) (neg_nonneg.mpr (not_lt.mp n))
      linarith
    have aw : 0 ≤ a*w^2 := by positivity
    have aw2 := mul_le_mul_of_nonneg_left (show w ≤ 1 + 1/2^49 by linarith) aw
    constructor
    · by_contra n
      replace n := not_lt.mp n
      obtain ⟨d, hd⟩ : ∃ d, d = v - w := ⟨_, rfl⟩
      have d1 : 1/2^44 ≤ d := by linarith
      have d0 : (0:ℝ) ≤ d := by linarith
      have k : a*(w + d)^3 = a*w^3 + 3*(a*w^2)*d + (3*(a*w)*d^2 + a*d^3) := by ring
      have p1 : 0 ≤ 3*(a*w)*d^2 := by positivity
      have p2 : 0 ≤ a*d^3 := mul_nonneg a0.le (pow_nonneg d0 3)
      have m := mul_le_mul (show 1/2 ≤ a*w^2 by linarith) d1 (by norm_num) aw
      have e : w + d = v := by linarith
      rw [e] at k
      linarith
    · have c := pow_lt_pow_left₀ (show w < t by linarith) w0.le (by norm_num : (3:ℕ) ≠ 0)
      have := mul_lt_mul_of_pos_left c a0
      linarith

theorem cube_nat (A z : ℕ) :
    (A:ℝ)/2^23 * ((z:ℝ)/2^25)^3 = ((A*(z*z*z) : ℕ) : ℝ)/2^98 := by
  push_cast; ring

theorem cube_lt {a : ℝ} {A z : ℕ} (ha : a = (A:ℝ)/2^23) (h : a*((z:ℝ)/2^25)^3 < 1) :
    A*(z*z*z) < 2^98 := by
  rw [ha, cube_nat, div_lt_one (by positivity)] at h
  exact_mod_cast h

theorem cube_gt {a : ℝ} {A z : ℕ} (ha : a = (A:ℝ)/2^23) (h : 1 < a*((z:ℝ)/2^25)^3) :
    2^98 < A*(z*z*z) := by
  rw [ha, cube_nat, one_lt_div (by positivity)] at h
  exact_mod_cast h

theorem cut_odd {i K : ℕ} (h : mid i = K * 2^125) : cut i = (K:ℝ)/2^25 := by
  rw [RsqrtReal.cut_of h]; field_simp

set_option maxHeartbeats 1000000 in
/-- `Far` and the error of the core give the integer comparisons of `Rcbrt.Right`. -/
theorem right_of {r M : ℕ} (hr : r < 3) (lo : 2^23 ≤ M) (hi : M < 2^24)
    (hF : Rcbrt.Far (((2^r*M : ℕ) : ℚ)/2^23)) : ∃ n, Rcbrt.Right r M n := by
  obtain ⟨v, v0, nv, ev⟩ := core_close hr lo hi
  obtain ⟨u, w, -, hu, hw, uw, hz⟩ := hF
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((2^r*M : ℕ) : ℝ)/2^23 := ⟨_, rfl⟩
  have ea : 2^r*((M:ℝ)/2^23) = a := by rw [ha]; push_cast; ring
  rw [ea] at ev
  have N1 : 2^23 ≤ 2^r*M := le_trans lo (Nat.le_mul_of_pos_left M (Nat.two_pow_pos r))
  have N8 : 2^r*M < 2^26 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
  have a1 : 1 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity)]
    have : ((2^23 : ℕ) : ℝ) ≤ ((2^r*M : ℕ) : ℝ) := by exact_mod_cast N1
    push_cast at this ⊢; linarith
  have a8 : a < 8 := by
    rw [ha, div_lt_iff₀ (by positivity)]
    have : ((2^r*M : ℕ) : ℝ) < ((2^26 : ℕ) : ℝ) := by exact_mod_cast N8
    push_cast at this ⊢; linarith
  have cast {p q : ℚ} (h : p ≤ q) : (p : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr h
  have cu : a*(u:ℝ)*(u:ℝ)*(u:ℝ) ≤ 1 := by have := cast hu; push_cast at this; rw [ha]; push_cast; exact this
  have cw : 1 ≤ a*(w:ℝ)*(w:ℝ)*(w:ℝ) := by have := cast hw; push_cast at this; rw [ha]; push_cast; exact this
  have cuw : (w:ℝ) - (u:ℝ) ≤ 1/2^49 := by have := cast uw; push_cast at this; exact this
  have side (z : ℕ) (hz' : z % 2 = 1) : ((z:ℝ)/2^25 < v ∧ a*((z:ℝ)/2^25)^3 < 1) ∨
      (v < (z:ℝ)/2^25 ∧ 1 < a*((z:ℝ)/2^25)^3) := by
    refine far_side a1 cu cw cuw v0 ev (by positivity) ?_
    rcases hz z hz' with h | h
    · left; have := cast h; push_cast at this; exact this
    · right; have := cast h; push_cast at this; exact this
  obtain ⟨e1, e2⟩ := abs_le.mp ev
  have vlo : 1/2 - 1/2^26 < v := by
    by_contra n
    replace n := not_lt.mp n
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0.le n 3) (by linarith : (0:ℝ) ≤ a)
    have k : a*(1/2 - 1/2^26)^3 < 8*(1/2 - 1/2^26)^3 := mul_lt_mul_of_pos_right a8 (by norm_num)
    have nn : 8*(1/2 - 1/2^26 : ℝ)^3 < 1 - 7/2^47 := by norm_num
    linarith
  have vhi : v < 1 + 1/2^24 := by
    by_contra n
    replace n := not_lt.mp n
    have c := pow_le_pow_left₀ (by norm_num) n 3
    have := mul_le_mul_of_nonneg_right a1 (by positivity : (0:ℝ) ≤ v^3)
    have nn : (1 + 7/2^47 : ℝ) < (1 + 1/2^24)^3 := by norm_num
    linarith
  have cl : cut (126*2^23 - 1) = 1/2 - 1/2^26 := by
    unfold cut; rw [show mid (126*2^23 - 1) = 33554431*2^124 by decide +kernel]; push_cast; norm_num
  have ch : cut (127*2^23) = 1 + 1/2^24 := by
    unfold cut; rw [show mid (127*2^23) = 2^150 + 2^126 by decide +kernel]; push_cast; norm_num
  obtain ⟨-, nv2⟩ := nv
  have w_lo : 126*2^23 ≤ (Rcbrt.core r M).toNat := by
    have := (nv2 (126*2^23 - 1) (by norm_num)).mpr (.inl (by rw [cl]; exact vlo))
    omega
  have w_hi : (Rcbrt.core r M).toNat ≤ 127*2^23 := by
    by_contra n
    replace n := not_le.mp n
    rcases (nv2 (127*2^23) (by norm_num)).mp n with c | ⟨c, -⟩ <;> rw [ch] at c <;> linarith
  obtain ⟨n, hn⟩ : ∃ n, (Rcbrt.core r M).toNat = 125*2^23 + n :=
    ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  rw [hn] at nv2 w_lo w_hi
  refine ⟨n, ?_, by omega, by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hn]; unfold Rsqrt.root; rw [BitVec.toNat_ofNat]; omega
  · rcases Nat.lt_or_ge (2^23) n with lt | ge
    · have c := (nv2 (125*2^23 + n - 1) (by omega)).mp (by omega)
      have cv := cut_odd (RsqrtReal.mid_down (q := 125) lt (by omega))
      have cle : ((2*n-1 : ℕ) : ℝ)/2^25 ≤ v := by
        rcases c with c | ⟨c, -⟩ <;> rw [cv] at c <;> linarith
      rcases side (2*n-1) (by omega) with ⟨-, h⟩ | ⟨h, -⟩
      · exact cube_lt ha h
      · linarith
    · have e : n = 2^23 := by omega
      subst e
      apply cube_lt ha
      have : ((2*2^23-1 : ℕ) : ℝ)/2^25 = 1/2 - 1/2^25 := by norm_num
      rw [this]
      have k : a*(1/2 - 1/2^25)^3 < 8*(1/2 - 1/2^25)^3 := mul_lt_mul_of_pos_right a8 (by norm_num)
      have nn : 8*(1/2 - 1/2^25 : ℝ)^3 ≤ 1 := by norm_num
      linarith
  · rcases Nat.lt_or_ge n (2^24) with lt | ge
    · have m := RsqrtReal.mid_down (q := 125) (n := n+1) (by omega) (by omega)
      rw [show 125*2^23 + (n+1) - 1 = 125*2^23 + n by omega, show 2*(n+1)-1 = 2*n+1 by omega] at m
      have cv := cut_odd m
      have vle : v ≤ ((2*n+1 : ℕ) : ℝ)/2^25 := by
        rw [← cv]
        by_contra h
        replace h := not_le.mp h
        have := (nv2 (125*2^23 + n) (by omega)).mpr (.inl h)
        omega
      rcases side (2*n+1) (by omega) with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact cube_gt ha h
    · have e : n = 2^24 := by omega
      subst e
      apply cube_gt ha
      have : ((2*2^24+1 : ℕ) : ℝ)/2^25 = 1 + 1/2^25 := by norm_num
      rw [this]
      have := mul_le_mul_of_nonneg_right a1 (by norm_num : (0:ℝ) ≤ (1 + 1/2^25)^3)
      have nn : (1:ℝ) < (1 + 1/2^25)^3 := by norm_num
      linarith

/-- Every core result satisfies `Rcbrt.Right`. -/
theorem core_right {r M : ℕ} (hr : r < 3) (lo : 2^23 ≤ M) (hi : M < 2^24) :
    ∃ n, Rcbrt.Right r M n := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact (Classical.em (M ∈ Rcbrt.points Rcbrt.near0)).elim (Rcbrt.listed hr)
      fun h => right_of hr lo hi (Rcbrt.far_all hr lo hi h)
  · exact (Classical.em (M ∈ Rcbrt.points Rcbrt.near1)).elim (Rcbrt.listed hr)
      fun h => right_of hr lo hi (Rcbrt.far_all hr lo hi h)
  · exact (Classical.em (M ∈ Rcbrt.points Rcbrt.near2)).elim (Rcbrt.listed hr)
      fun h => right_of hr lo hi (Rcbrt.far_all hr lo hi h)

/-! From the integer comparisons to the real function. -/

theorem rpow_cube {X : ℝ} (X0 : 0 < X) : 0 < X ^ (-(1/3:ℝ)) ∧ (X ^ (-(1/3:ℝ)))^3 * X = 1 := by
  refine ⟨Real.rpow_pos_of_pos X0 _, ?_⟩
  have e : (X ^ (-(1/3:ℝ)))^3 = X⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul X0.le,
      show (-(1/3:ℝ)) * ((3:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [e, inv_mul_cancel₀ X0.ne']

/-- `X^(-1/3)` is above `A` when `A^3*X < 1`. -/
theorem below_c {X A : ℝ} (X0 : 0 < X) (h : A^3 * X < 1) : A < X ^ (-(1/3:ℝ)) := by
  obtain ⟨c0, c3⟩ := rpow_cube X0
  by_contra n
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c0.le (not_lt.mp n) 3) X0.le
  linarith

/-- `X^(-1/3)` is below `B` when `B^3*X > 1`. -/
theorem above_c {X B : ℝ} (X0 : 0 < X) (B0 : 0 < B) (h : 1 < B^3 * X) : X ^ (-(1/3:ℝ)) < B := by
  obtain ⟨c0, c3⟩ := rpow_cube X0
  by_contra n
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ B0.le (not_lt.mp n) 3) X0.le
  linarith

/-- The cube of `K*2^q/2^150` times `X = M*2^E/2^173`. -/
theorem cube_scale {M E q : ℕ} {X : ℝ} (hX : X = (M:ℝ) * 2^E / 2^173) (hq : q + E/3 = 175)
    (K : ℝ) : (K*2^q/2^150)^3 * X = K^3 * M * 2^(E%3) / 2^98 := by
  have e : (2:ℝ)^E = 2^(3*(E/3)) * 2^(E%3) := by rw [← pow_add]; congr 1; omega
  have g : ((2:ℝ)^q)^3 * 2^(3*(E/3)) = 2^525 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hX, e]
  calc (K*2^q/2^150)^3 * ((M:ℝ) * (2^(3*(E/3)) * 2^(E%3)) / 2^173)
      = K^3 * M * 2^(E%3) * ((((2:ℝ)^q)^3 * 2^(3*(E/3))) / (2^450 * 2^173)) := by ring
    _ = K^3 * M * 2^(E%3) / 2^98 := by rw [g]; ring

/-- The word `q*2^23 + n` is nearest to `X^(-1/3)` when `n` satisfies `Rcbrt.Right`. -/
theorem nearest_mag {M E n q : ℕ} {X : ℝ} (hX : X = (M:ℝ) * 2^E / 2^173) (M1 : 2^23 ≤ M)
    (M2 : M < 2^24) (hq : q + E/3 = 175) (n1 : 2^23 ≤ n) (n2 : n ≤ 2^24)
    (below : 2^(E%3)*M*((2*n-1)*(2*n-1)*(2*n-1)) < 2^98)
    (above : 2^98 < 2^(E%3)*M*((2*n+1)*(2*n+1)*(2*n+1))) :
    Nearest (X ^ (-(1/3:ℝ))) (BitVec.ofNat 32 (q*2^23 + n)) := by
  have M0 : (0:ℝ) < M := by have : 0 < M := by omega
                            exact_mod_cast this
  have X0 : 0 < X := by rw [hX]; positivity
  have hc : (BitVec.ofNat 32 (q*2^23 + n)).toNat = q*2^23 + n := by
    rw [BitVec.toNat_ofNat]; omega
  have cs := cube_scale hX hq
  have r4 : (2:ℝ)^(E%3) ≤ 4 := by
    rcases (by omega : E%3 = 0 ∨ E%3 = 1 ∨ E%3 = 2) with e | e | e <;> rw [e] <;> norm_num
  have Mr : (M:ℝ) < 2^24 := by exact_mod_cast M2
  apply RsqrtReal.nearest_strict (by rw [hc]; omega) (by rw [hc]; omega)
  · rw [hc]
    rcases Nat.lt_or_eq_of_le n1 with lt | eq
    · rw [RsqrtReal.cut_of (RsqrtReal.mid_down (q := q) lt n2)]
      apply below_c X0
      rw [cs]
      have b : ((2^(E%3)*M*((2*n-1)*(2*n-1)*(2*n-1)) : ℕ) : ℝ) < 2^98 := by exact_mod_cast below
      rw [div_lt_one (by positivity)]
      push_cast at b ⊢
      linarith
    · -- The result is a power of two: its lower neighbor is closer.
      have m1 := RsqrtReal.mid_low (q := q) eq.symm
      have c1 : cut (q*2^23 + n - 1) < ((2*n : ℕ) : ℝ) * 2^q / 2^150 := by
        unfold cut
        have : (mid (q*2^23 + n - 1) : ℝ) < ((2*n*2^q : ℕ) : ℝ) := by exact_mod_cast m1
        push_cast at this ⊢
        gcongr
      refine lt_trans c1 (below_c X0 ?_)
      rw [cs]
      have e : (n:ℝ) = 2^23 := by exact_mod_cast eq.symm
      push_cast
      rw [e, div_lt_one (by positivity)]
      linarith [mul_le_mul_of_nonneg_left r4 M0.le]
  · rw [hc]
    have m2 := RsqrtReal.mid_up (q := q) n1 n2
    have c2 : ((2*n+1 : ℕ) : ℝ) * 2^q / 2^150 ≤ cut (q*2^23 + n) := by
      unfold cut
      have : ((((2*n+1) * 2^q : ℕ)) : ℝ) ≤ (mid (q*2^23 + n) : ℝ) := by exact_mod_cast m2
      push_cast at this ⊢
      gcongr
    refine lt_of_lt_of_le (above_c X0 (by positivity) ?_) c2
    rw [cs]
    have b : (2:ℝ)^98 < ((2^(E%3)*M*((2*n+1)*(2*n+1)*(2*n+1)) : ℕ) : ℝ) := by exact_mod_cast above
    rw [one_lt_div (by positivity)]
    push_cast at b ⊢
    linarith

theorem word_bits {q n : ℕ} (hq : q ≤ 175) (n2 : n ≤ 2^24) :
    (2^31 + (q*2^23 + n)) % 2^32 % 2^31 = q*2^23 + n ∧ 2^31 ≤ (2^31 + (q*2^23 + n)) % 2^32 := by
  omega

end RcbrtReal

/-- `1/cbrt v`: the real power `v^(-1/3)` for `v ≥ 0`, extended to negative `v` as an odd
function. For `v ≠ 0` it is the only real `y` with `v*y^3 = 1` (`rcbrt_cube`, `rcbrt_unique`). -/
noncomputable def rcbrt (v : ℝ) : ℝ := if 0 ≤ v then v ^ (-(1/3:ℝ)) else -((-v) ^ (-(1/3:ℝ)))

theorem rcbrt_pos {v : ℝ} (h : 0 < v) : rcbrt v = v ^ (-(1/3:ℝ)) := by
  unfold rcbrt; exact ite_eq_left h.le

theorem rcbrt_neg {v : ℝ} (h : v < 0) : rcbrt v = -((-v) ^ (-(1/3:ℝ))) := by
  unfold rcbrt; exact ite_eq_right (not_le.mpr h)

theorem rcbrt_cube {v : ℝ} (h : v ≠ 0) : v * rcbrt v ^ 3 = 1 := by
  rcases lt_or_gt_of_ne h with n | p
  · obtain ⟨-, c⟩ := RcbrtReal.rpow_cube (neg_pos.mpr n)
    rw [rcbrt_neg n]
    linear_combination c
  · obtain ⟨-, c⟩ := RcbrtReal.rpow_cube p
    rw [rcbrt_pos p]
    linear_combination c

theorem rcbrt_unique {v y : ℝ} (h : v * y^3 = 1) : y = rcbrt v := by
  have v0 : v ≠ 0 := by rintro rfl; simp at h
  have c := rcbrt_cube v0
  have e : y^3 = rcbrt v ^ 3 := mul_left_cancel₀ v0 (h.trans c.symm)
  exact (Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).injective e

open RcbrtReal AsIfReal.Softsign AsIfReal.Hypot1 in
/-- **`as_if_rcbrtf_cr` is correctly rounded.** For every finite nonzero input, normal or
subnormal, of either sign, the result is `1/cbrt x` rounded to nearest, ties to even. -/
theorem rcbrtf_correct {x : W} (fx : finite x) (nz : real x ≠ 0) :
    Rounds (rcbrt (real x)) (as_if_rcbrtf_cr x) := by
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  have a := abs_code x
  have pos : 0 < x.toNat % 2^31 := by
    by_contra z
    rw [show x.toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel] at a
    exact nz (abs_eq_zero.mp (by rw [a]; simp))
  obtain ⟨M, E, hv, M1, M2, E1, E2, hw⟩ := Rcbrt.finite pos fin
  obtain ⟨n, hc, n1, n2, below, above⟩ := core_right (r := E%3) (by omega) M1 M2
  have hres := hw n hc n1 n2
  have rX : |real x| = (M:ℝ) * 2^E / 2^173 := by
    have hv' : (value F.n (x.toNat % 2^31) : ℝ) * 2^24 = M * 2^E := by exact_mod_cast hv
    rw [a, div_eq_div_iff (by positivity) (by positivity), show (2:ℝ)^173 = 2^24*2^149 by norm_num,
      ← mul_assoc, hv']
  have q0 : (175 - E/3) + E/3 = 175 := by omega
  generalize 175 - E/3 = q at hres q0
  have mag := nearest_mag rX M1 M2 q0 n1 n2 below above
  have ax : 0 < |real x| := abs_pos.mpr nz
  have lx := x.isLt
  have rc := Sqrt1pm1.real_code x
  unfold Rounds
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · left
    have rx := rc.1 s
    rw [rcbrt_pos (by rw [rx]; exact ax), rx]
    have e : as_if_rcbrtf_cr x = BitVec.ofNat 32 (q*2^23 + n) := by
      rw [hres, Nat.div_eq_of_lt s, Nat.zero_mul, Nat.zero_add]
    exact ⟨Real.rpow_pos_of_pos ax _, by rw [e]; exact mag⟩
  · right
    have rx := rc.2 s
    rw [rcbrt_neg (by rw [rx]; exact neg_lt_zero.mpr ax), rx]
    simp only [neg_neg]
    have e : as_if_rcbrtf_cr x = BitVec.ofNat 32 (2^31 + (q*2^23 + n)) := by
      rw [hres, Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact s) (by exact lx), Nat.one_mul]
    obtain ⟨w1, w2⟩ := word_bits (Nat.le.intro q0) n2
    rw [e, mag_word, BitVec.toNat_ofNat, w1]
    exact ⟨neg_lt_zero.mpr (Real.rpow_pos_of_pos ax _), w2, mag⟩

/-- **Every finite input.** `±0`, the pole of `1/cbrt`, give the infinity with the sign of `x`;
all other finite inputs round `1/cbrt x` correctly. -/
theorem rcbrtf_finite {x : W} (fx : finite x) :
    (real x = 0 → as_if_rcbrtf_cr x = BitVec.ofNat 32 (x.toNat/2^31*2^31 + 0x7f800000)) ∧
    (real x ≠ 0 → Rounds (rcbrt (real x)) (as_if_rcbrtf_cr x)) := by
  refine ⟨fun h => (Rcbrt.special x).1 ?_, rcbrtf_correct fx⟩
  have a := Hypot1.abs_code x
  rw [h, abs_zero] at a
  by_contra n
  have s : value F.n 0 < value F.n (x.toNat % 2^31) := value_strict (by omega)
  rw [show value F.n 0 = 0 by decide +kernel] at s
  have : (0:ℝ) < value F.n (x.toNat % 2^31) := by exact_mod_cast s
  have : (0:ℝ) < (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by positivity
  linarith

/-- The remaining inputs: `±0` give `±inf`, `±inf` give `±0`, and every NaN gives the quiet NaN
`0x7fc00000`. -/
theorem rcbrtf_special :
    as_if_rcbrtf_cr 0#32 = 0x7f800000#32 ∧ as_if_rcbrtf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_rcbrtf_cr 0x7f800000#32 = 0#32 ∧ as_if_rcbrtf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → as_if_rcbrtf_cr x = 0x7fc00000#32 := by
  refine ⟨?_, ?_, ?_, ?_, fun x h => (Rcbrt.special x).2.2 h⟩
  · rw [(Rcbrt.special _).1 (by decide)]; decide
  · rw [(Rcbrt.special _).1 (by decide)]; decide
  · rw [(Rcbrt.special _).2.1 (by decide)]; decide
  · rw [(Rcbrt.special _).2.1 (by decide)]; decide

end AsIfReal
