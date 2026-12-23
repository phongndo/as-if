import AsIfReal.Asinh
import AsIfReal.Acos
import AsIf.MathCore.AtanhAll
import AsIf.MathCore.AtanhLow
import AsIf.MathCore.TanpiDiv
import AsIf.MathCore.SinhPair
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
`as_if_atanhf_cr` is correctly rounded. The logarithm of a pair is that of `AsIfReal.Asinh`.
-/

namespace AsIfReal.Atanh
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p
open AsIfReal.Asin (ev ev_int ev_line ev_size posCell posCell_sound weights odd_deriv of_val word_pair cut_mono)
open AsIfReal.Asinh (within_real unit_real poly_ev odd_close cell_of cubic_real square_real poly_pair log_pair logE)
open AsIfReal.Expm1 (mixAt mix_point rounds_self)
open AsIf.Atanh
open AsIf.Sweep (forceNat_eq)
open AsIf.Asinh (numerator mid_split goodAt goodAt_sound)
open Real (log artanh)
open AsIf.Model (Within)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

theorem pow_same {a b : ℕ} (h : a = b) : (2:ℝ)^a = 2^b := by rw [h]

/-! The function. -/

theorem artanh_odd (x : ℝ) : artanh (-x) = -artanh x := by
  unfold Real.artanh
  rw [← Real.log_inv, ← Real.sqrt_inv, inv_div, sub_neg_eq_add, ← sub_eq_add_neg]

theorem artanh_deriv {x : ℝ} (h0 : -1 < x) (h1 : x < 1) : HasDerivAt artanh ((1 - x^2)⁻¹) x := by
  have p : 0 < 1 + x := by linarith
  have q : 0 < 1 - x := by linarith
  have d1 : HasDerivAt (fun y => log (1 + y)) (1/(1+x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log p.ne'
  have d2 : HasDerivAt (fun y => log (1 - y)) (-1/(1-x)) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).log q.ne'
  have d := (d1.sub d2).const_mul (1/2)
  have e : 1/2*(1/(1+x) - -1/(1-x)) = (1 - x^2)⁻¹ := by
    have : 1 - x^2 ≠ 0 := by rw [show 1 - x^2 = (1+x)*(1-x) by ring]; positivity
    field_simp; ring
  rw [e] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  change artanh y = 1/2*(log (1 + y) - log (1 - y))
  rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩,
    Real.log_div (show 0 < 1 + y by linarith [hy.1]).ne' (show 0 < 1 - y by linarith [hy.2]).ne']

/-! The polynomials. -/

theorem ev_add (a b : List ℤ) (x : ℝ) : ev (addL a b) x = ev a x + ev b x := by
  induction a generalizing b with
  | nil => simp [addL, ev]
  | cons c a ih => cases b with
    | nil => simp [addL, ev]
    | cons d b => simp only [addL, ev, ih]; push_cast; ring

theorem ev_mul (a b : List ℤ) (x : ℝ) : ev (mulL a b) x = ev a x * ev b x := by
  induction a with
  | nil => simp [mulL, ev]
  | cons c a ih => simp only [mulL, ev_add, Asin.ev_smul, ev, ih]; push_cast; ring

theorem ev_derive (l : List ℤ) (x : ℝ) : HasDerivAt (ev l) (ev (derive l) x) x := by
  induction l with
  | nil => simpa [ev, derive] using hasDerivAt_const x (0:ℝ)
  | cons c l ih =>
    have d := ((hasDerivAt_id x).mul ih).const_add (c:ℝ)
    have e : 1*ev l x + id x*ev (derive l) x = ev (derive (c::l)) x := by
      simp only [derive, ev_add, ev, id]; push_cast; ring
    rw [e] at d
    exact d

/-- The input that belongs to `z`. -/
noncomputable def arg (p : Piece) (z : ℝ) : ℝ := (p.C + 2^p.r*z)/2^p.h

/-- The error of a piece, in units of `2^-100`. -/
noncomputable def gap (p : Piece) (z : ℝ) : ℝ := ev p.line z - 2^100*artanh (arg p z)

theorem cancel_square {Z H R : ℝ} (hZ : Z ≠ 0) (hH : H ≠ 0) : (Z/H^2)⁻¹*(R/H)*Z = R*H := by
  rw [inv_div]; field_simp

theorem smooth_real {p : Piece} (h : p.smooth = true) {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |gap p z - gap p y| ≤ 2*p.eps := by
  unfold Piece.smooth at h
  simp only [Piece.withLine_eq, Cell.forceInts_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨room, -⟩, -⟩, -⟩, h⟩ := h
  have H0 : (0:ℝ) < 2^p.h := by positivity
  have room' : (p.C:ℝ) + 2^p.r < 2^p.h := by exact_mod_cast room
  have C0 : (0:ℝ) ≤ p.C := by positivity
  have R0 : (0:ℝ) < 2^p.r := by positivity
  -- The size of the inputs.
  have inside {t : ℝ} (ht : |t| ≤ 1) : |p.C + 2^p.r*t| ≤ p.C + 2^p.r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg C0, abs_mul, abs_of_pos R0]
    linarith [mul_le_mul_of_nonneg_left ht R0.le]
  have der (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      HasDerivWithinAt (gap p) (ev (derive p.line) t - 2^100*((1 - arg p t^2)⁻¹*(2^p.r/2^p.h))) (Set.Icc (-1) 1) t := by
    have i := inside (abs_le.mpr ht)
    have a : |arg p t| < 1 := by
      unfold arg; rw [abs_div, abs_of_pos H0, div_lt_one H0]; linarith
    have a := abs_lt.mp a
    have inner : HasDerivAt (arg p) (2^p.r/2^p.h) t := by
      have := (((hasDerivAt_id t).const_mul ((2:ℝ)^p.r)).const_add (p.C:ℝ)).div_const ((2:ℝ)^p.h)
      rw [mul_one] at this
      exact this
    exact ((ev_derive p.line t).sub (((artanh_deriv a.1 a.2).comp t inner).const_mul _)).hasDerivWithinAt
  have bound (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ‖ev (derive p.line) t - 2^100*((1 - arg p t^2)⁻¹*(2^p.r/2^p.h))‖ ≤ (p.eps:ℝ) := by
    have i := inside (abs_le.mpr ht)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = p.C + 2^p.r*t := ⟨_, rfl⟩
    rw [← hX] at i
    have sq : X^2 ≤ ((p.C:ℝ) + 2^p.r)^2 := by rw [← sq_abs X]; gcongr
    have sq2 : ((p.C:ℝ) + 2^p.r)^2 < (2^p.h)^2 := by gcongr
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (2^p.h)^2 - X^2 := ⟨_, rfl⟩
    have Z0 : 0 < Z := by rw [hZ]; linarith
    -- The polynomial of the check.
    have s := ev_size (addL (mulL p.quad (derive p.line)) [-((2^(100+p.r+p.h) : ℕ) : ℤ)]) (t := t) (H := 1)
      (by simpa using abs_le.mpr ht)
    have h := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_sub (by
      have : (p.C + 2^p.r)^2 ≤ (2^p.h)^2 := Nat.pow_le_pow_left room.le 2
      rwa [← pow_mul, mul_comm p.h 2] at this)] at h
    have q : ev p.quad t = Z := by
      have le : p.C ≤ 2^p.h := by have : 0 < 2^p.r := Nat.pow_pos (by decide); omega
      rw [hZ, hX]
      simp only [Piece.quad, ev]
      push_cast [Nat.cast_sub le]
      rw [show (4:ℝ)^p.r = (2^p.r)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    rw [ev_add, ev_mul, q] at s
    have k : ev [-((2^(100+p.r+p.h) : ℕ) : ℤ)] t = -(2^100*2^p.r*2^p.h) := by
      simp only [ev]; push_cast; rw [pow_add, pow_add]; ring
    rw [k] at s
    have e : ev (derive p.line) t - 2^100*((1 - arg p t^2)⁻¹*(2^p.r/2^p.h)) =
        (Z*ev (derive p.line) t + -(2^100*2^p.r*2^p.h))/Z := by
      have a : 1 - arg p t^2 = Z/(2^p.h)^2 := by
        unfold arg; rw [hZ, ← hX, div_pow, sub_div, div_self (by positivity : ((2:ℝ)^p.h)^2 ≠ 0)]
      have b := cancel_square (R := 2^p.r) Z0.ne' H0.ne'
      rw [a, eq_div_iff Z0.ne']; linear_combination (-2^100)*b
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0]
    refine (s.trans h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    push_cast
    rw [hZ, show (2:ℝ)^(2*p.h) = (2^p.h)^2 by rw [← pow_mul, mul_comm]]
    linarith
  have m := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le der bound (abs_le.mp hy) (abs_le.mp hz)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at m
  refine m.trans ?_
  have w : |z - y| ≤ 2 := by
    have a := abs_le.mp hy; have b := abs_le.mp hz
    rw [abs_le]; constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ p.eps by positivity)]

/-- An input of a piece as `z`. -/
noncomputable def spot (p : Piece) (X : ℝ) : ℝ := (X - p.C)/2^p.r

theorem arg_spot (p : Piece) (X : ℝ) : arg p (spot p X) = X/2^p.h := by
  have h : (2:ℝ)^p.r*((X - p.C)/2^p.r) = X - p.C := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^p.r ≠ 0)]
  unfold arg spot; rw [h, add_sub_cancel]

theorem spot_small {p : Piece} (h : p.smooth = true) {X : ℝ} (lo : (p.lo:ℝ) ≤ X) (hi : X ≤ p.hi) :
    |spot p X| ≤ 1 := by
  unfold Piece.smooth at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have a : (p.C:ℝ) ≤ p.lo + 2^p.r := by exact_mod_cast h.1.1.1.2
  have b : (p.hi:ℝ) ≤ p.C + 2^p.r := by exact_mod_cast h.1.1.2
  unfold spot
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^p.r), div_le_one (by positivity), abs_le]
  constructor <;> linarith

theorem at_real (p : Piece) (X : ℕ) : ((p.at X : ℤ) : ℝ) = p.scale*ev p.line (spot p X) := by
  unfold Piece.at Piece.scale spot
  rw [ev_int, ev_line _ _ _ (by rw [p.line_length])]
  push_cast; rfl

/-- **The chain**: the error of every piece is at most its `err`. -/
theorem chain_real {p : Piece} {l : List Piece} (ch : AsIf.Atanh.chain p l = true) (all : ∀ q ∈ p::l, q.smooth = true)
    (start : ∀ X : ℝ, (p.lo:ℝ) ≤ X → X ≤ p.hi → |gap p (spot p X)| ≤ p.err) :
    ∀ q ∈ p::l, ∀ X : ℝ, (q.lo:ℝ) ≤ X → X ≤ q.hi → |gap q (spot q X)| ≤ q.err := by
  induction l generalizing p with
  | nil =>
    intro q mem
    rw [List.mem_singleton.mp mem]; exact start
  | cons q l ih =>
    simp only [AsIf.Atanh.chain, Bool.and_eq_true] at ch
    obtain ⟨j, ch⟩ := ch
    have sp := all p List.mem_cons_self
    have sq := all q (List.mem_cons_of_mem _ List.mem_cons_self)
    have next : ∀ X : ℝ, (q.lo:ℝ) ≤ X → X ≤ q.hi → |gap q (spot q X)| ≤ q.err := by
      intro X lo hi
      simp only [Piece.joins, Piece.withAt_eq, forceNat_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at j
      obtain ⟨meet, j⟩ := j
      have lohi {p : Piece} (h : p.smooth = true) : (p.lo:ℝ) ≤ p.hi := by
        unfold Piece.smooth at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at h
        exact_mod_cast h.1.2
      have a := start p.hi (lohi sp) le_rfl
      have b := smooth_real sq (spot_small sq le_rfl (lohi sq)) (spot_small sq lo hi)
      have S0 : (0:ℝ) < p.scale := by unfold Piece.scale; positivity
      have T0 : (0:ℝ) < q.scale := by unfold Piece.scale; positivity
      have j := (Nat.cast_le (α := ℝ)).mpr j
      push_cast at j
      rw [Nat.cast_natAbs] at j
      push_cast at j
      rw [at_real, at_real, show p.scale*ev p.line (spot p p.hi)*q.scale - q.scale*ev q.line (spot q q.lo)*p.scale =
        (ev p.line (spot p p.hi) - ev q.line (spot q q.lo))*((p.scale:ℝ)*q.scale) by ring, abs_mul,
        abs_of_pos (mul_pos S0 T0), ← add_mul] at j
      have j := le_of_mul_le_mul_right j (mul_pos S0 T0)
      have same : arg p (spot p p.hi) = arg q (spot q q.lo) := by
        rw [arg_spot, arg_spot, div_eq_div_iff (by positivity) (by positivity)]
        exact_mod_cast meet
      have e : gap q (spot q X) = (gap q (spot q X) - gap q (spot q q.lo)) + gap p (spot p p.hi) -
          (ev p.line (spot p p.hi) - ev q.line (spot q q.lo)) := by
        unfold gap; rw [same]; ring
      rw [e]
      have t1 := abs_add_le (gap q (spot q X) - gap q (spot q q.lo)) (gap p (spot p p.hi))
      have t2 := abs_sub (gap q (spot q X) - gap q (spot q q.lo) + gap p (spot p p.hi))
        (ev p.line (spot p p.hi) - ev q.line (spot q q.lo))
      linarith
    intro r mem
    rcases List.mem_cons.mp mem with e | mem
    · rw [e]; exact start
    · exact ih ch (fun r hr => all r (List.mem_cons_of_mem _ hr)) next r mem

/-- A number from the start of the chain on lies in a piece or beyond all of them. -/
theorem chain_covers {p : Piece} {l : List Piece} (ch : AsIf.Atanh.chain p l = true) {y : ℝ} (lo : (p.lo:ℝ) ≤ y*2^p.h) :
    (∃ q ∈ p::l, (q.lo:ℝ) ≤ y*2^q.h ∧ y*2^q.h < q.hi) ∨ ∀ q ∈ p::l, (q.hi:ℝ) ≤ y*2^q.h := by
  induction l generalizing p with
  | nil =>
    rcases lt_or_ge (y*2^p.h) p.hi with h | h
    · exact .inl ⟨p, List.mem_cons_self, lo, h⟩
    · right; intro q mem; rw [List.mem_singleton.mp mem]; exact h
  | cons q l ih =>
    simp only [AsIf.Atanh.chain, Bool.and_eq_true] at ch
    rcases lt_or_ge (y*2^p.h) p.hi with h | h
    · exact .inl ⟨p, List.mem_cons_self, lo, h⟩
    have j := ch.1
    simp only [Piece.joins, Bool.and_eq_true, Nat.beq_eq] at j
    have meet : (p.hi:ℝ)*2^q.h = q.lo*2^p.h := by exact_mod_cast j.1
    have next : (q.lo:ℝ) ≤ y*2^q.h := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 2^p.h)
      rw [← meet]
      calc (p.hi:ℝ)*2^q.h ≤ y*2^p.h*2^q.h := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    rcases ih ch.2 next with ⟨r, mem, b⟩ | far
    · exact .inl ⟨r, List.mem_cons_of_mem _ mem, b⟩
    · right; intro r mem
      rcases List.mem_cons.mp mem with e | mem
      · rw [e]; exact h
      · exact far r mem

/-! The arithmetic up to 1/4. -/

/-- The coefficients of `x*(1 + x^2*P(x^2))` in units of `2^-100`. -/
def odd : List ℤ := 2^100 :: polyCoeffs
def slope : List ℤ := weights 0 odd

/-- `(slope*(1-z) - 1)/z` in units of `2^-100`. -/
def defect : List ℤ := (mulL slope [1, -1]).tail

/-- 100 times the bound of the derivative, in units of `2^-100`. -/
def allowance : List ℤ := [100*2^52, 0, 0, 0, 24000*2^67]

theorem defect_ok : mulL slope [1, -1] = 2^100 :: defect := by decide +kernel
theorem defect_small : ((List.range 16).all fun j =>
    posCell (addL allowance (defect.map (107*·))) 12 8 (16*j+8) &&
    posCell (addL allowance (defect.map (-107*·))) 12 8 (16*j+8)) = true := by decide +kernel

/-- The polynomial itself lies between 1/8 and 3/8. -/
theorem size_low : posCell (addL [-2^97] (polyCoeffs.map (1*·))) 5 1 1 = true := by decide +kernel
theorem size_high : posCell (addL [3*2^97] (polyCoeffs.map (-1*·))) 5 1 1 = true := by decide +kernel

theorem slope_near {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/16) :
    |ev slope z/2^100 - (1-z)⁻¹| ≤ z*(1/2^48 + 240/2^33*z^4) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1/2^48 + 240/2^33*z^4 := ⟨_, rfl⟩
  obtain ⟨j, hj, near⟩ := cell_of (n := 16) (q := 12) (by decide) z0 (by push_cast; norm_num at *; linarith)
  have c := List.all_eq_true.mp defect_small j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at c
  have c1 := posCell_sound c.1 near
  have c2 := posCell_sound c.2 near
  rw [ev_add, Asin.ev_smul] at c1 c2
  have al : ev allowance z = 100*2^100*A := by
    rw [hA]; simp only [allowance, ev]; push_cast; ring
  rw [al] at c1 c2
  push_cast at c1 c2
  have d := congrArg (ev · z) defect_ok
  simp only [ev_mul, ev] at d
  push_cast at d
  have q : 0 < 1 - z := by linarith
  have e : ev slope z/2^100 - (1-z)⁻¹ = z*(ev defect z/2^100)/(1-z) := by
    rw [eq_div_iff q.ne', sub_mul, inv_mul_cancel₀ q.ne']; linear_combination d/2^100
  have E1 : 107/100*|ev defect z/2^100| ≤ A := by
    have : 107*|ev defect z| ≤ 100*2^100*A := by
      rw [show 107*|ev defect z| = |107*ev defect z| by rw [abs_mul]; norm_num, abs_le]
      constructor <;> linarith
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100), mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [e, ← hA, abs_div, abs_mul, abs_of_nonneg z0, abs_of_pos q, div_le_iff₀ q, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ z0
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have := mul_le_mul_of_nonneg_left (show 100/107 ≤ 1 - z by linarith) A0
  linarith

/-- **The polynomial is close to the function.** -/
theorem artanh_poly {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/4) :
    |x + x^3*Log.poly polyCoeffs (x^2) - artanh x| ≤ x^3/3/2^48 + 240/11*x^11/2^33 := by
  have h := odd_close (f := artanh) (f' := fun y => (1-y^2)⁻¹) (l := odd) (r := 1/4) (a := 1/2^48)
    (b := 240/2^33) (n := 4) (by norm_num) Real.artanh_zero
    (fun y hy => artanh_deriv (by linarith [hy.1]) (by linarith [hy.2])) (fun y hy => ?_) ⟨x0, x1⟩
  · rw [show x*ev odd (x^2)/2^100 = x + x^3*Log.poly polyCoeffs (x^2) by
      rw [poly_ev, odd, ev]; push_cast; ring] at h
    refine h.trans (le_of_eq ?_)
    push_cast; ring
  · exact slope_near (sq_nonneg y) (by nlinarith [hy.1, hy.2])

/-- **The polynomial up to 1/4**, on pairs. -/
theorem poly_real {a : W} (fa : finite a) (lo : 1/2^14 ≤ real a) (hi : real a ≤ 1/4) :
    Ok (AsIf.Atanh.poly (asif_df_2prod a a)) ∧
      |dv (AsIf.Atanh.poly (asif_df_2prod a a)) - Log.poly polyCoeffs (real a^2)| ≤ 155/2/2^48 ∧
      1/10 ≤ |Log.poly polyCoeffs (real a^2)| ∧ |Log.poly polyCoeffs (real a^2)| ≤ 2/5 := by
  obtain ⟨o, e, h0, h1, l, -⟩ := square_real fa lo (hi.trans (by norm_num))
  generalize asif_df_2prod a a = t at *
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have z1 : real a^2 ≤ 1/16 := by nlinarith
  have z0 : 1/2^28 ≤ real a^2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) lo 2)
  -- The size of the polynomial.
  have size : 1/10 ≤ |Log.poly polyCoeffs (real a^2)| ∧ |Log.poly polyCoeffs (real a^2)| ≤ 2/5 := by
    obtain ⟨P, hP⟩ : ∃ P, P = Log.poly polyCoeffs (real a^2) := ⟨_, rfl⟩
    have size : 1/10 ≤ P ∧ P ≤ 2/5 := by
      have c1 := posCell_sound size_low (z := real a^2) (by
        rw [abs_le]; push_cast; constructor <;> norm_num at * <;> linarith [sq_nonneg (real a)])
      have c2 := posCell_sound size_high (z := real a^2) (by
        rw [abs_le]; push_cast; constructor <;> norm_num at * <;> linarith [sq_nonneg (real a)])
      rw [ev_add, Asin.ev_smul] at c1 c2
      rw [hP, poly_ev]
      simp only [ev] at c1 c2
      push_cast at c1 c2
      constructor
      · rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
      · rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
    rw [← hP, abs_of_pos (by linarith [size.1])]
    exact size
  -- The range of the square.
  have l' := abs_le.mp l
  have D : real t.hi + real t.lo = real a^2 := e
  have h2 : 1/2^29 ≤ real t.hi := by linarith
  have big := size.1
  rw [← e] at big ⊢
  have near : Ok (AsIf.Atanh.poly t) ∧ |dv (AsIf.Atanh.poly t) - Log.poly polyCoeffs (dv t)| ≤ (1240:ℕ)/2^52 := by
    by_cases s : real t.hi ≤ 1/2^19
    · exact poly_pair (G := 1240) (L := 2^130) (T := 2^140) (AsIf.Atanh.poly_near (by decide +kernel)) o (by norm_num) (by norm_num)
        (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big (by norm_num)
    · by_cases s' : real t.hi ≤ 1/2^9
      · exact poly_pair (G := 1240) (L := 2^140) (T := 2^150) (AsIf.Atanh.poly_near (by decide +kernel)) o (by norm_num) (by norm_num)
          (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big (by norm_num)
      · exact poly_pair (G := 1240) (L := 2^150) (T := 2^155 + 2^133) (AsIf.Atanh.poly_near (by decide +kernel)) o (by norm_num) (by norm_num)
          (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big (by norm_num)
  exact ⟨near.1, near.2.trans (by norm_num), big, by rw [e]; exact size.2⟩

/-- **The branch up to 1/4.** -/
theorem low_real {a : W} (fa : finite a) (lo : 1/2^12 ≤ real a) (hi : real a ≤ 1/4) :
    Ok (low a) ∧ |dv (low a) - artanh (real a)| ≤ 8*real a/2^48 - 1/2^88 := by
  have lo' : 1/2^14 ≤ real a := le_trans (by norm_num) lo
  have hi' : real a ≤ 1/2 := hi.trans (by norm_num)
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨-, -, -, -, -, oc, ec⟩ := square_real fa lo' hi'
  obtain ⟨op, ep, p0, p1⟩ := poly_real fa lo' hi
  obtain ⟨o, e⟩ := cubic_real fa lo' hi' oc ec op ep p0 p1 (by norm_num) (by norm_num)
  refine ⟨o, ?_⟩
  change |dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (AsIf.Atanh.poly (asif_df_2prod a a)))) - _| ≤ _
  have ap := artanh_poly A0.le hi
  have t := abs_add_le (dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a)
    (AsIf.Atanh.poly (asif_df_2prod a a)))) - (real a + real a^3*Log.poly polyCoeffs (real a^2)))
    (real a + real a^3*Log.poly polyCoeffs (real a^2) - artanh (real a))
  rw [sub_add_sub_cancel] at t
  refine t.trans ((add_le_add e ap).trans ?_)
  generalize real a = A at *
  have A2 : A^2 ≤ 1/16 := by nlinarith
  have A3 : A^3 ≤ 1/16*A := by
    rw [show A^3 = A^2*A by ring]; exact mul_le_mul_of_nonneg_right A2 A0.le
  have A11 : A^11 ≤ 1/2^20*A := by
    rw [show A^11 = (A^2)^5*A by ring]
    refine mul_le_mul_of_nonneg_right ?_ A0.le
    calc (A^2)^5 ≤ (1/16)^5 := by gcongr
      _ = _ := by norm_num
  norm_num at *; linarith

/-! The logarithm above 1/4. -/

/-- The quotient of two normalized pairs. -/
theorem quotient_pair {n d : DF} (on : Ok n) (od : Ok d) (n0 : 1 ≤ real n.hi) (n1 : real n.hi ≤ 4)
    (d0 : 1/2^30 ≤ real d.hi) (d1 : real d.hi ≤ 4) :
    Ok (asif_df_div n d) ∧ |dv (asif_df_div n d) * dv d - dv n| ≤ real n.hi/2^44 := by
  have back {x y : W} (h : |real x| ≤ 1/2^24 * |real y|) : 2^24*(val x).natAbs ≤ (val y).natAbs := by
    unfold real at h
    rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149), mul_div_assoc',
      div_le_div_iff_of_pos_right (by positivity)] at h
    have : ((2^24*(val x).natAbs : ℕ) : ℝ) ≤ ((val y).natAbs : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have ln := back on.small
  have ld := back od.small
  rw [Softsign.real_rv] at n0 n1 d0 d1
  have n0 : 1 ≤ Real32.rv n.hi := by exact_mod_cast n0
  have n1 : Real32.rv n.hi ≤ 4 := by exact_mod_cast n1
  have d0 : 1/2^30 ≤ Real32.rv d.hi := by
    have : ((1/2^30 : ℚ) : ℝ) ≤ (Real32.rv d.hi : ℝ) := by push_cast; exact d0
    exact_mod_cast this
  have d1 : Real32.rv d.hi ≤ 4 := by exact_mod_cast d1
  have wide : Within (Real32.rv d.hi) (2^20) := ⟨by linarith [(by positivity : (0:ℚ) < 1/2^30)], by linarith⟩
  have away : 1/2^40 ≤ Real32.rv d.hi ∨ Real32.rv d.hi ≤ -(1/2^40) :=
    .inl (le_trans (by norm_num) d0)
  obtain ⟨f1, f2, near⟩ := AsIf.Tanpi.div_near on.hi on.lo od.hi od.lo ln ld (.inl rfl) (le_trans (by norm_num) n0)
    (n1.trans (by norm_num)) wide away
  have small := AsIf.Hyp.div_ratio on.hi on.lo od.hi od.lo ln ld (.inl rfl) (le_trans (by norm_num) n0)
    (n1.trans (by norm_num)) wide away
  refine ⟨⟨f1, f2, natAbs_real small⟩, ?_⟩
  have near := within_real near
  push_cast at near
  unfold dv
  rw [Softsign.real_rv, Softsign.real_rv, Softsign.real_rv, Softsign.real_rv, Softsign.real_rv, Softsign.real_rv]
  exact near

/-- The error of the branch above 1/4, for twice the function. -/
noncomputable def twiceE (θ : ℝ) : ℝ := (96*θ + 200)/2^50

/-- `log ((1+x)/(1-x))`. -/
theorem double_artanh {x : ℝ} (x0 : -1 < x) (x1 : x < 1) : 2*artanh x = log ((1+x)/(1-x)) := by
  rw [Real.artanh_eq_half_log ⟨x0.le, x1.le⟩]; ring

theorem twice_real {a : W} (fa : finite a) (lo : 1/4 ≤ real a) (hi : real a ≤ 1 - 1/2^24) :
    Ok (twice a) ∧ |dv (twice a) - 2*artanh (real a)| ≤ twiceE (artanh (real a)) - 1/2^88 := by
  have A0 : 0 < real a := by linarith
  have A1 : 0 < 1 - real a := by linarith [(by positivity : (0:ℝ) < 1/2^24)]
  rw [double_artanh (by linarith) (by linarith)]
  have θ : artanh (real a) = 1/2*log ((1 + real a)/(1 - real a)) :=
    Real.artanh_eq_half_log ⟨by linarith, by linarith⟩
  obtain ⟨on, en⟩ := two_real real_one.1 fa (by
    rw [real_one.2, abs_one, abs_of_pos A0]; norm_num at *; linarith)
  have fn : finite (fneg a) := finite_neg fa
  obtain ⟨od, ed⟩ := two_real (b := fneg a) real_one.1 fn (by
    rw [real_one.2, abs_one, real_neg, abs_neg, abs_of_pos A0]; norm_num at *; linarith)
  rw [real_one.2] at en ed
  rw [real_neg, ← sub_eq_add_neg] at ed
  unfold twice AsIf.Atanh.ratio
  generalize asif_df_2sum 0x3f800000#32 a = n at *
  generalize asif_df_2sum 0x3f800000#32 (fneg a) = d at *
  generalize real a = A at *
  have hn := hi_pos on (by rw [en]; linarith)
  have hd := hi_pos od (by rw [ed]; exact A1)
  have pn := ok_parts on
  have pd := ok_parts od
  rw [abs_of_pos hn, en, abs_of_pos (by linarith : 0 < 1 + A)] at pn
  rw [abs_of_pos hd, ed, abs_of_pos A1] at pd
  have n0 : 1 ≤ real n.hi := by norm_num at *; linarith
  have n1 : real n.hi ≤ (1+1/2^23)*(1+A) := by norm_num at *; linarith
  obtain ⟨oq, eq⟩ := quotient_pair on od n0 (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by norm_num at *; linarith)
  rw [en, ed] at eq
  generalize asif_df_div n d = q at *
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1+A)/(1-A) := ⟨_, rfl⟩
  have YA : Y*(1-A) = 1+A := by rw [hY]; field_simp
  rw [← hY] at θ ⊢
  have Y1 : 5/3 ≤ Y := by rw [hY, div_le_div_iff₀ (by norm_num) A1]; linarith
  have Y2 : Y ≤ 2^25 := by
    rw [hY, div_le_iff₀ A1]; norm_num at *; linarith
  have near : |dv q - Y| ≤ 1001/1000/2^44*Y := by
    refine le_of_mul_le_mul_right ?_ A1
    rw [show |dv q - Y| * (1-A) = |dv q*(1-A) - (1+A)| by
      rw [← YA, ← sub_mul, abs_mul, abs_of_pos A1], mul_assoc, YA]
    refine eq.trans ?_
    norm_num at *; linarith
  have b := abs_le.mp near
  have D0 : 16/10 ≤ dv q := by norm_num at *; linarith
  have D1 : 0 < dv q := by linarith
  obtain ⟨ol, el⟩ := log_pair oq (Y := dv q) (by linarith) (by norm_num at *; linarith) (by
    rw [_root_.sub_self, abs_zero]; positivity)
  have move : |log (dv q) - log Y| ≤ 1003/1000/2^44 := by
    have c := Log.log_close (a := dv q) (b := Y) (B := 999/1000*Y) (d := 1001/1000/2^44*Y) (by positivity)
      (by norm_num at *; linarith) (by linarith) near
    refine c.trans ?_
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  refine ⟨ol, ?_⟩
  have t := abs_add_le (dv (asif_log_df q 0#32) - log (dv q)) (log (dv q) - log Y)
  rw [sub_add_sub_cancel] at t
  have m := abs_le.mp move
  unfold twiceE
  unfold logE at el
  rw [θ]
  norm_num [-abs_nonneg] at *; linarith

/-! Half of a rounded result. -/

theorem half_word : finite (0x3f000000#32 : W) ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel

/-- Half of a normal word that is not in the lowest binade has the code of the binade below. -/
theorem half_code {w : W} (lo : 2^24 ≤ w.toNat) (hi : w.toNat < 0x7f800000) :
    (fmul 0x3f000000#32 w).toNat = w.toNat - 2^23 := by
  have fw : finite w := by unfold finite; rw [F_sign, F_inf]; omega
  have v : val w = value F.n w.toNat := by
    have c := val_code w
    rw [Nat.mod_eq_of_lt (by omega)] at c
    have := c.2.1 (by omega)
    omega
  obtain ⟨i, hi'⟩ : ∃ i, i = w.toNat - 2^23 := ⟨_, rfl⟩
  have twice : value F.n w.toNat = 2*value F.n i := by
    rw [value_fields (by omega), value_fields (by omega), show w.toNat % 2^23 = i % 2^23 by omega,
      show w.toNat/2^23 - 1 = (i/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  have e : (BitVec.ofNat 32 i : W).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have fi : finite (BitVec.ofNat 32 i : W) := by unfold finite; rw [e, F_sign, F_inf]; omega
  have vi : val (BitVec.ofNat 32 i : W) = value F.n i := by
    have c := val_code (BitVec.ofNat 32 i : W)
    rw [e, Nat.mod_eq_of_lt (by omega)] at c
    have := c.2.1 (by omega)
    omega
  obtain ⟨f, r⟩ := mul_exact (y := val (BitVec.ofNat 32 i : W)) half_word.1 fw
    (by rw [half_word.2, v, vi, twice]; push_cast; ring) (AsIf.EFT.Lane.fits fi)
  have pos : 0 < value F.n i := by
    have := value_strict (show 0 < i by omega)
    omega
  have same : fmul 0x3f000000#32 w = BitVec.ofNat 32 i :=
    word_eq f fi r (by change val (mul _ _) ≠ 0; rw [r, vi]; exact_mod_cast pos.ne')
  rw [same, e, hi']

/-- The midpoints of a binade are half of those of the next one. -/
theorem half_cut {i : ℕ} (lo : 2^23 ≤ i) : cut (i + 2^23) = 2*cut i := by
  have up {j : ℕ} (h : 2^23 ≤ j) : value F.n (j + 2^23) = 2*value F.n j := by
    rw [value_fields (by omega), value_fields h, show (j + 2^23) % 2^23 = j % 2^23 by omega,
      show (j + 2^23)/2^23 - 1 = (j/2^23 - 1) + 1 by omega, Nat.pow_succ]
    ring
  unfold cut mid
  rw [show i + 2^23 + 1 = (i+1) + 2^23 by omega, up lo, up (by omega)]
  push_cast; ring

theorem half_nearest {θ : ℝ} {w : W} (t0 : 1/2 ≤ θ) (t1 : θ ≤ 2^20) (h : Nearest θ w) :
    Nearest (θ/2) (fmul 0x3f000000#32 w) := by
  have c1 : cut 0x1000000 < 1/4 := by
    unfold cut; rw [show mid 0x1000000 = 2^25 + 2 by decide +kernel]; push_cast; norm_num
  have c2 : 2^20 < cut 0x4f000000 := by
    unfold cut; rw [show mid 0x4f000000 = (2^24+1)*2^157 by decide +kernel]; push_cast; norm_num
  have lo : 0x1000000 < w.toNat := (h.2 0x1000000 (by decide)).mpr (.inl (by linarith))
  have hi : w.toNat ≤ 0x4f000000 := by
    by_contra m
    rcases (h.2 0x4f000000 (by decide)).mp (not_le.mp m) with c | c
    · linarith
    · linarith [c.1]
  have code := half_code (w := w) (by omega) (by omega)
  refine ⟨by omega, fun i hi' => ?_⟩
  rw [code]
  by_cases small : i < 2^23
  · refine ⟨fun _ => .inl ?_, fun _ => by omega⟩
    have := cut_mono (show i ≤ 0x1000000 by omega)
    linarith
  · have small := not_lt.mp small
    by_cases top : i + 2^23 < 0x7f800000
    · have e := h.2 (i + 2^23) top
      rw [half_cut small] at e
      rw [show (i < w.toNat - 2^23) ↔ (i + 2^23 < w.toNat) by omega, e, show (i + 2^23) % 2 = i % 2 by omega]
      constructor <;> (rintro (c | c); exacts [.inl (by linarith), .inr ⟨by linarith [c.1], c.2⟩])
    · refine ⟨fun _ => by omega, fun c => ?_⟩
      have := cut_mono (show 0x4f000000 ≤ i by omega)
      exfalso
      rcases c with c | c
      · linarith
      · linarith [c.1]

/-! A tested input. -/

theorem balance_real {x t : ℝ} (x0 : -1 < x) (x1 : x < 1) :
    (0 < (1-x)*Real.exp t - (1+x)*Real.exp (-t) → artanh x < t) ∧
    ((1-x)*Real.exp t - (1+x)*Real.exp (-t) < 0 → t < artanh x) := by
  have d := double_artanh x0 x1
  have p : 0 < 1 - x := by linarith
  have q : 0 < 1 + x := by linarith
  have e : Real.exp (2*artanh x)*(1-x) = 1+x := by
    rw [d, Real.exp_log (by positivity)]; field_simp
  have k : (1-x)*Real.exp t - (1+x)*Real.exp (-t) = (1-x)*Real.exp (-t)*(Real.exp (2*t) - Real.exp (2*artanh x)) := by
    have : Real.exp (2*t)*Real.exp (-t) = Real.exp t := by rw [← Real.exp_add]; ring_nf
    linear_combination (-(1-x))*this + Real.exp (-t)*e
  have m : 0 < (1-x)*Real.exp (-t) := mul_pos p (Real.exp_pos _)
  rw [k]
  constructor <;> intro h
  · have := pos_of_mul_pos_right h m.le
    linarith [Real.exp_lt_exp.mp (sub_pos.mp this)]
  · have : Real.exp (2*t) - Real.exp (2*artanh x) < 0 := by
      by_contra n
      linarith [mul_nonneg m.le (not_lt.mp n)]
    linarith [Real.exp_lt_exp.mp (sub_neg.mp this)]

theorem side_real {above : Bool} {i : ℕ} {x : W} (x0 : -1 < real x) (x1 : real x < 1)
    (h : side above i (val x) = true) : bif above then artanh (real x) < cut i else cut i < artanh (real x) := by
  unfold side at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨i0, i1⟩, ⟨⟨⟨⟨g60, cell⟩, c1⟩, c2⟩, top⟩, h⟩ := h
  have G0 : (0:ℝ) < 2^AsIf.Asinh.scaleOf i := by positivity
  have ht : cut i*2^AsIf.Asinh.scaleOf i = ((numerator i : ℤ) : ℝ) := by
    unfold cut
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    exact_mod_cast mid_split i0 i1
  have size : |cut i| ≤ 128 := by
    rw [abs_of_pos (Asin.cut_pos i)]
    refine le_of_mul_le_mul_right ?_ G0
    rw [ht]
    have : ((numerator i : ℕ) : ℝ) ≤ ((2^(AsIf.Asinh.scaleOf i+7) : ℕ) : ℝ) := by exact_mod_cast top
    rw [Int.cast_natCast]
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have m := abs_le.mp (mix_point (m := balance (val x)) g60 ht size cell c1 c2)
  have e : mixAt (balance (val x)) (cut i) =
      2^149*((1 - real x)*Real.exp (cut i) - (1 + real x)*Real.exp (-cut i)) := by
    unfold mixAt balance real; push_cast; ring
  obtain ⟨U, U0, hU, -, -, -, -⟩ := Asinh.units_split 0
  rw [e, hU] at m
  clear hU
  have b := balance_real (t := cut i) x0 x1
  generalize (1 - real x)*Real.exp (cut i) - (1 + real x)*Real.exp (-cut i) = B at *
  cases above
  · simp only [Bool.cond_false, decide_eq_true_eq] at h ⊢
    refine b.2 ?_
    have h := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at h
    by_contra n
    linarith [m.1, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2^149) (not_lt.mp n)) U0.le]
  · simp only [Bool.cond_true, decide_eq_true_eq] at h ⊢
    refine b.1 ?_
    have h := (Int.cast_lt (R := ℝ)).mpr h
    by_contra n
    have := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2^149) (neg_nonneg.mpr (not_lt.mp n))) U0.le
    linarith [m.2]

theorem point_real {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) (x0 : 0 ≤ real a)
    (x1 : real a < 1) (h : good a = true) : Nearest (artanh (real a)) (as_if_atanhf_cr a) := by
  unfold good at h
  rw [forceWord_eq, fast_eq lo hi] at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨top, l⟩, u⟩ := h
  have y0 : 2^23 ≤ (as_if_atanhf_cr a).toNat - 1 := by
    unfold side at l
    simp only [Bool.and_eq_true, Nat.ble_eq] at l
    exact l.1.1
  exact Asin.nearest_between (by omega) top (side_real (by linarith) x1 l) (side_real (by linarith) x1 u)

/-! All inputs below 1. -/

theorem first_near (X : ℝ) (lo : (origin.lo:ℝ) ≤ X) (hi : X ≤ origin.hi) : |gap origin (spot origin X)| ≤ origin.err := by
  have s := smooth_real origin_ok.1 (spot_small origin_ok.1 le_rfl (by
    have := origin_ok.1
    unfold Piece.smooth at this
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact_mod_cast this.1.2)) (spot_small origin_ok.1 lo hi)
  have z : gap origin (spot origin origin.lo) = 0 := by
    unfold gap
    rw [arg_spot]
    have e := at_real origin origin.lo
    rw [origin_ok.2.1, Int.cast_zero] at e
    have S0 : (0:ℝ) < origin.scale := by unfold Piece.scale; positivity
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h S0.ne'
    · rw [h, show origin.lo = 0 from rfl]; simp [Real.artanh_zero]
  rw [z, _root_.sub_zero] at s
  refine s.trans ?_
  have : 2*origin.eps ≤ origin.err := origin_ok.2.2
  exact_mod_cast this

/-- What the table says about one input. -/
theorem piece_real {p : Piece} (mem : p ∈ pieces) {a : W} (fa : finite a) {y : ℝ} (hy : real a = y)
    (lo : (p.lo:ℝ) ≤ y*2^p.h) (hi : y*2^p.h < p.hi) :
    good a = true ∨ ∃ δ : ℝ, p.g ≤ 36 ∧ δ*2^p.g ≤ 1/2 ∧ 2^24 ≤ artanh y*2^p.g ∧ artanh y*2^p.g ≤ 2^25 ∧
      (y ≤ 1/4 → 8*y/2^48 ≤ δ) ∧ (1/4 ≤ y → (p.g ≤ 26 ∧ twiceE (artanh y) ≤ 2*δ)) ∧
      ∀ z : ℤ, z % 2 = 1 → δ*2^p.g ≤ |artanh y*2^p.g - z| := by
  obtain ⟨ins, tol, clear, hits⟩ := pieces_ok p mem
  have near := chain_real chain_ok smooth_all first_near p (List.mem_cons_of_mem _ mem)
  unfold Piece.tolerant at tol
  simp only [Bool.and_eq_true, Nat.ble_eq] at tol
  obtain ⟨⟨⟨⟨⟨⟨l23, h24⟩, h0⟩, h1⟩, g36⟩, small⟩, tol⟩ := tol
  have H0 : (0:ℝ) < 2^p.h := by positivity
  have G0 : (0:ℝ) < 2^p.g := by positivity
  -- The input is a multiple of the step.
  have vh : (2:ℝ)^149 = 2^p.h*2^(149-p.h) := by rw [← pow_add]; exact pow_same (by omega)
  have va : (val a : ℝ) = y*2^p.h*2^(149-p.h) := by
    rw [← hy]; unfold real; rw [vh]; field_simp
  obtain ⟨N, hN⟩ := Asinh.on_grid (x := a) (v := 149-p.h) (by
    rw [va]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((2^23 : ℕ) : ℝ) ≤ p.lo := by exact_mod_cast l23
    push_cast at this; linarith)
  have NX : y*2^p.h = N := by
    have P : (0:ℝ) < 2^(149-p.h) := by positivity
    have := va.symm.trans (congrArg (Int.cast (R := ℝ)) hN)
    push_cast at this
    exact mul_right_cancel₀ P.ne' this
  rw [NX] at lo hi
  obtain ⟨X, rfl⟩ : ∃ X : ℕ, N = X := by
    have : (0:ℤ) ≤ N := by
      have : (p.lo : ℤ) ≤ N := by exact_mod_cast lo
      omega
    exact ⟨N.toNat, by omega⟩
  rw [Int.cast_natCast] at NX lo hi
  have lo' : p.lo ≤ X := by exact_mod_cast lo
  have hi' : X < p.hi := by exact_mod_cast hi
  by_cases listed : X - p.lo ∈ p.skip
  · left
    refine goodAt_sound (Piece.of_hits hits lo' hi' listed) fa (by rw [hN, Nat.cast_mul]) ?_
    have : 0 < X*2^(149-p.h) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    exact_mod_cast this.ne'
  right
  have yX : y = X/2^p.h := by rw [eq_div_iff H0.ne']; exact NX
  -- The value of the polynomial.
  have S0 : (0:ℝ) < p.scale := by unfold Piece.scale; positivity
  have val {Z : ℕ} (l : p.lo ≤ Z) (h : Z ≤ p.hi) :
      |((p.at Z : ℤ) : ℝ) - p.scale*(2^100*artanh ((Z:ℝ)/2^p.h))| ≤ (p.scale:ℝ)*(p.err:ℝ) := by
    have n := near Z (by exact_mod_cast l) (by exact_mod_cast h)
    unfold gap at n
    rw [arg_spot] at n
    rw [at_real, ← mul_sub, abs_mul, abs_of_pos S0]
    exact mul_le_mul_of_nonneg_left n S0.le
  unfold Piece.inside at ins
  simp only [Piece.withAt_eq, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at ins
  obtain ⟨⟨-, gle⟩, i1, i2⟩ := ins
  have hh : (2:ℝ)^p.half*2^p.g = p.scale*2^100 := by
    unfold Piece.half Piece.scale; push_cast; rw [← pow_add, ← pow_add]; exact pow_same (by omega)
  have K0 : (0:ℝ) < p.scale*2^100 := by positivity
  have top : (p.hi:ℝ) ≤ 2^p.h := by
    have : p.hi ≤ 2^p.h := h24.trans (Nat.pow_le_pow_right (by decide) h0)
    exact_mod_cast this
  have mono {Y Z : ℕ} (l : Y ≤ Z) (h : Z < p.hi) : artanh ((Y:ℝ)/2^p.h) ≤ artanh ((Z:ℝ)/2^p.h) := by
    have hz : (Z:ℝ) < p.hi := by exact_mod_cast h
    have hl : (Y:ℝ) ≤ Z := by exact_mod_cast l
    refine Real.artanh_le_artanh (lt_of_lt_of_le (by norm_num) (by positivity : (0:ℝ) ≤ _)) ?_ (by gcongr)
    rw [div_lt_one H0]; linarith
  have r1 : 2^24 ≤ artanh y*2^p.g := by
    have i1 := (Int.cast_le (R := ℝ)).mpr i1
    push_cast at i1
    have v := (abs_le.mp (val le_rfl (by omega))).2
    have m := mul_le_mul_of_nonneg_left (mono lo' hi') K0.le
    rw [← yX] at m
    have q := mul_le_mul_of_nonneg_right (show 2^24*(2:ℝ)^p.half ≤ p.scale*2^100*artanh y by linarith) G0.le
    refine le_of_mul_le_mul_right ?_ K0
    calc 2^24*((p.scale:ℝ)*2^100) = 2^24*(2:ℝ)^p.half*2^p.g := by rw [← hh]; ring
      _ ≤ _ := q
      _ = _ := by ring
  have r2 : artanh y*2^p.g ≤ 2^25 := by
    have i2 := (Int.cast_le (R := ℝ)).mpr i2
    push_cast at i2
    have v := (abs_le.mp (val (Z := p.hi-1) (by omega) (by omega))).1
    have m := mul_le_mul_of_nonneg_left (mono (show X ≤ p.hi-1 by omega) (by omega)) K0.le
    rw [← yX] at m
    have q := mul_le_mul_of_nonneg_right (show p.scale*2^100*artanh y ≤ 2^25*(2:ℝ)^p.half by linarith) G0.le
    refine le_of_mul_le_mul_right ?_ K0
    calc _ = p.scale*2^100*artanh y*2^p.g := by ring
      _ ≤ _ := q
      _ = 2^25*((p.scale:ℝ)*2^100) := by rw [← hh]; ring
  -- The sweep.
  have far : ∀ z : ℤ, z % 2 = 1 → ((p.D:ℝ) - p.err)/2^100*2^p.g ≤ |artanh y*2^p.g - z| := by
    intro z hz
    have c := Piece.clear_sound clear lo' hi' listed hz
    have c := (Nat.cast_le (α := ℝ)).mpr c
    rw [Nat.cast_natAbs] at c
    push_cast at c
    have v := val lo' hi'.le
    rw [← yX] at v
    have t := abs_sub_abs_le_abs_sub (((p.at X : ℤ) : ℝ) - z*2^p.half) (((p.at X : ℤ) : ℝ) - p.scale*(2^100*artanh y))
    rw [sub_sub_sub_cancel_left] at t
    have t : p.scale*((p.D:ℝ) - p.err) ≤ |p.scale*(2^100*artanh y) - z*2^p.half| := by linarith
    refine le_of_mul_le_mul_left ?_ K0
    have k : (p.scale:ℝ)*2^100 * |artanh y*2^p.g - z| = |p.scale*(2^100*artanh y) - z*2^p.half| * 2^p.g := by
      have a : (p.scale:ℝ)*2^100 * |artanh y*2^p.g - z| = |(p.scale:ℝ)*2^100*(artanh y*2^p.g - z)| := by
        rw [abs_mul, abs_of_pos K0]
      have b : |p.scale*(2^100*artanh y) - z*2^p.half| * 2^p.g =
          |(p.scale*(2^100*artanh y) - z*2^p.half)*2^p.g| := by rw [abs_mul, abs_of_pos G0]
      rw [a, b]
      congr 1; linear_combination (z:ℝ)*hh
    rw [k]
    calc _ = p.scale*((p.D:ℝ) - p.err)*2^p.g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right t G0.le
  refine ⟨((p.D:ℝ) - p.err)/2^100, g36, ?_, r1, r2, fun y4 => ?_, fun y4 => ?_, far⟩
  · have d := (Nat.cast_le (α := ℝ)).mpr small
    push_cast at d
    have : 0 ≤ (p.err:ℝ)*2^p.g := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), show (1:ℝ)/2*2^100 = 2^99 by norm_num, sub_mul]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    cases c : Nat.ble (4*p.hi) (2^p.h) with
    | true =>
      rw [c, cond_t, Nat.ble_eq] at tol
      have t := (Nat.cast_le (α := ℝ)).mpr tol
      push_cast at t
      have h51 : (2:ℝ)^51 = 2^p.h*2^(51-p.h) := by rw [← pow_add]; exact pow_same (by omega)
      have e : 8*y/2^48*2^100 = 16*X*2^(51-p.h) := by
        rw [← NX, show (2:ℝ)^100 = 2^48*(2*2^51) by norm_num, h51]; ring
      rw [e]
      have hl := hi.le
      have : 16*(X:ℝ)*2^(51-p.h) ≤ 16*p.hi*2^(51-p.h) := by gcongr
      linarith
    | false =>
      rw [c, cond_f, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at tol
      have t := (Nat.cast_le (α := ℝ)).mpr tol.2
      push_cast at t
      have : (0:ℝ) ≤ 48*2^(26-p.g)*2^49 := by positivity
      rw [show 8*y/2^48*2^100 = 2^55*y by ring]
      linarith
  · cases c : Nat.ble (4*p.hi) (2^p.h) with
    | true =>
      exfalso
      have c := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true c)
      push_cast at c
      have := mul_le_mul_of_nonneg_right y4 H0.le
      rw [NX] at this
      linarith
    | false =>
      rw [c, cond_f, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at tol
      refine ⟨tol.1, ?_⟩
      have t := (Nat.cast_le (α := ℝ)).mpr tol.2
      push_cast at t
      have g26 : (2:ℝ)^26 = 2^(26-p.g)*2^p.g := by rw [← pow_add]; exact pow_same (by omega)
      have half : 2*artanh y ≤ 2^(26-p.g) := by
        refine le_of_mul_le_mul_right ?_ G0
        rw [← g26]; linarith
      have : twiceE (artanh y)*2^100 ≤ 2*((p.D:ℝ) - p.err) := by
        unfold twiceE
        rw [show (96*artanh y + 200)/2^50*2^100 = (96*artanh y + 200)*2^50 by ring]
        linarith
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact this

/-- **A magnitude from `2^-12` up to 1.** -/
theorem mag_rounds {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) :
    Nearest (artanh (real a)) (as_if_atanhf_cr a) := by
  obtain ⟨fa, a0, a1⟩ := Asinh.bounds (u := 1/2^12) (v := 1 - 1/2^24) lo (show a.toNat ≤ 0x3f7fffff by omega) (by decide)
    (by rw [show value F.n 0x39800000 = 2^137 by decide +kernel]; push_cast; norm_num)
    (by rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
  have small : real a < 1 := by linarith [(by positivity : (0:ℝ) < 1/2^24)]
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have point := point_real lo hi A0.le small
  have good_or : good a = true ∨ ∃ g : ℕ, ∃ δ : ℝ, g ≤ 36 ∧ δ*2^g ≤ 1/2 ∧ 2^24 ≤ artanh (real a)*2^g ∧
      artanh (real a)*2^g ≤ 2^25 ∧ (real a ≤ 1/4 → 8*real a/2^48 ≤ δ) ∧
      (1/4 ≤ real a → (g ≤ 26 ∧ twiceE (artanh (real a)) ≤ 2*δ)) ∧
      ∀ z : ℤ, z % 2 = 1 → δ*2^g ≤ |artanh (real a)*2^g - z| := by
    rcases chain_covers chain_ok (y := real a) (by
      rw [show origin.lo = 0 from rfl, Nat.cast_zero]; exact mul_nonneg A0.le (by positivity)) with ⟨q, mem, l, h⟩ | far
    · rcases List.mem_cons.mp mem with e | mem
      · exfalso
        rw [e, show origin.hi = 2^23 from rfl, show origin.h = 35 from rfl] at h
        push_cast at h; norm_num at *; linarith
      · rcases piece_real mem fa rfl l h with g | ⟨δ, r⟩
        · exact .inl g
        · exact .inr ⟨q.g, δ, r⟩
    · -- The inputs after the last piece.
      left
      obtain ⟨q, mem, h24, top⟩ := last_ok
      have far := far q (List.mem_cons_of_mem _ mem)
      rw [h24, show q.hi = 16776192 from top.trans (by norm_num)] at far
      push_cast at far
      have va : (val a : ℝ) = real a*2^24*2^125 := by
        unfold real; rw [show (2:ℝ)^149 = 2^24*2^125 by norm_num]; field_simp
      obtain ⟨N, hN⟩ := Asinh.on_grid (x := a) (v := 125) (by rw [va]; norm_num at *; linarith)
      have NX : real a*2^24 = N := by
        have := va.symm.trans (congrArg (Int.cast (R := ℝ)) hN)
        rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] at this
        exact mul_right_cancel₀ (by positivity : (2:ℝ)^125 ≠ 0) this
      rw [NX] at far
      have n0 : (2^24 - 2^10 : ℤ) ≤ N := by
        have : ((2^24 - 2^10 : ℤ) : ℝ) ≤ N := by push_cast; norm_num at *; linarith
        exact_mod_cast this
      have n1 : N ≤ 2^24 - 1 := by
        have : (N:ℝ) ≤ ((2^24 - 1 : ℤ) : ℝ) := by rw [← NX]; push_cast; norm_num at *; linarith
        exact_mod_cast this
      have t := top_ok (j := (2^24 - 1 - N).toNat) (by omega)
      refine goodAt_sound t fa ?_ ?_
      · have k : ((2^24 - 1 - (2^24 - 1 - N).toNat : ℕ) : ℤ) = N := by omega
        rw [hN, Nat.cast_mul]
        exact congrArg (fun t => t*((2^125 : ℕ) : ℤ)) k.symm
      · have : 0 < (2^24 - 1 - (2^24 - 1 - N).toNat)*2^125 := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
        exact_mod_cast this.ne'
  rcases good_or with g | ⟨g, δ, g36, d1, s0, s1, tolLow, tolHigh, odd⟩
  · exact point g
  by_cases hard : a ∈ hardWords
  · exact point (List.all_eq_true.mp entries_ok a hard)
  rw [ordinary' lo hi hard]
  have G0 : (0:ℝ) < 2^g := by positivity
  have θ0 : 0 < artanh (real a) := Real.artanh_pos ⟨A0, small⟩
  have quarter : a.toNat ≤ 0x3e800000 ↔ real a ≤ 1/4 := by
    constructor <;> intro h
    · exact (Asinh.bounds (u := 1/2^12) (v := 1/4) lo h (by decide)
        (by rw [show value F.n 0x39800000 = 2^137 by decide +kernel]; push_cast; norm_num)
        (by rw [show value F.n 0x3e800000 = 2^147 by decide +kernel]; push_cast; norm_num)).2.2
    · by_contra n
      have := (Asinh.bounds (a := a) (u := 1/4 + 1/2^25) (v := 1 - 1/2^24) (i := 0x3e800001) (j := 0x3f7fffff) (by omega) (by omega)
        (by decide) (by rw [show value F.n 0x3e800001 = 2^147 + 2^124 by decide +kernel]; push_cast; norm_num)
        (by rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)).2.1
      norm_num at *; linarith
  unfold main
  by_cases c : a.toNat ≤ 0x3e800000
  · rw [show BitVec.ule a 0x3e800000#32 = true by rw [BitVec.ule_eq_decide_le, decide_eq_true_eq]; exact c, cond_t]
    have y4 := quarter.mp c
    obtain ⟨o, e⟩ := low_real fa a0 y4
    have tol := tolLow y4
    have δθ : δ ≤ artanh (real a) :=
      le_of_mul_le_mul_right (d1.trans ((by norm_num : (1:ℝ)/2 ≤ 2^24).trans s0)) G0
    refine Acos.sum_far o e θ0 (by linarith) (fun i => ?_)
    have := le_of_mul_le_mul_right (far_all (by omega) s0 s1 d1 odd i) G0
    linarith
  · rw [show BitVec.ule a 0x3e800000#32 = false by rw [BitVec.ule_eq_decide_le, decide_eq_false_iff_not]; exact c, cond_f]
    have y4 : 1/4 ≤ real a := by
      by_contra n
      exact c (quarter.mpr (not_le.mp n).le)
    obtain ⟨g26, tol⟩ := tolHigh y4
    obtain ⟨o, e⟩ := twice_real fa y4 a1
    have θ1 : 1/4 ≤ artanh (real a) := by
      have : (2:ℝ)^g ≤ 2^26 := pow_le_pow_right₀ (by norm_num) g26
      have := mul_le_mul_of_nonneg_left this θ0.le
      linarith
    have θ2 : 2*artanh (real a) ≤ 18 := by
      have q : 0 < 1 - real a := by linarith
      have b : (1 + real a)/(1 - real a) ≤ 2^25 := by rw [div_le_iff₀ q]; norm_num at *; linarith
      have m := Real.log_le_log (by positivity) b
      rw [← double_artanh (by linarith) small, Real.log_pow] at m
      have := Real.log_two_lt_d9
      push_cast at m; linarith
    have g1 : 1 ≤ g := by
      by_contra n
      rw [show g = 0 by omega, pow_zero, mul_one] at s0
      norm_num at s0; linarith
    have split : (2:ℝ)^g = 2*2^(g-1) := by rw [← pow_succ']; exact pow_same (by omega)
    have G1 : (0:ℝ) < 2^(g-1) := by positivity
    have shift : 2*artanh (real a)*2^(g-1) = artanh (real a)*2^g := by rw [split]; ring
    have n := Acos.sum_far o e (by linarith) (by
      rw [sub_add_cancel]; unfold twiceE; norm_num; linarith) (fun i => by
      rw [sub_add_cancel]
      have f := far_all (y := 2*artanh (real a)) (h := g-1) (δ := δ*2^g) (by omega) (by rw [shift]; exact s0)
        (by rw [shift]; exact s1) d1 (by rw [shift]; exact odd) i
      rw [show δ*2^g = 2*δ*2^(g-1) by rw [split]; ring] at f
      exact tol.trans (le_of_mul_le_mul_right f G1))
    have h := half_nearest (by linarith) (θ2.trans (by norm_num)) n
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

/-- `|x| < 2^-12`: the result is `x`. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    Rounds (artanh (real x)) x := by
  have b := (abs_between (x := x) (i := 1) (j := 0x39800000) (by omega) h.le)
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel, show value F.n 1 = 1 by decide +kernel] at b
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) b.1
  have x1 : |real x| ≤ 1/2^12 := b.2.trans (by push_cast; norm_num)
  refine rounds_self (by omega) (by omega) ?_
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  rw [← hX] at x0 x1 ⊢
  have b := abs_le.mp x1
  have s1 : |-X + X^2/2 - X^3/3 + log (1 + X)| ≤ |X|^4/(1-|X|) := by
    have s := Real.abs_log_sub_add_sum_range_le (show |-X| < 1 by rw [abs_neg]; linarith) 3
    rw [abs_neg, sub_neg_eq_add] at s
    refine le_trans (le_of_eq (congrArg abs ?_)) s
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have s2 : |X + X^2/2 + X^3/3 + log (1 - X)| ≤ |X|^4/(1-|X|) := by
    refine le_trans (le_of_eq (congrArg abs ?_)) (Real.abs_log_sub_add_sum_range_le (show |X| < 1 by linarith) 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have r : |X|^4/(1-|X|) ≤ 1001/1000*|X|^4 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1001/1000*(1-|X|) by linarith) (by positivity : 0 ≤ |X|^4)
    linarith
  have s1 := abs_le.mp (s1.trans r)
  have s2 := abs_le.mp (s2.trans r)
  have cube := abs_le.mp (abs_pow X 3).le
  have key : |artanh X - X| ≤ |X|^3/3 + 1001/1000*|X|^4 := by
    have d := double_artanh (x := X) (by linarith) (by linarith)
    rw [Real.log_div (show 0 < 1 + X by linarith).ne' (show 0 < 1 - X by linarith).ne'] at d
    rw [abs_le]
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, cube.1, cube.2]
  refine lt_of_le_of_lt key ?_
  calc |X|^3/3 + 1001/1000*|X|^4 = |X| * (|X|^2/3 + 1001/1000*|X|^3) := by ring
    _ ≤ |X| * ((1/2^12)^2/3 + 1001/1000*(1/2^12)^3) := by gcongr
    _ < |X| * (1/2^25) := mul_lt_mul_of_pos_left (by norm_num) x0
    _ = _ := by ring

end AsIfReal.Atanh

set_option maxRecDepth 10000

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Atanh

/-- **`as_if_atanhf_cr` is correctly rounded** (to nearest, ties to even) inside its domain. A zero gives itself,
with its sign. -/
theorem atanhf_correct {x : BitVec 32} (fx : finite x) (dom : |real x| < 1) :
    (real x = 0 ∧ as_if_atanhf_cr x = x) ∨ Rounds (Real.artanh (real x)) (as_if_atanhf_cr x) := by
  have f := Exp.fields fx
  by_cases z : x.toNat % 2^31 = 0
  · left; refine ⟨?_, AsIf.Atanh.of_tiny (by omega)⟩
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  by_cases tiny : x.toNat % 2^31 < 0x39800000
  · rw [AsIf.Atanh.of_tiny tiny]; exact tiny_rounds z tiny
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  have hi : x.toNat % 2^31 < 0x3f800000 := by
    by_contra n
    have b := (Hypot1.abs_between (x := x) (i := 0x3f800000) (by omega) le_rfl).1
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at b
    push_cast at b; norm_num at b; linarith
  have b := (Hypot1.abs_between (x := x) (i := 0x39800000) (by omega) le_rfl).1
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel] at b
  push_cast at b
  have pos : 0 < |real x| := lt_of_lt_of_le (by positivity) b
  have N := mag_rounds (a := x &&& 0x7fffffff#32) (by omega) (by omega)
  rw [Hyp.mag_real x] at N
  rw [AsIf.Atanh.magnitude (by omega) hi]
  exact Hyp.signed_rounds artanh_odd (Real.artanh_pos ⟨pos, dom⟩) N

/-- The remaining inputs: 1 gives +∞, -1 gives -∞, a number outside [-1, 1] or an infinity gives the quiet NaN, and
a NaN gives a NaN. -/
theorem atanhf_special : as_if_atanhf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    as_if_atanhf_cr 0xbf800000#32 = 0xff800000#32 ∧
    (∀ x : BitVec 32, finite x → 1 < |real x| → as_if_atanhf_cr x = 0x7fc00000#32) ∧
    (∀ x : BitVec 32, x.toNat % 2^31 = 0x7f800000 → as_if_atanhf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_atanhf_cr x).toNat % 2^31 := by
  refine ⟨AsIf.Atanh.of_one.1, AsIf.Atanh.of_one.2, fun x fx h => ?_, fun x h => AsIf.Atanh.of_outside (by omega) (by omega),
    fun x h => ?_⟩
  · refine AsIf.Atanh.of_outside ?_ (by unfold finite at fx; rw [F_sign, F_inf] at fx; omega)
    by_contra n
    have b := (Hypot1.abs_between (x := x) (i := 0) (j := 0x3f800000) (by omega) (by omega)).2
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at b
    push_cast at b; norm_num at b; linarith
  rw [AsIf.Atanh.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
