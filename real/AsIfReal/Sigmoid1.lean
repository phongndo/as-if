import Mathlib.Analysis.SpecialFunctions.Sigmoid
import AsIfReal.Asin
import AsIfReal.Expm1
import AsIf.MathCore.Sigmoid1Table

namespace AsIfReal.Sigmoid1
open AsIf AsIf.Sigmoid1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp2 (entry)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000

/-- Moves casts to the leaves, and evaluates no power. -/
local macro "casts" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Int.cast_natCast, Int.cast_neg] $[$l]?)

theorem cast_unit : (((2^100 : ℕ) : ℤ) : ℝ) = 2^100 := by norm_num

/-! Polynomials with a bound for the error. -/

/-- The polynomial at the distance `y` from the centre. -/
noncomputable def line : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, y => a + y*line l y

/-- `m` describes the number `v` at the distance `y` from the centre. -/
def Is (y : ℝ) (m : Near) (v : ℝ) : Prop := |v*2^100 - line m.p y| ≤ (m.e : ℝ)

theorem hold_eq (m : Near) (f : Near → Bool) : m.hold f = f m := by
  simp only [Near.hold, Cell.forceInts_eq, forceNat_eq]

theorem line_add (x z : List ℤ) (y : ℝ) : line (addP x z) y = line x y + line z y := by
  induction x generalizing z with
  | nil => cases z <;> simp [addP, line]
  | cons a x ih =>
    cases z with
    | nil => simp [addP, line]
    | cons b z => simp only [addP, line, ih]; push_cast; ring

theorem line_scale (c : ℤ) (x : List ℤ) (y : ℝ) : line (scaleP c x) y = c*line x y := by
  induction x with
  | nil => simp [scaleP, line]
  | cons a x ih =>
    unfold scaleP at *
    simp only [List.map_cons, line, ih]; push_cast; ring

theorem line_mul (x z : List ℤ) (y : ℝ) : line (mulP x z) y = line x y*line z y := by
  induction x with
  | nil => simp [mulP, line]
  | cons a x ih => simp only [mulP, line_add, line_scale, line, ih]; push_cast; ring

theorem line_take (l : List ℤ) (n : ℕ) (y : ℝ) : line l y = line (l.take n) y + y^n*line (l.drop n) y := by
  induction l generalizing n with
  | nil => simp [line]
  | cons a l ih =>
    cases n with
    | zero => simp [line]
    | succ n => simp only [List.take_succ_cons, List.drop_succ_cons, line]; rw [ih n]; ring

theorem floor_div {a b : ℕ} (hb : 0 < b) : (a:ℝ)/b ≤ (a/b : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a) hb
  have : a ≤ (a/b+1)*b := by rw [Nat.add_mul]; omega
  exact_mod_cast this

theorem line_norm {R : ℕ} {y : ℝ} (h : |y| ≤ R/2^80) (l : List ℤ) : |line l y| ≤ norm R l := by
  induction l with
  | nil => simp [line, AsIf.Sigmoid1.norm]
  | cons a l ih =>
    have f := floor_div (a := R*norm R l) (b := 2^80) (by decide)
    have c : |(a:ℝ)| = (a.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [line, AsIf.Sigmoid1.norm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, c]
    push_cast at f ⊢
    have : |y| * |line l y| ≤ R/2^80*norm R l := by gcongr
    have e : (R:ℝ)/2^80*norm R l = R*norm R l/2^80 := by ring
    linarith

theorem line_div {c : ℕ} (hc : 0 < c) {y : ℝ} (h : |y| ≤ 1) (l : List ℤ) :
    |line l y/c - line (divP c l) y| ≤ l.length := by
  induction l with
  | nil => simp [line, divP]
  | cons a l ih =>
    unfold divP at *
    simp only [List.map_cons, line, List.length_cons]
    have C : (0:ℝ) < c := by exact_mod_cast hc
    have C' : (0:ℤ) < c := by exact_mod_cast hc
    have r1 : ((a/(c:ℤ) : ℤ) : ℝ) ≤ a/c := by
      rw [le_div_iff₀ C]; exact_mod_cast Int.ediv_mul_le a C'.ne'
    have r2 : (a:ℝ)/c ≤ (a/(c:ℤ) : ℤ) + 1 := by
      rw [div_le_iff₀ C]
      exact_mod_cast (Int.lt_ediv_add_one_mul_self a C').le
    rw [show ((a:ℝ) + y*line l y)/c - ((a/(c:ℤ) : ℤ) + y*line (l.map (· / (c:ℤ))) y) =
      (a/c - (a/(c:ℤ) : ℤ)) + y*(line l y/c - line (l.map (· / (c:ℤ))) y) by ring]
    have : |y*(line l y/c - line (l.map (· / (c:ℤ))) y)| ≤ 1*l.length := by
      rw [abs_mul]; gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr r1)]
    push_cast; linarith

theorem divP_length (c : ℕ) (l : List ℤ) : (divP c l).length = l.length := by simp [divP]

variable {R n : ℕ} {y v w : ℝ} {t u : Near} {f : Near → Bool}

theorem add_is (ht : Is y t v) (hu : Is y u w) (h : t.add u f = true) : ∃ m, Is y m (v + w) ∧ f m = true := by
  rw [Near.add, hold_eq] at h
  refine ⟨_, ?_, h⟩
  unfold Is at *
  rw [line_add, show (v+w)*2^100 - (line t.p y + line u.p y) = (v*2^100 - line t.p y) + (w*2^100 - line u.p y) by ring]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add ht hu)

theorem sub_is (ht : Is y t v) (hu : Is y u w) (h : t.sub u f = true) : ∃ m, Is y m (v - w) ∧ f m = true := by
  rw [Near.sub, hold_eq] at h
  refine ⟨_, ?_, h⟩
  unfold Is at *
  rw [line_add, line_scale, show (v-w)*2^100 - (line t.p y + ((-1:ℤ):ℝ)*line u.p y) =
    (v*2^100 - line t.p y) - (w*2^100 - line u.p y) by push_cast; ring]
  push_cast
  exact (abs_sub _ _).trans (add_le_add ht hu)

theorem const_is (c : ℤ) (y : ℝ) : Is y (const c) ((c:ℝ)/2^100) := by
  unfold Is const
  simp [line]

theorem small_of (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) : |y| ≤ 1/2 := by
  have : (R:ℝ) ≤ 2^79 := by exact_mod_cast hR
  calc |y| ≤ R/2^80 := h
    _ ≤ 2^79/2^80 := by gcongr
    _ = _ := by norm_num

theorem trim_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) {l : List ℤ} {e : ℕ} (hl : |v*2^200 - line l y| ≤ (e:ℝ)*2^100)
    (ok : trim R n l e f = true) : ∃ m, Is y m v ∧ f m = true := by
  rw [trim, hold_eq] at ok
  refine ⟨_, ?_, ok⟩
  have s := small_of h hR
  unfold Is
  dsimp only
  have a := line_div (c := 2^100) (by decide) (s.trans (by norm_num)) (l.take n)
  have b := line_norm h (l.drop n)
  have len : ((l.take n).length : ℝ) ≤ n := by exact_mod_cast List.length_take_le n l
  have f := floor_div (a := norm R (l.drop n)*R^n) (b := 2^(80*n+100)) (Nat.pow_pos (by decide))
  have T := line_take l n y
  have c : |y^n*line (l.drop n) y/2^100| ≤ ((norm R (l.drop n)*R^n/2^(80*n+100) : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ f
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    push_cast
    have P : (0:ℝ) < 2^(80*n+100) := by positivity
    rw [div_le_div_iff₀ (by positivity) P]
    calc |y|^n*|line (l.drop n) y| * 2^(80*n+100) ≤ (R/2^80)^n*norm R (l.drop n)*2^(80*n+100) := by gcongr
      _ = norm R (l.drop n)*R^n*2^100 := by
        rw [div_pow, ← pow_mul, pow_add]; field_simp
  casts at a ⊢
  have d : |(v*2^200 - line l y)/2^100| ≤ (e:ℝ) := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]; exact hl
  rw [show v*2^100 - line (divP (2^100) (l.take n)) y = (v*2^200 - line l y)/2^100 +
    (y^n*line (l.drop n) y/2^100 + (line (l.take n) y/2^100 - line (divP (2^100) (l.take n)) y)) by
      rw [T]; ring]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (y^n*line (l.drop n) y/2^100) (line (l.take n) y/2^100 - line (divP (2^100) (l.take n)) y)
  linarith

/-- A number and its polynomial. -/
theorem is_norm (h : |y| ≤ R/2^80) (ht : Is y t v) : |v*2^100| ≤ (norm R t.p : ℝ) + (t.e : ℝ) := by
  have a := line_norm h t.p
  have b := abs_add_le (v*2^100 - line t.p y) (line t.p y)
  rw [sub_add_cancel] at b
  unfold Is at ht; linarith

theorem mul_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) (hu : Is y u w) (ok : t.mul R n u f = true) :
    ∃ m, Is y m (v*w) ∧ f m = true := by
  rw [Near.mul, Cell.forceInts_eq] at ok
  refine trim_is h hR ?_ ok
  have a := is_norm h ht
  have b := line_norm h u.p
  have d := line_norm h t.p
  have g := floor_div (a := norm R t.p*u.e + norm R u.p*t.e + t.e*u.e) (b := 2^100) (by decide)
  rw [line_mul]
  unfold Is at ht hu
  rw [show v*w*2^200 - line t.p y*line u.p y = (v*2^100 - line t.p y)*line u.p y + (v*2^100)*(w*2^100 - line u.p y) by
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  casts at g ⊢
  rw [div_le_iff₀ (by positivity)] at g
  calc |v*2^100 - line t.p y| * |line u.p y| + |v*2^100| * |w*2^100 - line u.p y| ≤
      t.e*norm R u.p + (norm R t.p + t.e)*u.e := by gcongr
    _ = norm R t.p*u.e + norm R u.p*t.e + t.e*u.e := by ring
    _ ≤ _ := g

theorem divide_is (h : |y| ≤ R/2^80) (b : ℤ) (d : List ℤ) (n : ℕ) (r : List ℤ) {f : List ℤ → ℕ → Bool}
    (ok : divide R b d n r f = true) : ∃ (q : List ℤ) (e : ℕ), |line r y - line q y*(b + y*line d y)| ≤ (e:ℝ) ∧ f q e = true := by
  induction n generalizing r f with
  | zero =>
    rw [divide, forceNat_eq] at ok
    exact ⟨_, _, by simp only [line, zero_mul, _root_.sub_zero]; exact line_norm h r, ok⟩
  | succ n ih =>
    simp only [divide, forceInt_eq, forceNat_eq, Cell.forceInts_eq] at ok
    obtain ⟨q, e, near, ok⟩ := ih _ ok
    refine ⟨_, _, ?_, ok⟩
    rw [line_add, line_scale] at near
    generalize r.headD 0/b = c at *
    have head : line r y = r.headD 0 + y*line r.tail y := by cases r <;> simp [line]
    have g := floor_div (a := R*e) (b := 2^80) (by decide)
    have k : |((r.headD 0 - c*b : ℤ) : ℝ)| = ((r.headD 0 - c*b).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [head]
    simp only [line]
    rw [show (r.headD 0 : ℝ) + y*line r.tail y - (c + y*line q y)*(b + y*line d y) = ((r.headD 0 - c*b : ℤ) : ℝ) +
      y*(line r.tail y + ((-c:ℤ):ℝ)*line d y - line q y*(b + y*line d y)) by push_cast; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, k]
    casts at g ⊢
    have : |y| * |line r.tail y + -(c:ℝ)*line d y - line q y*(b + y*line d y)| ≤ R/2^80*e := by
      push_cast at near; gcongr
    have e : (R:ℝ)/2^80*e = R*e/2^80 := by ring
    linarith

theorem div_is (h : |y| ≤ R/2^80) (ht : Is y t v) (hu : Is y u w) (ok : t.div R n u f = true) :
    0 < w ∧ ∃ m, Is y m (v/w) ∧ f m = true := by
  simp only [Near.div, forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨pos, ok⟩ := ok
  obtain ⟨q, x, near, ok⟩ := divide_is h _ _ _ _ ok
  rw [hold_eq] at ok
  have head : line u.p y = u.p.headD 0 + y*line u.p.tail y := by cases u.p <;> simp [line]
  rw [← head, line_scale, cast_unit] at near
  unfold Is at ht hu
  -- The divisor from below.
  have tail := line_norm h u.p.tail
  have g := floor_div (a := R*norm R u.p.tail) (b := 2^80) (by decide)
  obtain ⟨low, hlow⟩ : ∃ low : ℕ, low = (u.p.headD 0).toNat - (R*norm R u.p.tail/2^80 + 1 + u.e) := ⟨_, rfl⟩
  rw [← hlow] at pos ok
  have lo : (low:ℝ) + ((R*norm R u.p.tail/2^80 : ℕ) + 1 + u.e) ≤ u.p.headD 0 := by
    have : (low:ℤ) + ((R*norm R u.p.tail/2^80 : ℕ) + 1 + u.e) ≤ u.p.headD 0 := by omega
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using (Int.cast_le (R := ℝ)).mpr this
  have s : |y*line u.p.tail y| ≤ (R*norm R u.p.tail/2^80 : ℕ) + 1 := by
    refine le_trans ?_ g
    rw [abs_mul]; casts
    calc |y| * |line u.p.tail y| ≤ R/2^80*norm R u.p.tail := by gcongr
      _ = _ := by ring
  have P : (0:ℝ) < low := by exact_mod_cast pos
  have W : (low:ℝ) ≤ w*2^100 := by
    have := (abs_le.mp s).1
    have := (abs_le.mp hu).1
    rw [head] at this; linarith
  have w0 : 0 < w := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (show (0:ℝ) ≤ 2^100 by positivity)
    linarith
  refine ⟨w0, _, ?_, ok⟩
  unfold Is
  dsimp only
  have nq := line_norm h q
  have f := floor_div (a := t.e*2^100 + x + norm R q*u.e) (b := low) pos
  casts at f ⊢
  have key : |(v/w*2^100 - line q y)*(w*2^100)| ≤ (t.e:ℝ)*2^100 + (x:ℝ) + (norm R q : ℝ)*(u.e:ℝ) := by
    rw [show (v/w*2^100 - line q y)*(w*2^100) = 2^100*(v*2^100 - line t.p y) +
      ((2^100*line t.p y - line q y*line u.p y) - line q y*(w*2^100 - line u.p y)) by field_simp; ring]
    have a := abs_add_le (2^100*(v*2^100 - line t.p y))
      ((2^100*line t.p y - line q y*line u.p y) - line q y*(w*2^100 - line u.p y))
    have b := abs_sub (2^100*line t.p y - line q y*line u.p y) (line q y*(w*2^100 - line u.p y))
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at a
    have c : |line q y*(w*2^100 - line u.p y)| ≤ (norm R q : ℝ)*(u.e:ℝ) := by rw [abs_mul]; gcongr
    have d : (2:ℝ)^100*|v*2^100 - line t.p y| ≤ 2^100*t.e := by gcongr
    linarith
  rw [abs_mul, abs_of_pos (show 0 < w*2^100 by positivity)] at key
  have : |v/w*2^100 - line q y| ≤ ((t.e:ℝ)*2^100 + (x:ℝ) + (norm R q : ℝ)*(u.e:ℝ))/(low:ℝ) := by
    rw [le_div_iff₀ P]
    exact le_trans (by gcongr) key
  linarith

/-! The exponential. -/

/-- `1 + v/i*(1 + v/(i+1)*(...))`. -/
noncomputable def hor (v : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, i => 1 + v*hor v k (i+1)/i

theorem hor_sum (v : ℝ) (k j : ℕ) :
    hor v k (j+1) = ∑ m ∈ Finset.range (k+1), v^m*(j.factorial:ℝ)/((j+m).factorial:ℝ) := by
  induction k generalizing j with
  | zero =>
    have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp [hor, this]
  | succ k ih =>
    have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [Finset.sum_range_succ', hor, ih, Finset.mul_sum, Finset.sum_div, add_comm]
    simp only [pow_zero, one_mul, add_zero, div_self this]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [show j + 1 + m = j + (m+1) by ring, Nat.factorial_succ j]
    push_cast
    field_simp
    ring

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

/-! Series in packed form. -/

/-- Horner's scheme, the last coefficient first. -/
noncomputable def poly (x : ℝ) : List ℤ → ℝ → ℝ
  | [], w => w
  | c::l, w => poly x l (c + x*w)

theorem line_climbL (p cs L : List ℤ) (x : ℝ) : line (climbL p cs L) x = poly (line p x) cs (line L x) := by
  induction cs generalizing L with
  | nil => rfl
  | cons c l ih => rw [climbL, ih, poly, line_add, line_mul]; simp only [line, mul_zero, add_zero]

theorem poly_weigh (x : ℝ) (cs : List ℤ) (m : ℕ) {w W : ℝ} (h : w*2^100 = W*2^(100*m)) :
    poly (x*2^100) (weigh m cs) w*2^100 = poly x cs W*2^(100*(m + cs.length)) := by
  induction cs generalizing m w W with
  | nil => simpa [weigh, poly] using h
  | cons c l ih =>
    rw [weigh, poly, poly, ih (m+1) (W := c + x*W), List.length_cons, show m + 1 + l.length = m + (l.length + 1) by ring]
    rw [show 100*(m+1) = 100*m + 100 by ring, pow_add, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
      add_mul, show x*2^100*w*2^100 = x*2^100*(w*2^100) by ring, h]
    ring

theorem poly_near {v x δ D : ℝ} (hv : |v| ≤ 1/2) (hx : |x| ≤ 1/2) (hδ : |v - x| ≤ δ) (cs : List ℤ)
    (hc : ∀ c ∈ cs, |(c:ℝ)| ≤ D) {w u : ℝ} (hw : |w| ≤ 2*D) (hu : |u| ≤ 2*D) (h : |w - u| ≤ 4*D*δ) :
    |poly v cs w - poly x cs u| ≤ 4*D*δ := by
  induction cs generalizing w u with
  | nil => exact h
  | cons c l ih =>
    have c1 := hc c List.mem_cons_self
    have D0 : 0 ≤ D := (abs_nonneg _).trans c1
    have d0 : 0 ≤ δ := (abs_nonneg _).trans hδ
    have size {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 2*D) : |c + a*b| ≤ 2*D := by
      refine (abs_add_le _ _).trans ?_
      have : |a*b| ≤ 1/2*(2*D) := by rw [abs_mul]; gcongr
      linarith
    refine ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)) (size hv hw) (size hx hu) ?_
    rw [show c + v*w - (c + x*u) = v*(w - u) + (v - x)*u by ring]
    refine (abs_add_le _ _).trans ?_
    have a : |v*(w - u)| ≤ 1/2*(4*D*δ) := by rw [abs_mul]; gcongr
    have b : |(v - x)*u| ≤ δ*(2*D) := by rw [abs_mul]; gcongr
    linarith

theorem line_squeeze {s : ℕ} {y : ℝ} (h : |y*2^s| ≤ 1) (l : List ℤ) (m : ℕ) :
    |line l y/2^m - line (squeeze s m l) (y*2^s)| ≤ l.length := by
  induction l generalizing m with
  | nil => simp [line, squeeze]
  | cons a l ih =>
    simp only [line, squeeze, List.length_cons]
    have C : (0:ℝ) < 2^m := by positivity
    have C' : (0:ℤ) < ((2^m : ℕ) : ℤ) := by positivity
    have cc : (((2^m : ℕ) : ℤ) : ℝ) = 2^m := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have r1 : ((a/((2^m : ℕ) : ℤ) : ℤ) : ℝ) ≤ a/2^m := by
      rw [le_div_iff₀ C, ← cc]; exact_mod_cast Int.ediv_mul_le a C'.ne'
    have r2 : (a:ℝ)/2^m ≤ (a/((2^m : ℕ) : ℤ) : ℤ) + 1 := by
      rw [div_le_iff₀ C, ← cc]
      exact_mod_cast (Int.lt_ediv_add_one_mul_self a C').le
    generalize a/((2^m : ℕ) : ℤ) = q at *
    rw [show ((a:ℝ) + y*line l y)/2^m - (q + y*2^s*line (squeeze s (m+s) l) (y*2^s)) =
      (a/2^m - q) + y*2^s*(line l y/2^(m+s) - line (squeeze s (m+s) l) (y*2^s)) by rw [pow_add]; field_simp; ring]
    have : |y*2^s*(line l y/2^(m+s) - line (squeeze s (m+s) l) (y*2^s))| ≤ 1*l.length := by
      rw [abs_mul]; gcongr; exact ih (m+s)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr r1)]
    push_cast; linarith

theorem line_stretch (s : ℕ) (y : ℝ) (l : List ℤ) (m : ℕ) : line (stretch s m l) y = 2^m*line l (y*2^s) := by
  induction l generalizing m with
  | nil => simp [line, stretch]
  | cons a l ih =>
    simp only [line, stretch]
    rw [ih, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add]; ring

theorem line_firsts (n : ℕ) (l : List ℤ) (x : ℝ) : line l x = line (firsts n l) x + x^n*line (l.drop n) x := by
  induction n generalizing l with
  | zero => simp [firsts, line]
  | succ n ih =>
    cases l with
    | nil =>
      have := ih []
      simp only [firsts, line, List.headD_nil, List.tail_nil, List.drop_nil, mul_zero, add_zero, Int.cast_zero, zero_add] at this ⊢
      rw [← this, mul_zero]
    | cons a l => simp only [firsts, line, List.headD_cons, List.tail_cons, List.drop_succ_cons]; rw [ih l]; ring

theorem firsts_length (n : ℕ) (l : List ℤ) : (firsts n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp [firsts, ih]

theorem line_under {x : ℝ} (h : |x| ≤ 1) {l u : List ℤ} (hu : Under l u) : |line l x| ≤ (mass u : ℝ) := by
  induction l generalizing u with
  | nil => simpa [line] using (Int.cast_le (R := ℝ)).mpr (under_pos hu)
  | cons a l ih =>
    cases u with
    | nil => exact hu.elim
    | cons b u =>
      have i := ih hu.2
      have a1 : |(a:ℝ)| ≤ b := by
        have : ((a.natAbs : ℤ) : ℝ) ≤ b := Int.cast_le.mpr hu.1
        rwa [Int.natCast_natAbs, Int.cast_abs] at this
      rw [mass_cons, Int.cast_add]
      refine (abs_add_le _ _).trans ?_
      have : |x*line l x| ≤ 1*(mass u : ℝ) := by rw [abs_mul]; gcongr
      linarith

/-- **A series in packed form.** -/
theorem packed_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) {cs : List ℤ} {D : ℕ}
    (ok : packed R n t cs D f = true) : ∃ m, Is y m (poly v cs 0/D) ∧ f m = true := by
  obtain ⟨s, p, L, K, sR, D0, all, hp, fit, hL, under, ok⟩ := packed_sound (hR.trans (by norm_num)) ok
  refine ⟨_, ?_, ok⟩
  have D1 : (0:ℝ) < D := by exact_mod_cast D0
  -- The scaled distance.
  obtain ⟨x, hx⟩ : ∃ x, x = y*2^s := ⟨_, rfl⟩
  have x1 : |y*2^s| ≤ 1 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^s by positivity)]
    have : (R:ℝ)*2^s ≤ 2^80 := by exact_mod_cast sR
    calc |y| *2^s ≤ R/2^80*2^s := by gcongr
      _ = R*2^s/2^80 := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact this
  -- The argument.
  have sq := line_squeeze x1 t.p 0
  rw [← hx] at x1
  rw [← hp, ← hx, pow_zero, div_one] at sq
  have big := line_under x1 (under_sizes p)
  have fit : (mass (sizes p) : ℝ) + ((t.e:ℝ) + (t.p.length:ℝ)) ≤ 2^99 := by
    have := (Int.cast_le (R := ℝ)).mpr fit
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  unfold Is at ht
  have arg : |v*2^100 - line p x| ≤ (t.e:ℝ) + (t.p.length:ℝ) := by
    have := abs_sub_le (v*2^100) (line t.p y) (line p x)
    linarith
  have P : (0:ℝ) < 2^100 := by positivity
  have hv : |v| ≤ 1/2 := by
    have := abs_add_le (v*2^100 - line p x) (line p x)
    rw [sub_add_cancel, abs_mul, abs_of_pos P] at this
    refine le_of_mul_le_mul_right (this.trans ?_) P
    rw [show (1/2:ℝ)*2^100 = 2^99 by norm_num]; linarith
  have hx' : |line p x/2^100| ≤ 1/2 := by
    rw [abs_div, abs_of_pos P, div_le_iff₀ P, show (1/2:ℝ)*2^100 = 2^99 by norm_num]
    have : (0:ℝ) ≤ (t.e:ℝ) + (t.p.length:ℝ) := by positivity
    linarith
  have hδ : |v - line p x/2^100| ≤ ((t.e:ℝ) + (t.p.length:ℝ))/2^100 := by
    rw [show v - line p x/2^100 = (v*2^100 - line p x)/2^100 by field_simp, abs_div, abs_of_pos P]; gcongr
  have near := poly_near (D := D) hv hx' hδ cs (fun c hc => by
    have := all c hc
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast this) (w := 0) (u := 0)
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) (by rw [_root_.sub_zero, abs_zero]; positivity)
  -- Horner's scheme in integers.
  have whole := poly_weigh (line p x/2^100) cs 0 (w := 0) (W := 0) (by ring)
  rw [div_mul_cancel₀ _ P.ne', zero_add] at whole
  have climb := line_climbL p (weigh 0 cs) [] x
  rw [← hL, show line [] x = 0 from rfl] at climb
  rw [← climb] at whole
  -- What is left out.
  have split := line_firsts n L x
  have rest := line_under x1 under
  obtain ⟨S, hS⟩ : ∃ S, S = (mass K).toNat := ⟨_, rfl⟩
  have mS : (mass K : ℝ) = S := by
    have : mass K = (S : ℤ) := by have := under_pos under; omega
    rw [this, Int.cast_natCast]
  obtain ⟨E, hE⟩ : ∃ E, E = D*2^(100*cs.length) := ⟨_, rfl⟩
  have E1 : (E:ℝ) = D*2^(100*cs.length) := by rw [hE]; push_cast; ring
  have E0 : 0 < E := by rw [hE]; positivity
  have E2 : (0:ℝ) < E := by exact_mod_cast E0
  rw [← hS, ← hE]
  have fl := floor_div (a := S*2^200) (b := E) E0
  have q := line_div E0 x1 (scaleP ((2^200 : ℕ) : ℤ) (firsts n L))
  rw [line_scale, show (scaleP ((2^200 : ℕ) : ℤ) (firsts n L)).length = n by simp [scaleP, firsts_length], Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat] at q
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at fl
  have drop : |x^n*line (L.drop n) x*2^200/E| ≤ (S:ℝ)*2^200/E := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos E2, abs_of_pos (show (0:ℝ) < 2^200 by positivity), abs_pow]
    have : |x|^n ≤ 1 := pow_le_one₀ (abs_nonneg _) x1
    rw [mS] at rest
    calc |x|^n * |line (L.drop n) x| * 2^200/E ≤ 1*S*2^200/E := by gcongr
      _ = _ := by ring
  have scaled : line L x*2^200/E = poly (line p x/2^100) cs 0/D*2^100 := by
    rw [show (2:ℝ)^200 = 2^100*2^100 by norm_num, ← mul_assoc, whole, E1]; field_simp
  have near : |poly v cs 0/D*2^100 - line L x*2^200/E| ≤ 4*((t.e:ℝ) + (t.p.length:ℝ)) := by
    rw [scaled, show poly v cs 0/D*2^100 - poly (line p x/2^100) cs 0/D*2^100 =
      (poly v cs 0 - poly (line p x/2^100) cs 0)*(2^100/D) by ring, abs_mul, abs_of_pos (show (0:ℝ) < 2^100/D by positivity)]
    calc _ ≤ 4*D*(((t.e:ℝ) + (t.p.length:ℝ))/2^100)*(2^100/D) := by gcongr
      _ = _ := by field_simp
  unfold Is
  dsimp only
  rw [line_stretch, pow_zero, one_mul, ← hx]
  rw [split] at near
  generalize line (divP E (scaleP ((2^200 : ℕ) : ℤ) (firsts n L))) x = Z at *
  obtain ⟨F, hF⟩ : ∃ F, F = S*2^200/E := ⟨_, rfl⟩
  rw [← hF] at fl ⊢
  rw [show poly v cs 0/D*2^100 - Z = (poly v cs 0/D*2^100 - (line (firsts n L) x + x^n*line (L.drop n) x)*2^200/E) +
    (x^n*line (L.drop n) x*2^200/E + (2^200*line (firsts n L) x/E - Z)) by ring]
  have a := abs_add_le (poly v cs 0/D*2^100 - (line (firsts n L) x + x^n*line (L.drop n) x)*2^200/E)
    (x^n*line (L.drop n) x*2^200/E + (2^200*line (firsts n L) x/E - Z))
  have b := abs_add_le (x^n*line (L.drop n) x*2^200/E) (2^200*line (firsts n L) x/E - Z)
  push_cast
  linarith

theorem rise_eq (j k : ℕ) : rise (j+1) k*j.factorial = (j+k).factorial := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise, ← Nat.add_assoc, Nat.factorial_succ, ← ih]; ring

theorem poly_rises (v : ℝ) (j k c : ℕ) (w : ℝ) : poly v (rises (j+1) k c) w =
    c*(∑ m ∈ Finset.range (k+1), v^m*((j+k).factorial:ℝ)/((j+m).factorial:ℝ)) + v^(k+1)*w := by
  induction k generalizing c w with
  | zero =>
    have : ((j.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp [rises, poly, this]
  | succ k ih =>
    have f0 : (((j+(k+1)).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [rises, poly, ih, Finset.sum_range_succ _ (k+1), mul_div_assoc, div_self f0, mul_one]
    have e : ((c*(j+1+k) : ℕ) : ℝ)*(∑ m ∈ Finset.range (k+1), v^m*((j+k).factorial:ℝ)/((j+m).factorial:ℝ)) =
        c*(∑ m ∈ Finset.range (k+1), v^m*((j+(k+1)).factorial:ℝ)/((j+m).factorial:ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show j + (k+1) = (j+k) + 1 by ring, Nat.factorial_succ]
      push_cast; ring
    rw [e, Int.cast_natCast]; ring

theorem horner_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) (k i : ℕ) (hi : 0 < i)
    (ok : horner R n t k i f = true) : ∃ m, Is y m (hor v k i) ∧ f m = true := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨m, hm, ok⟩ := packed_is h hR ht ok
  refine ⟨m, ?_, ok⟩
  have F0 : ((j.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have r : (rise (j+1) k : ℝ)*(j.factorial : ℕ) = ((j+k).factorial : ℕ) := by exact_mod_cast rise_eq j k
  have r0 : (rise (j+1) k : ℝ) ≠ 0 := by
    intro z; rw [z, zero_mul] at r
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j+k))) r.symm
  convert hm using 1
  rw [poly_rises, hor_sum, mul_zero, add_zero, Nat.cast_one, one_mul, eq_div_iff r0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← r]; ring

theorem ln2N_near : |log 2*2^100 - ln2N| ≤ 2 := by
  have h := ln2_near
  unfold ln2 at h
  rw [show log 2*2^100 - (ln2N:ℝ) = (log 2 - 878668439483319573618263538048/2^100)*2^100 by
    unfold ln2N; push_cast; ring, abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num)

theorem exp_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) {d : ℕ} {f : Near → ℤ → Bool}
    (ok : t.exp R n d f = true) : ∃ m k, Is y m (exp v/2^k) ∧ f m k = true := by
  simp only [Near.exp, forceInt_eq, hold_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  generalize (128*t.p.headD 0 + (ln2N:ℤ))/((2*ln2N : ℕ) : ℤ) = j at ok
  obtain ⟨V, hV⟩ : ∃ V, V = v - j*log 2/64 := ⟨_, rfl⟩
  -- The reduced argument.
  have red : Is y ⟨addP t.p [-(j*ln2N/64)], t.e + j.natAbs/32 + 2⟩ V := by
    unfold Is at *
    dsimp only
    rw [line_add]
    simp only [line, mul_zero, add_zero]
    have a := ln2N_near
    have g := floor_div (a := j.natAbs) (b := 32) (by decide)
    have c : |(j:ℝ)| = (j.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    have r1 : ((j*ln2N/64 : ℤ) : ℝ) ≤ j*ln2N/64 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Int.ediv_mul_le (j*ln2N) (by decide : (64:ℤ) ≠ 0)
    have r2 : (j*ln2N/64 : ℝ) ≤ (j*ln2N/64 : ℤ) + 1 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (Int.lt_ediv_add_one_mul_self (j*ln2N) (by decide : (0:ℤ) < 64)).le
    have b : |(j:ℝ)*(log 2*2^100 - ln2N)/64| ≤ (j.natAbs:ℝ)/32 := by
      rw [abs_div, abs_mul, c, abs_of_pos (show (0:ℝ) < 64 by norm_num)]
      calc (j.natAbs:ℝ)*|log 2*2^100 - ln2N| /64 ≤ j.natAbs*2/64 := by gcongr
        _ = _ := by ring
    have ht := abs_le.mp ht
    have b := abs_le.mp b
    push_cast at g ⊢
    rw [hV, abs_le]
    constructor <;> linarith
  generalize addP t.p [-(j*ln2N/64)] = p at *
  generalize t.e + j.natAbs/32 + 2 = e at *
  obtain ⟨small, ok⟩ := ok
  have size := is_norm h red
  dsimp only at size
  obtain ⟨s, hs⟩ : ∃ s, s = norm R p + e := ⟨_, rfl⟩
  rw [← hs] at small ok
  have size : |V| ≤ s/2^100 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at size
    rw [le_div_iff₀ (by positivity), hs]; push_cast; exact size
  have V1 : |V| ≤ 1 := by
    refine size.trans ?_
    rw [div_le_one (by positivity)]; exact_mod_cast small
  obtain ⟨w, hw, ok⟩ := horner_is h hR red d 1 (by decide) ok
  refine ⟨_, _, ?_, ok⟩
  -- The series.
  have series := exp_bound V1 (Nat.succ_pos d)
  rw [hor_sum V d 0] at hw
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at hw
  have rem : |V|^(d+1)*(((d+1).succ : ℕ)/(((d+1).factorial : ℕ)*((d+1 : ℕ) : ℝ))) ≤
      (s^(d+1)*2/(2^(100*d)*fact (d+1)) : ℕ)/2^100 + 1/2^100 := by
    have g := floor_div (a := s^(d+1)*2) (b := 2^(100*d)*fact (d+1))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by rw [fact_eq]; exact Nat.factorial_pos _))
    rw [fact_eq] at g ⊢
    have F0 : (0:ℝ) < (d+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have D0 : (0:ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
    have two : (((d+1).succ : ℕ) : ℝ)/(((d+1).factorial : ℕ)*((d+1 : ℕ) : ℝ)) ≤ 2/((d+1).factorial : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) F0]
      have : (((d+1).succ : ℕ) : ℝ) ≤ 2*((d+1 : ℕ) : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ d by positivity]
      calc _ ≤ 2*((d+1 : ℕ) : ℝ)*((d+1).factorial : ℕ) := by gcongr
        _ = _ := by ring
    calc _ ≤ ((s:ℝ)/2^100)^(d+1)*((2:ℝ)/((d+1).factorial : ℕ)) := by gcongr
      _ = ((s^(d+1)*2 : ℕ) : ℝ)/((2^(100*d)*(d+1).factorial : ℕ) : ℝ)/2^100 := by
        push_cast
        rw [div_pow, ← pow_mul, show 100*(d+1) = 100*d+100 by ring, pow_add (2:ℝ)]
        field_simp
      _ ≤ ((s^(d+1)*2/(2^(100*d)*(d+1).factorial) : ℕ) + 1)/2^100 := by gcongr
      _ = _ := by ring
  have near : |exp V*2^100 - line w.p y| ≤ ((w.e + s^(d+1)*2/(2^(100*d)*fact (d+1)) + 1 : ℕ) : ℝ) := by
    unfold Is at hw
    have a := series.trans rem
    generalize ∑ m ∈ Finset.range (d+1), V^m/(m.factorial:ℝ) = S at *
    have b : |(exp V - S)*2^100| ≤ ((s^(d+1)*2/(2^(100*d)*fact (d+1)) : ℕ) : ℝ) + 1 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
      refine (mul_le_mul_of_nonneg_right a (by positivity)).trans (le_of_eq ?_)
      ring
    have hw := abs_le.mp hw
    have b := abs_le.mp b
    push_cast at b ⊢
    rw [abs_le]; constructor <;> linarith
  generalize w.e + s^(d+1)*2/(2^(100*d)*fact (d+1)) + 1 = E at *
  -- The table.
  have j64 : (j%64).toNat < 64 := by omega
  have T := entry_near j64
  have split : exp v/2^(j/64) = exp V*2^(((j%64).toNat : ℝ)/64) := by
    have e1 : v = V + (j%64).toNat/64*log 2 + (j/64 : ℤ)*log 2 := by
      have : (j:ℝ) = 64*((j/64 : ℤ):ℝ) + ((j%64).toNat:ℝ) := by
        exact_mod_cast (by omega : j = 64*(j/64) + ((j%64).toNat : ℤ))
      rw [hV, this]; ring
    have e2 : exp ((j/64 : ℤ)*log 2) = 2^(j/64) := by
      rw [mul_comm, exp_mul, exp_log (by norm_num), rpow_intCast]
    have e3 : exp (((j%64).toNat:ℝ)/64*log 2) = 2^(((j%64).toNat : ℝ)/64) := by
      rw [rpow_def_of_pos (by norm_num), mul_comm]
    rw [e1, exp_add, exp_add, e2, e3]
    field_simp
  rw [split]
  generalize (2:ℝ)^(((j%64).toNat : ℝ)/64) = A at *
  generalize entry (j%64).toNat = N at *
  have wn := line_norm h w.p
  have q := line_div (c := 2^100) (by decide) ((small_of h hR).trans (by norm_num)) (scaleP N w.p)
  rw [line_scale, show (scaleP N w.p).length = w.p.length by simp [scaleP]] at q
  have g1 := floor_div (a := E*N) (b := 2^100) (by decide)
  have g2 := floor_div (a := norm R w.p + E) (b := 2^100) (by decide)
  unfold Is
  dsimp only
  have b : |(exp V*2^100 - line w.p y)*(N/2^100)| ≤ (E:ℝ)*((N:ℝ)/2^100) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ N/2^100 by positivity)]; gcongr
  have t1 : |exp V*2^100| ≤ (norm R w.p : ℝ) + (E:ℝ) := by
    have := abs_add_le (exp V*2^100 - line w.p y) (line w.p y)
    rw [sub_add_cancel] at this; linarith
  have c : |exp V*2^100*(A - N/2^100)| ≤ ((norm R w.p : ℝ) + (E:ℝ))*(1/2^100) := by
    rw [abs_mul]; gcongr
  have b := abs_le.mp b
  have c := abs_le.mp c
  have q := abs_le.mp q
  push_cast at *
  rw [abs_le]
  constructor <;> linarith

/-! Cells. -/

/-- The maker describes `F` at every real number that satisfies `D`. -/
def Makes (mk : Make) (D : ℝ → Prop) (F : ℝ → ℝ) : Prop := ∀ (R : ℕ) (z : ℤ) (f : Near → ℤ → Bool), R ≤ 2^79 →
  mk R z f = true → ∀ y : ℝ, |y| ≤ R/2^80 → D (z/2^80 + y) →
    ∃ m k, Is y m (F (z/2^80 + y)/2^k) ∧ f m k = true

/-- The argument itself. -/
theorem argument_is (z : ℤ) (y : ℝ) : Is y ⟨[z*((2^20 : ℕ) : ℤ), ((2^100 : ℕ) : ℤ)], 0⟩ (z/2^80 + y) := by
  unfold Is
  simp only [line]
  have e : ((z:ℝ)/2^80 + y)*2^100 - (((z*((2^20 : ℕ) : ℤ) : ℤ) : ℝ) + y*((((2^100 : ℕ) : ℤ) : ℝ) + y*0)) = 0 := by
    push_cast; ring
  rw [e]; simp

theorem eval_lift (l : List ℤ) (m : ℕ) (hm : l.length ≤ m) (Y : ℤ) :
    ((Poly.eval (lift m l) Y : ℤ) : ℝ) = 2^(80*m)*line l (Y/2^80) := by
  induction l generalizing m with
  | nil => simp [lift, Poly.eval, line]
  | cons a l ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      simp only [lift, Poly.eval, line, Nat.add_sub_cancel]
      push_cast
      rw [ih m (by simpa using hm), show 80*(m+1) = 80*m+80 by ring, pow_add]
      field_simp

/-- The midpoints of binade `w - 100 + k`, relative to `2^k` and in units of `2^-100`. -/
theorem cut_unit (n w : ℕ) (k z : ℤ) {t : ℕ} (ht : (t:ℤ) ≤ expo n w k) :
    (2:ℝ)^((w:ℤ) - 100 + k)*(z*half ((w:ℤ) - 100 + k))*2^100/2^k*2^(80*n) = z*2^(expo n w k).toNat := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  have e : (2:ℝ)^(expo n w k).toNat = (2:ℝ)^(expo n w k) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [e]
  unfold half
  have g : (w:ℤ) - 100 + k + ((AsIf.Exp.gapOf ((w:ℤ) - 100 + k) : ℤ) - 548) + 100 - k + 80*n = expo n w k := by
    unfold AsIf.Exp.gapOf expo; omega
  rw [← g, zpow_add₀ two _ (80*(n:ℤ)), zpow_sub₀ two _ k, zpow_add₀ two _ 100, zpow_add₀ two ((w:ℤ) - 100 + k)]
  rw [show (2:ℝ)^(80*(n:ℤ)) = 2^(80*n) by rw [← zpow_natCast]; congr 1,
    show (2:ℝ)^(100:ℤ) = 2^100 by norm_cast]
  ring

/-- One binade: the separation from a midpoint in it. -/
theorem apart {r : Span} {clear : Cell.Cell → Bool} (sound : Clear r clear) {c a b s k : ℤ} {m : Near} {U w : ℕ}
    (len : m.p.length ≤ r.n) (n0 : 0 < r.n)
    (h : r.at clear ((2*c+1)*r.H) a b (lift r.n m.p) ((m.e+1)*2^(80*r.n) + U*r.rel*2^(80*(r.n-1))) k w = true)
    (a0 : r.lo ≤ a) (a1 : a ≤ s) (b1 : s < b) (soft : (s - r.lo).toNat ∉ r.skip) {T y : ℝ}
    (hy : y = ((r.step*s - (2*c+1)*r.H : ℤ) : ℝ)/2^80) (hT : |T - line m.p y| ≤ (m.e:ℝ)) {z : ℤ} (hz : z % 2 = 1) :
    (U:ℝ)*((r.rel:ℝ)/2^80) < |T - (2:ℝ)^((w:ℤ) - 100 + k)*(z*half ((w:ℤ) - 100 + k))*2^100/2^k| := by
  obtain ⟨ht, key⟩ := Span.at_sound sound h a0 a1 b1 soft
  have key := key z hz
  have key : ((((m.e+1)*2^(80*r.n) + U*r.rel*2^(80*(r.n-1)) : ℕ) : ℤ) : ℝ) ≤
      ((|(Poly.eval (lift r.n m.p) (r.step*s - (2*c+1)*r.H) - z*2^(expo r.n w k).toNat)| : ℤ) : ℝ) := by
    apply Int.cast_le.mpr
    rw [Int.abs_eq_natAbs]; exact_mod_cast key
  rw [Int.cast_abs, Int.cast_sub, eval_lift _ _ len, ← hy] at key
  have cu := cut_unit r.n w k z ht
  push_cast at key
  rw [← cu] at key
  generalize (2:ℝ)^((w:ℤ) - 100 + k)*(z*half ((w:ℤ) - 100 + k))*2^100/2^k = C at *
  have N : (0:ℝ) < 2^(80*r.n) := by positivity
  have e : (2:ℝ)^(80*r.n) = 2^(80*(r.n-1))*2^80 := by rw [← pow_add]; congr 1; omega
  rw [show (2:ℝ)^(80*r.n)*line m.p y - C*2^(80*r.n) = (line m.p y - C)*2^(80*r.n) by ring, abs_mul, abs_of_pos N] at key
  have key : (m.e:ℝ) + 1 + U*(r.rel/2^80) ≤ |line m.p y - C| := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) key) N
    rw [add_mul, e]; field_simp
  have t := abs_sub_le (line m.p y) T C
  rw [abs_sub_comm (line m.p y) T] at t
  linarith

/-- The polynomial on the whole cell. -/
theorem range_is {R : ℕ} {y v : ℝ} {m : Near} (h : |y| ≤ R/2^80) (hm : Is y m v) {s L U : ℕ}
    (hs : s = R*norm R m.p.tail/2^80 + 1 + m.e) (hL : L = (m.p.headD 0).toNat - s) (hU : U = (m.p.headD 0).toNat + s)
    (L0 : 0 < L) : (L:ℝ) ≤ v*2^100 ∧ v*2^100 ≤ U := by
  have head : line m.p y = m.p.headD 0 + y*line m.p.tail y := by cases m.p <;> simp [line]
  have g := floor_div (a := R*norm R m.p.tail) (b := 2^80) (by decide)
  have a : |y*line m.p.tail y| ≤ (R*norm R m.p.tail/2^80 : ℕ) + 1 := by
    refine le_trans ?_ g
    rw [abs_mul]; push_cast
    calc |y| * |line m.p.tail y| ≤ R/2^80*norm R m.p.tail := by gcongr; exact line_norm h _
      _ = _ := by ring
  unfold Is at hm
  rw [head] at hm
  have hm := abs_le.mp hm
  have a := abs_le.mp a
  have e1 : (L:ℤ) + s = m.p.headD 0 := by omega
  have e2 : (U:ℤ) = m.p.headD 0 + s := by omega
  have e1 : (L:ℝ) + s = m.p.headD 0 := by exact_mod_cast e1
  have e2 : (U:ℝ) = m.p.headD 0 + s := by exact_mod_cast e2
  have hs : (s:ℝ) = (R*norm R m.p.tail/2^80 : ℕ) + 1 + m.e := by exact_mod_cast hs
  constructor <;> linarith

/-- **An input that the sweep of a span does not skip is far from every midpoint.** -/
theorem span_far {mk : Make} {D : ℝ → Prop} {F : ℝ → ℝ} (M : Makes mk D F) {r : Span} (ok : r.sound = true)
    (h : r.part mk 0 r.count = true) {s : ℤ} (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip)
    {X : ℝ} (hX : X*2^r.g = s) (dom : D X) : 0 < F X ∧ ∀ i, r.rel/2^80*F X < |F X - cut i| := by
  obtain ⟨c, clear, c1, c2, a1, b1, sound, t⟩ := Span.clear ok h lo hi
  simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨-, H0⟩, g80⟩, small⟩, n0⟩ := ok.1
  have H79 := ok.2
  -- The distance from the centre.
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((r.step*s - (2*c+1)*r.H : ℤ) : ℝ)/2^80 := ⟨_, rfl⟩
  have near : |y| ≤ r.H/2^80 := by
    have a : |(r.step*s - (2*c+1)*r.H : ℤ)| ≤ r.H := by
      have e1 : 2*c*r.H = (2*c+1)*r.H - r.H := by ring
      have e2 : 2*(c+1)*r.H = (2*c+1)*r.H + r.H := by ring
      rw [abs_le]; constructor <;> linarith
    have a : |((r.step*s - (2*c+1)*r.H : ℤ) : ℝ)| ≤ r.H := by exact_mod_cast a
    rw [hy, abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]; gcongr
  have whole : (((2*c+1)*r.H : ℤ) : ℝ)/2^80 + y = X := by
    have e : (r.step:ℝ)*2^r.g = 2^80 := by
      unfold Span.step; push_cast; rw [← pow_add]; congr 1; omega
    have G : (0:ℝ) < 2^r.g := by positivity
    rw [hy, ← add_div, div_eq_iff (by positivity)]
    push_cast
    rw [← hX]
    calc _ = X*(r.step*2^r.g) := by ring
      _ = _ := by rw [e]
  obtain ⟨m, k, hm, body⟩ := M _ _ _ H79 t y near (by rwa [whole])
  rw [whole] at hm
  simp only [Span.body, forceInt_eq, forceNat_eq, Cell.forceInts_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at body
  obtain ⟨len, ⟨lv, uv⟩, sides⟩ := body
  obtain ⟨S, hS⟩ : ∃ S, S = r.H*norm r.H m.p.tail/2^80 + 1 + m.e := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (m.p.headD 0).toNat - S := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (m.p.headD 0).toNat + S := ⟨_, rfl⟩
  rw [← hS, ← hU, ← hL] at sides
  rw [← hS, ← hL] at lv uv
  rw [← hU] at uv
  generalize level L 110 = v at *
  have L0 : 0 < L := by
    have : 0 < (2^26-1)*2^v := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  obtain ⟨r1, r2⟩ := range_is near hm hS hL hU L0
  have P : (0:ℝ) < 2^k := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = F X/2^k*2^100 := ⟨_, rfl⟩
  have FT : F X = T*2^k/2^100 := by rw [hT]; field_simp
  unfold Is at hm
  rw [← hT] at hm r1 r2
  have T0 : 0 < T := lt_of_lt_of_le (by exact_mod_cast L0) r1
  have rel : (r.rel:ℝ)/2^80 ≤ 1/2^27 := by
    have : (r.rel:ℝ) ≤ 2^53 := by exact_mod_cast small
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (r.rel:ℝ)*2^27 ≤ 2^53*2^27 := by gcongr
      _ = _ := by norm_num
  have rel0 : (0:ℝ) ≤ (r.rel:ℝ)/2^80 := by positivity
  have V0 : (0:ℝ) < 2^v := by positivity
  have t1 : (1 - 1/2^26)*(2:ℝ)^v ≤ T := by
    have : (((2^26-1)*2^v : ℕ) : ℝ) ≤ ((2^26*L : ℕ) : ℝ) := by exact_mod_cast lv
    push_cast at this
    norm_num at this ⊢; linarith
  have t2 : T ≤ (1 + 1/2^26)*(4*(2:ℝ)^v) := by
    have : ((2^26*U : ℕ) : ℝ) ≤ (((2^26+1)*2^(v+2) : ℕ) : ℝ) := by exact_mod_cast uv
    push_cast at this
    rw [pow_add] at this
    norm_num at this ⊢; linarith
  refine ⟨by rw [FT]; positivity, fun i => ?_⟩
  -- Everything relative to `2^k`.
  suffices H : r.rel/2^80*T < |T - cut i*2^100/2^k| by
    have e : F X - cut i = (T - cut i*2^100/2^k)*(2^k/2^100) := by rw [FT]; field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^k/2^100 by positivity), FT,
      show r.rel/2^80*(T*2^k/2^100) = r.rel/2^80*T*(2^k/2^100) by ring]
    exact mul_lt_mul_of_pos_right H (by positivity)
  have hit {w : ℕ} {z : ℤ} (hz : z % 2 = 1) (e : cut i = 2^((w:ℤ) - 100 + k)*(z*half ((w:ℤ) - 100 + k)))
      (h : r.at clear ((2*c+1)*r.H) (r.first c) (r.last c) (lift r.n m.p)
        ((m.e+1)*2^(80*r.n) + U*r.rel*2^(80*(r.n-1))) k w = true) : r.rel/2^80*T < |T - cut i*2^100/2^k| := by
    have := apart sound len n0 h (Int.le_max_left _ _) a1 b1 soft hy hm hz
    rw [e]
    refine lt_of_le_of_lt ?_ this
    rw [mul_comm]; gcongr
  have pw (w : ℕ) : (2:ℝ)^((w:ℤ) - 100 + k)*2^100/2^k = 2^w := by
    rw [show (w:ℤ) - 100 + k = (w:ℤ) + (k - (100:ℕ)) by push_cast; ring, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_natCast]
    field_simp
  have small : r.rel/2^80*T ≤ 1/2^27*T := by gcongr
  have up {q : ℝ} {w : ℕ} (h : 2^((w:ℤ) - 100 + k)*q ≤ cut i) : 2^w*q ≤ cut i*2^100/2^k := by
    rw [← pw w]
    calc _ = 2^((w:ℤ) - 100 + k)*q*(2^100/2^k) := by ring
      _ ≤ cut i*(2^100/2^k) := by gcongr
      _ = _ := by ring
  have dn {q : ℝ} {w : ℕ} (h : cut i ≤ 2^((w:ℤ) - 100 + k)*q) : cut i*2^100/2^k ≤ 2^w*q := by
    rw [← pw w]
    calc _ = cut i*(2^100/2^k) := by ring
      _ ≤ 2^((w:ℤ) - 100 + k)*q*(2^100/2^k) := by gcongr
      _ = _ := by ring
  rcases cut_shape ((v:ℤ) - 100 + k) i with ⟨z, hz, -, e⟩ | low | high
  · exact hit hz e sides.1
  · have low := dn low
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at t1 t2 low small ⊢; linarith
  · have high := up high
    rcases sides.2 with one | two
    · have t3 : T ≤ (1 + 1/2^26)*(2*(2:ℝ)^v) := by
        have : ((2^26*U : ℕ) : ℝ) ≤ (((2^26+1)*2^(v+1) : ℕ) : ℝ) := by exact_mod_cast one
        push_cast at this
        rw [pow_add] at this
        norm_num at this ⊢; linarith
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      norm_num at t1 t3 high small ⊢; linarith
    · rcases cut_shape (((v+1 : ℕ):ℤ) - 100 + k) i with ⟨z, hz, -, e⟩ | low | high2
      · exact hit hz e two
      · have low := dn low
        rw [pow_succ (2:ℝ) v] at low
        have t := high.trans low
        have e : (2:ℝ)^v*(2*(1 + 1/2^24)) = 2^v*2*(1 - 1/2^25) + 2^v*(3/2^24) := by ring
        rw [e] at t
        have : 0 < (2:ℝ)^v*(3/2^24) := by positivity
        linarith
      · have high2 := up high2
        rw [pow_succ (2:ℝ) v] at high2
        refine lt_of_lt_of_le ?_ (neg_le_abs _)
        norm_num at t1 t2 high2 small ⊢; linarith

/-- A computed value near a number that is far from the midpoints. -/
theorem nearest_of_far {V Y δ : ℝ} {w : W} (N : Nearest V w) (near : |V - Y| ≤ δ) (far : ∀ i, δ < |Y - cut i|) :
    Nearest Y w := by
  refine ⟨N.1, fun i hi => ?_⟩
  rw [N.2 i hi]
  have f := far i
  have near := abs_le.mp near
  rcases lt_abs.mp f with f | f
  · exact ⟨fun _ => .inl (by linarith), fun _ => .inl (by linarith)⟩
  · constructor <;> rintro (c | c)
    · linarith
    · linarith [c.1]
    · linarith
    · linarith [c.1]

/-- A value with a small error and the word next to it. -/
theorem within_nearest {m : Near} {k : ℤ} {y : W} {V : ℝ} (hm : Is 0 m (V/2^k)) (ok : within m k y.toNat = true) : Nearest V y := by
  unfold within at ok
  dsimp only at ok
  obtain ⟨a, ha⟩ : ∃ a, a = (-(k+50)).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (k+50).toNat := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = m.p.headD 0 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hh] at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨-, top⟩, lo⟩, hi⟩ := ok
  have head : line m.p 0 = h := by rw [hh]; cases m.p <;> simp [line]
  unfold Is at hm
  rw [head] at hm
  have hm := abs_le.mp hm
  have ab' : (b:ℤ) = k + (50:ℕ) + a := by clear lo hi top; omega
  clear ha hb hh head
  have P : (0:ℝ) < 2^k := by positivity
  have B : (0:ℝ) < 2^b := by positivity
  have A : (0:ℝ) < 2^a := by positivity
  have ab : (2:ℝ)^b = 2^k*2^50*2^a := by
    rw [← zpow_natCast, ab', zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
  have scale (q : ℝ) : q/2^k*2^100*2^b = q*2^150*2^a := by
    rw [ab, show (2:ℝ)^150 = 2^100*2^50 by norm_num]; field_simp
  have hi : (h + m.e)*2^b < (mid y.toNat : ℝ)*2^a := by exact_mod_cast hi
  have above : V < cut y.toNat := by
    unfold cut
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_mul_lt_mul_right ?_ A.le
    rw [← scale]
    refine lt_of_le_of_lt ?_ hi
    refine mul_le_mul_of_nonneg_right ?_ B.le
    linarith
  have zero (z : y.toNat = 0) : Nearest V y := by
    rw [z] at above
    rw [show y = 0#32 from BitVec.eq_of_toNat_eq (by rw [z]; rfl)]
    refine AsIfReal.nearest_zero (above.le.trans (le_of_eq ?_))
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  rcases lo with z | lo
  · exact zero z
  · rcases Nat.eq_zero_or_pos y.toNat with z | pos
    · exact zero z
    · refine AsIfReal.nearest_between top pos ?_ above
      have lo : (mid (y.toNat-1) : ℝ)*2^a < (h - m.e)*2^b := by exact_mod_cast lo
      unfold cut
      rw [div_lt_iff₀ (by positivity)]
      refine lt_of_mul_lt_mul_right ?_ A.le
      rw [← scale]
      refine lt_of_lt_of_le lo ?_
      refine mul_le_mul_of_nonneg_right ?_ B.le
      linarith

/-- **A single input.** -/
theorem point_nearest {mk : Make} {D : ℝ → Prop} {F : ℝ → ℝ} (M : Makes mk D F) {g : ℕ} {s : ℤ} {y : W}
    (ok : pointIs mk g s y.toNat = true) {X : ℝ} (hX : X*2^g = s) (dom : D X) : Nearest (F X) y := by
  unfold pointIs at ok
  rw [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at ok
  obtain ⟨g80, ok⟩ := ok
  have whole : ((s*((2^(80-g) : ℕ) : ℤ) : ℤ) : ℝ)/2^80 + 0 = X := by
    have e : (2:ℝ)^80 = 2^(80-g)*2^g := by rw [← pow_add]; congr 1; omega
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, add_zero, div_eq_iff (by positivity), e, ← hX]; ring
  obtain ⟨m, k, hm, ok⟩ := M 0 _ _ (Nat.zero_le _) ok 0 (by simp) (by rwa [whole])
  rw [whole] at hm
  exact within_nearest hm ok

/-! ### The inline exponential and the quotient -/

section Arithmetic
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Exp (power scaleOf)

set_option exponentiation.threshold 600

/-- `hi + lo` rounds to `hi`. -/
theorem to_pair {x : ℤ} {r : DF} (p : Alg.Pair x r) (ne : real r.hi ≠ 0) (small : |real r.hi| ≤ 2^100) :
    Exp.Pair r.hi r.lo := by
  have v : val r.hi ≠ 0 := by intro z; apply ne; unfold real; rw [z]; simp
  have hs : finite (fadd r.hi r.lo) := by
    refine fadd_finite p.hi p.lo ?_
    have a : (val r.hi).natAbs ≤ 2^249 := by
      have T : (0:ℝ) < 2^149 := by positivity
      unfold real at small
      rw [abs_div, abs_of_pos T, div_le_iff₀ T, abs_int] at small
      have : ((val r.hi).natAbs : ℝ) ≤ ((2^249 : ℕ) : ℝ) := small.trans (by norm_num)
      exact_mod_cast this
    have := p.small
    omega
  have e : val (fadd r.hi r.lo) = val r.hi := by
    have a := fadd_rn p.hi p.lo hs
    rw [p.sum] at a
    exact RN_unique a p.near
  exact ⟨p.hi, p.lo, word_eq hs p.hi e (by rwa [e])⟩

theorem rateWords_near : Ok rateWords ∧ |dv rateWords - 1/log 2| ≤ 0.12/2^48 ∧ real rateWords.hi = 12102203/2^23 := by
  have a : Real32.rv 0x3fb8aa3b#32 = 12102203/2^23 := by decide +kernel
  have b : Real32.rv 0x32a57060#32 = 338819/2^44 := by decide +kernel
  have a : real 0x3fb8aa3b#32 = 12102203/2^23 := by rw [Softsign.real_rv, a]; push_cast; rfl
  have b : real 0x32a57060#32 = 338819/2^44 := by rw [Softsign.real_rv, b]; push_cast; rfl
  refine ⟨⟨by unfold finite rateWords; decide, by unfold finite rateWords; decide, ?_⟩, ?_, a⟩
  · unfold rateWords; rw [a, b]; norm_num [abs_of_pos]
  · have r := abs_le.mp rate_near
    unfold dv rateWords
    rw [a, b]
    unfold AsIf.Exp.rate at r
    norm_num at r ⊢
    rw [abs_le]; constructor <;> linarith [r.1, r.2]

/-- What the inline exponential computes: the pair `v` with the exponent `k` is `Y`, up to `B/2^48`. -/
structure Inline (Y B : ℝ) (v : DF) (k : W) : Prop where
  pair : Exp.Pair v.hi v.lo
  small : k.toInt.natAbs ≤ 512
  err : |realPair v - Y*(2:ℝ)^(-k.toInt)| ≤ B/2^48*(Y*(2:ℝ)^(-k.toInt))
  low : 0.98 ≤ Y*(2:ℝ)^(-k.toInt)
  high : Y*(2:ℝ)^(-k.toInt) ≤ 2.02

/-- **The exponential of a pair `t` near `X/ln 2`.** -/
theorem power_near {t : DF} {X ε B : ℝ} (pt : Exp.Pair t.hi t.lo) (top : |real t.hi| ≤ 200)
    (near : |dv t - X/log 2| ≤ ε/2^48) (ε1 : ε ≤ 500) (hB : 17 + 5/7*(ε + 1/2^40) ≤ B) :
    Inline (exp X) B (power t) (scaleOf t) := by
  have ps := AsIf.Exp.power_spec pt (by
    have T : (0:ℝ) < 2^149 := by positivity
    unfold real at top
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, abs_int] at top
    have : ((val t.hi).natAbs : ℝ) ≤ ((2^157 : ℕ) : ℝ) := top.trans (by norm_num)
    exact_mod_cast this)
  have l0 : 0 < log 2 := by linarith [ln2_bounds.1]
  -- A rational number near the target.
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show X/log 2 < X/log 2 + 1/2^90 by linarith [show (0:ℝ) < 1/2^90 by positivity])
  have rate : |X/log 2 - (q:ℝ)| ≤ 1/2^90 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = |Real32.rv t.hi + Real32.rv t.lo - q| := ⟨_, rfl⟩
  have dR : (d:ℝ) ≤ (ε + 1/2^42)/2^48 := by
    rw [hd]; push_cast
    rw [← Softsign.real_rv, ← Softsign.real_rv]
    have := abs_sub_le (dv t) (X/log 2) (q:ℝ)
    change |dv t - (q:ℝ)| ≤ _
    rw [add_div]
    norm_num [-abs_nonneg] at near rate this ⊢; linarith
  have d0 : 0 ≤ d := by rw [hd]; exact abs_nonneg _
  have p : AsIf.Exp.Power q d (power t) (scaleOf t) := by
    obtain ⟨pp, n, r, T, a, b, c, e⟩ := ps
    refine ⟨pp, n, r, T, a, b, ?_, e⟩
    have l1 := le_abs_self (Real32.rv t.hi + Real32.rv t.lo - q)
    have l2 := neg_abs_le (Real32.rv t.hi + Real32.rv t.lo - q)
    rw [← hd] at l1 l2
    unfold AsIf.Model.Within at c ⊢
    constructor <;> linarith [c.1, c.2]
  have small : (scaleOf t).toInt.natAbs ≤ 512 := by
    obtain ⟨n, -, -, hn, hk, -⟩ := ps.parts
    omega
  have r := power_real p d0 (by
    have : (d:ℝ) ≤ ((1/2^38 : ℚ) : ℝ) := by
      push_cast; norm_num at dR ⊢; linarith
    exact_mod_cast this) (y := X/log 2) (rate.trans (by norm_num))
  have two : (2:ℝ)^(X/log 2) = exp X := by
    rw [rpow_def_of_pos (by norm_num)]; congr 1; field_simp
  rw [two] at r
  refine ⟨ps.pair, small, r.1.trans ?_, r.2.1, r.2.2⟩
  have pos : 0 ≤ exp X*(2:ℝ)^(-(scaleOf t).toInt) := by positivity
  refine mul_le_mul_of_nonneg_right ?_ pos
  norm_num at dR hB ⊢; linarith

/-- **The inline exponential** of `-x`. -/
theorem inline_power {x : W} (fx : finite x) (lo : 1/2^30 ≤ |real x|) (hi : |real x| ≤ 128) :
    Inline (exp (-real x)) (17 + 2.15*|real x|) (power (argument x)) (scaleOf (argument x)) := by
  obtain ⟨okC, nC, hC⟩ := rateWords_near
  have N : real (fneg x) = -real x := Softsign.real_neg x
  have P : |real rateWords.hi * real (fneg x)| = 12102203/2^23 * |real x| := by
    rw [hC, N, abs_mul, abs_neg, abs_of_pos (by norm_num)]
  obtain ⟨⟨z, pz⟩, h1, h2⟩ := mulf_real (r := rateWords) (q := fneg x) okC (finite_neg fx)
    (by rw [P]; norm_num at hi ⊢; linarith) (by rw [P]; norm_num at lo ⊢; linarith)
  change Alg.Pair z (argument x) at pz
  change |real (argument x).hi - _| ≤ _ at h1
  change |dv (argument x) - _| ≤ _ at h2
  rw [P] at h1 h2
  generalize argument x = t at *
  have top : |real t.hi| ≤ 200 := by
    have := abs_near h1
    rw [P] at this; norm_num [-abs_nonneg] at this hi ⊢; linarith
  have ne : real t.hi ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg, P] at h1
    norm_num [-abs_nonneg] at h1 lo; linarith
  refine power_near (ε := 3.006*|real x|) (to_pair pz ne (top.trans (by norm_num))) top ?_
    (by norm_num [-abs_nonneg] at hi ⊢; linarith) (by norm_num [-abs_nonneg] at lo ⊢; linarith)
  have e : dv t - -real x/log 2 = (dv t - dv rateWords*real (fneg x)) + (dv rateWords - 1/log 2)*(-real x) := by
    rw [N]; ring
  have b : |(dv rateWords - 1/log 2)*(-real x)| ≤ 0.12/2^48 * |real x| := by
    rw [abs_mul, abs_neg]; gcongr
  rw [e]
  refine (abs_add_le _ _).trans ?_
  norm_num [-abs_nonneg, -abs_mul] at h2 b ⊢; linarith [abs_nonneg (real x)]

/-! The shared exponential at a word. -/

/-- `x/ln 2` for a word `x` of fewer than 32 units. -/
theorem product_tiny : ((List.range 32).all fun i =>
    let ok := fun x : W => let t := AsIf.Exp.product ⟨x, 0#32⟩
      Nat.blt (t.hi.toNat % 2^31) 0x7f800000 && Nat.blt (t.lo.toNat % 2^31) 0x7f800000 && fadd t.hi t.lo == t.hi
    ok (BitVec.ofNat 32 i) && ok (BitVec.ofNat 32 (2^31 + i))) = true := by decide +kernel

/-- `x/ln 2` for any word `x` that is not large. -/
theorem product_word {x : W} (fx : finite x) (hi : |real x| ≤ 128) :
    let t := AsIf.Exp.product ⟨x, 0#32⟩
    Exp.Pair t.hi t.lo ∧ |real t.hi| ≤ 200 ∧ |dv t - real x/log 2| ≤ (3.006*|real x| + 1/2^80)/2^48 := by
  intro t
  obtain ⟨okC, nC, hC⟩ := rateWords_near
  have T : (0:ℝ) < 2^149 := by positivity
  have x0 := abs_nonneg (real x)
  have P : |real rateWords.hi * real x| = 12102203/2^23 * |real x| := by
    rw [hC, abs_mul, abs_of_pos (by norm_num)]
  obtain ⟨g1, g2, h1, h2, h3⟩ := mulf_parts (r := rateWords) (q := x) okC fx (by rw [P]; norm_num at hi ⊢; linarith)
  rw [P] at h1 h2 h3
  -- The product with the low word 0 changes nothing.
  have fz : finite (0#32 : W) := by unfold finite; decide
  have vz : val (0#32 : W) = 0 := by decide +kernel
  obtain ⟨g3, v3⟩ := fused_exact (a := rateWords.hi) (b := 0#32) (c := fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo)
    (y := val (fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo)) okC.hi fz g2 (by rw [vz]; ring) (fits g2)
  change finite (fmaf _ _ _) at g3
  change val (fmaf _ _ _) = _ at v3
  have r3 : real (fmaf rateWords.hi 0#32 (fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo)) =
      real (fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo) := by unfold real; rw [v3]
  have ht : t = asif_df_fast2sum (asif_df_2prod rateWords.hi x).hi
      (fmaf rateWords.hi 0#32 (fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo)) := (AsIf.Exp.product_eq _).symm
  rw [← r3] at h2 h3
  generalize fmaf rateWords.hi 0#32 (fmaf rateWords.lo x (asif_df_2prod rateWords.hi x).lo) = L at *
  generalize (asif_df_2prod rateWords.hi x).hi = p at *
  have n1 := abs_near h1
  rw [P] at n1
  have split (e : ℝ) (h : |dv t - (real p + real L)| ≤ e) :
      |dv t - real x/log 2| ≤ e + ((2/2^48 + 1/2^69)*(12102203/2^23 * |real x|) + 1/2^147) + 0.12/2^48 * |real x| := by
    have b : |(dv rateWords - 1/log 2)*real x| ≤ 0.12/2^48 * |real x| := by rw [abs_mul]; gcongr
    rw [show dv t - real x/log 2 = (dv t - (real p + real L)) + (real p + real L - dv rateWords*real x) +
      (dv rateWords - 1/log 2)*real x by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h h3)) b)
  by_cases tiny : |real x| < 1/2^144
  · have m : x.toNat % 2^31 < 32 := by
      rw [show |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 by
        unfold real; rw [abs_div, abs_int, (val_code x).1, abs_of_pos T], div_lt_iff₀ T] at tiny
      have : (value F.n (x.toNat % 2^31) : ℝ) < ((2^5 : ℕ) : ℝ) := tiny.trans_le (by norm_num)
      have : value F.n (x.toNat % 2^31) < 2^5 := by exact_mod_cast this
      by_contra n
      have : value F.n 32 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
      rw [value_low (by decide)] at this; omega
    have ok := List.all_eq_true.mp product_tiny (x.toNat % 2^31) (List.mem_range.mpr m)
    have ok : (Nat.blt (t.hi.toNat % 2^31) 0x7f800000 && Nat.blt (t.lo.toNat % 2^31) 0x7f800000 && fadd t.hi t.lo == t.hi) =
        true := by
      have lt := x.isLt
      rw [Bool.and_eq_true] at ok
      rcases Nat.lt_or_ge x.toNat (2^31) with n | n
      · have e : BitVec.ofNat 32 (x.toNat % 2^31) = x := BitVec.eq_of_toNat_eq (by rw [toNat_small (by omega)]; omega)
        rw [e] at ok; exact ok.1
      · have e : BitVec.ofNat 32 (2^31 + x.toNat % 2^31) = x := BitVec.eq_of_toNat_eq (by rw [toNat_small (by omega)]; omega)
        rw [e] at ok; exact ok.2
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at ok
    obtain ⟨f1, f2, e, u, -⟩ := fast_crude g1 g3 (by norm_num [-abs_nonneg] at n1 h2 tiny ⊢; linarith)
    rw [← ht] at f1 f2 e u
    refine ⟨⟨f1, f2, ok.2⟩, by norm_num [-abs_nonneg] at u n1 h2 tiny ⊢; linarith, (split _ e).trans ?_⟩
    norm_num [-abs_nonneg] at n1 h2 tiny ⊢; linarith
  · have big := not_lt.mp tiny
    have n2 := abs_near (x := real rateWords.hi*real x) (y := real p) (le_of_eq_of_le (abs_sub_comm _ _) h1)
    rw [P] at n2
    have order : |real L| ≤ |real p| := by norm_num [-abs_nonneg] at n2 h2 big ⊢; linarith
    have s := abs_add_le (real p) (real L)
    have s1 : |real p + real L| ≤ 2^100 := by norm_num [-abs_nonneg] at s n1 h2 hi ⊢; linarith
    have pz := fast_pair g1 g3 s1 order
    obtain ⟨ok, e⟩ := fast_real g1 g3 s1 order
    rw [← ht] at pz ok e
    have parts := ok_parts ok
    rw [e] at parts
    have s2 := abs_near (x := real p) (y := real p + real L) (d := |real L|) (by rw [sub_add_cancel_left, abs_neg])
    have top : |real t.hi| ≤ 200 := by have := parts.1; norm_num [-abs_nonneg] at this s n1 h2 hi ⊢; linarith
    have ne : real t.hi ≠ 0 := by
      intro z
      have := parts.2.1
      rw [z, abs_zero] at this
      norm_num [-abs_nonneg] at this s2 n2 h2 big; linarith
    refine ⟨to_pair pz ne (top.trans (by norm_num)), top, (split 0 (by rw [e, _root_.sub_self, abs_zero])).trans ?_⟩
    norm_num [-abs_nonneg]; linarith

/-- **`asif_exp_df_scaled` at a word**, zeros and subnormals included. -/
theorem core_word {x : W} (fx : finite x) (hi : |real x| ≤ 128) :
    Inline (exp (real x)) (17.001 + 2.15*|real x|) (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2 := by
  obtain ⟨p, top, near⟩ := product_word fx hi
  rw [AsIf.Exp.core_eq]
  have := abs_nonneg (real x)
  exact power_near p top near (by norm_num [-abs_nonneg] at hi ⊢; linarith) (by norm_num [-abs_nonneg]; linarith)

/-- Multiplication by a power of 2 is exact, far from the ends of the range. -/
theorem mul_two {a w : W} {k : ℤ} (fa : finite a) (fw : finite w) (vw : val w = 2^(149+k).toNat)
    (lo : 1/2^40 ≤ |real a|) (hi : |real a| ≤ 2^20) (k1 : -70 ≤ k) (k2 : k ≤ 70) :
    finite (fmul a w) ∧ real (fmul a w) = real a*2^k := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r : |real a| = ((val a).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have l1 : 2^109 ≤ (val a).natAbs := by
    rw [r, le_div_iff₀ T] at lo
    have : ((2^109 : ℕ) : ℝ) ≤ (val a).natAbs := le_trans (by norm_num) lo
    exact_mod_cast this
  have l2 : (val a).natAbs ≤ 2^169 := by
    rw [r, div_le_iff₀ T] at hi
    have : ((val a).natAbs : ℝ) ≤ ((2^169 : ℕ) : ℝ) := hi.trans (by norm_num)
    exact_mod_cast this
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have s2 : 85 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^84 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have s3 : s ≤ 146 := by
    apply Nat.le_of_not_lt
    intro lt
    have : 2^23*2^147 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨c, hc, cm⟩ : ∃ c : ℤ, val a = c*2^s ∧ c.natAbs = m := by
    have e' : ((m*2^s : ℕ) : ℤ) = (m:ℤ)*2^s := by push_cast; rfl
    rcases Int.natAbs_eq (val a) with h | h
    · exact ⟨m, by rw [h, e, e'], Int.natAbs_natCast m⟩
    · exact ⟨-m, by rw [h, e, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
  have split : (2:ℤ)^s*2^(149+k).toNat = 2^((s:ℤ)+k).toNat*2^149 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  obtain ⟨f, v⟩ := mul_exact (y := c*2^((s:ℤ)+k).toNat) fa fw (by rw [hc, vw, mul_assoc, split]; ring)
    (fits_of m ((s:ℤ)+k).toNat (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) (by omega))
  refine ⟨f, ?_⟩
  change real (mul a w) = _
  unfold real
  rw [v, hc]
  push_cast
  have z : (2:ℝ)^((s:ℤ)+k).toNat = 2^s*2^k := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  rw [z]; ring

theorem scale_word {k : W} (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 70) :
    finite (scaleWord k) ∧ val (scaleWord k) = 2^(149 + k.toInt).toNat := by
  have all : ((List.range 141).all fun i => decide ((scaleWord (BitVec.ofInt 32 ((i:ℤ) - 70))).toNat % 2^31 < F.inf ∧
      val (scaleWord (BitVec.ofInt 32 ((i:ℤ) - 70))) = 2^(149 + ((i:ℤ) - 70)).toNat)) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt + 70).toNat (List.mem_range.mpr (by omega)))
  rwa [show (((k.toInt + 70).toNat : ℕ) : ℤ) - 70 = k.toInt by omega, BitVec.ofInt_toInt] at h

theorem scale_real {k : W} (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 70) : real (scaleWord k) = 2^k.toInt := by
  unfold real
  rw [(scale_word k1 k2).2, div_eq_iff (by positivity)]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega

variable {Y B : ℝ} {v : DF} {k : W}

/-- The sizes of the words of the exponential. -/
theorem Inline.sizes (I : Inline Y B v k) (_B0 : 0 ≤ B) (B1 : B ≤ 2^20) : 0 < Y ∧ 0.97 ≤ real v.hi ∧ real v.hi ≤ 2.03 ∧
    |real v.lo| ≤ real v.hi/2^24 ∧ real v.hi ≤ 1.0000001*(Y*2^(-k.toInt)) := by
  have P : (0:ℝ) < 2^(-k.toInt) := by positivity
  have L := I.low
  have H := I.high
  have e := abs_le.mp I.err
  have r := abs_le.mp (AsIfReal.Expm1.pair_ratio I.pair)
  have small : B/2^48*(Y*2^(-k.toInt)) ≤ 1/2^28*(Y*2^(-k.toInt)) := by
    have : B/2^48 ≤ 1/2^28 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at B1 ⊢; linarith
    gcongr
  have Y0 : 0 < Y := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) P.le
    linarith
  generalize Y*(2:ℝ)^(-k.toInt) = T at L H e small ⊢
  have h0 : 0 < real v.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at r
    unfold realPair at e
    norm_num at e r small; linarith
  rw [abs_of_pos h0] at r
  unfold realPair at e
  refine ⟨Y0, ?_, ?_, ?_, ?_⟩
  · norm_num at e r small ⊢; linarith
  · norm_num at e r small ⊢; linarith
  · rw [abs_le]; exact ⟨by linarith [r.1], r.2⟩
  · norm_num at e r small ⊢; linarith

theorem one_word : finite (0x3f800000#32) ∧ real 0x3f800000#32 = 1 := by
  refine ⟨by unfold finite; decide, ?_⟩
  have : Real32.rv 0x3f800000#32 = 1 := by decide +kernel
  rw [Softsign.real_rv, this]; push_cast; rfl

/-- `1 + Y`, computed in the scale of 1. -/
theorem lowDen_near (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 2^20) (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 25) :
    Ok (lowDen v k) ∧ |dv (lowDen v k) - (1 + Y)| ≤ (1.001 + (B + 3.002)*Y)/2^48 := by
  obtain ⟨Y0, h1, h2, hl, hY⟩ := I.sizes B0 B1
  have h0 : 0 < real v.hi := by linarith
  have P : (0:ℝ) < 2^k.toInt := by positivity
  have P1 : (2:ℝ)^k.toInt ≤ 2^25 := by
    rw [show (2:ℝ)^25 = 2^(25:ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) k2
  have P0 : 1/2^70 ≤ (2:ℝ)^k.toInt := by
    rw [show (1:ℝ)/2^70 = 2^(-70:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) k1
  have back : Y*(2:ℝ)^(-k.toInt)*2^k.toInt = Y := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  obtain ⟨fw, vw⟩ := scale_word k1 (by omega)
  have rw' := scale_real k1 (by omega : k.toInt ≤ 70)
  obtain ⟨g1, e1⟩ := mul_two I.pair.hi fw vw (by rw [abs_of_pos h0]; norm_num; linarith)
    (by rw [abs_of_pos h0]; norm_num; linarith) k1 (by omega)
  have lp : |real v.lo*2^k.toInt| ≤ real v.hi*2^k.toInt/2^24 := by
    rw [abs_mul, abs_of_pos P]
    calc |real v.lo| *2^k.toInt ≤ real v.hi/2^24*2^k.toInt := by gcongr
      _ = _ := by ring
  -- The high word in the scale of 1.
  obtain ⟨H, hH⟩ : ∃ H, H = real v.hi*2^k.toInt := ⟨_, rfl⟩
  rw [← hH] at e1 lp
  have H0 : 0 < H := by rw [hH]; positivity
  have H1 : H ≤ 2^27 := by
    rw [hH]
    calc real v.hi*2^k.toInt ≤ 2.03*2^25 := by gcongr
      _ ≤ _ := by norm_num
  have H2 : 0.97/2^70 ≤ H := by
    rw [hH]
    calc (0.97:ℝ)/2^70 = 0.97*(1/2^70) := by ring
      _ ≤ _ := by gcongr
  have HY : H ≤ 1.0000001*Y := by
    rw [hH]
    calc real v.hi*2^k.toInt ≤ 1.0000001*(Y*2^(-k.toInt))*2^k.toInt := by gcongr
      _ = 1.0000001*Y := by rw [mul_assoc, back]
  obtain ⟨g2, e2⟩ := Softsign.mul_real I.pair.lo fw (by rw [rw']; norm_num at lp H1 ⊢; linarith)
  rw [rw'] at e2
  have n2 := abs_near e2
  obtain ⟨f1, r1⟩ := one_word
  have l2 : |real (fmul v.lo (scaleWord k))| ≤ 1.000001/2^24*H := by
    norm_num [-abs_mul] at n2 lp H2 ⊢; linarith
  have A := addf_real (r := ⟨fmul v.hi (scaleWord k), fmul v.lo (scaleWord k)⟩) (q := 0x3f800000#32) g1 g2
    (by rw [e1, abs_of_pos H0]; norm_num [-abs_mul] at l2 ⊢; linarith) f1
    (by rw [e1, r1, abs_of_pos H0]; norm_num at H1 ⊢; linarith)
    (by rw [e1, r1, abs_of_pos H0, abs_of_pos (by linarith)]; linarith)
  obtain ⟨ok, t, -, -, t3, d⟩ := A
  refine ⟨ok, ?_⟩
  change |dv (lowDen v k) - _| ≤ _ at d
  rw [e1, r1, abs_of_pos (by linarith : 0 < H + 1)] at t3
  rw [r1] at d
  have sum : dv (⟨fmul v.hi (scaleWord k), fmul v.lo (scaleWord k)⟩ : DF) = H + real (fmul v.lo (scaleWord k)) := by
    unfold dv; rw [e1]
  rw [sum] at d
  dsimp only at d
  have core : |H + real v.lo*2^k.toInt - Y| ≤ B/2^48*Y := by
    have e := I.err
    have : |(realPair v - Y*2^(-k.toInt))*2^k.toInt| ≤ B/2^48*(Y*2^(-k.toInt))*2^k.toInt := by
      rw [abs_mul, abs_of_pos P]; gcongr
    rw [mul_assoc, back, sub_mul, back] at this
    unfold realPair at this
    rw [hH, ← add_mul]; exact this
  have split : dv (lowDen v k) - (1 + Y) = (dv (lowDen v k) - (H + real (fmul v.lo (scaleWord k)) + 1)) +
      (real (fmul v.lo (scaleWord k)) - real v.lo*2^k.toInt) + (H + real v.lo*2^k.toInt - Y) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have a := abs_add_le (dv (lowDen v k) - (H + real (fmul v.lo (scaleWord k)) + 1))
    (real (fmul v.lo (scaleWord k)) - real v.lo*2^k.toInt)
  have c : (1.001 + (B + 3.002)*Y)/2^48 = B/2^48*Y + (1.001 + 3.002*Y)/2^48 := by ring
  rw [c]
  generalize B/2^48*Y = Z at *
  clear split c back
  norm_num [-abs_mul] at a d t3 l2 e2 lp HY ⊢
  linarith

/-- `2^-k + Y/2^k`, for `k ≥ 25`. -/
theorem highDen_near (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 2^20) (k1 : 25 ≤ k.toInt) :
    Ok (highDen v k) ∧ |dv (highDen v k) - (1 + Y)*2^(-k.toInt)| ≤ ((B + 3.002)*(Y*2^(-k.toInt)))/2^48 ∧
      0.96 ≤ real (highDen v k).hi ∧ real (highDen v k).hi ≤ 2.04 := by
  obtain ⟨Y0, h1, h2, hl, hY⟩ := I.sizes B0 B1
  have h0 : 0 < real v.hi := by linarith
  have L := I.low
  have K : I.small = I.small := rfl
  have P : (0:ℝ) < 2^(-k.toInt) := by positivity
  have P1 : (2:ℝ)^(-k.toInt) ≤ 1/2^25 := by
    rw [show (1:ℝ)/2^25 = 2^(-25:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have okv : Ok v := ⟨I.pair.hi, I.pair.lo, by rw [abs_of_pos h0]; linarith⟩
  have e := I.err
  unfold highDen
  rw [show BitVec.sle k 60#32 = decide (k.toInt ≤ 60) from rfl]
  by_cases c : k.toInt ≤ 60
  · rw [decide_eq_true c, cond_t]
    have nk : (-k).toInt = -k.toInt := toInt_neg (by omega) (by omega)
    have w : (127#32 - k) <<< 23 = scaleWord (-k) := by
      unfold scaleWord; rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [w]
    obtain ⟨fw, -⟩ := scale_word (k := -k) (by omega) (by omega)
    have rw' := scale_real (k := -k) (by omega) (by omega)
    rw [nk] at rw'
    obtain ⟨ok, t, t1, -, t3, d⟩ := addf_real (r := v) (q := scaleWord (-k)) I.pair.hi I.pair.lo
      (by rw [abs_of_pos h0]; linarith) fw (by rw [rw', abs_of_pos h0, abs_of_pos P]; norm_num at P1 ⊢; linarith)
      (by rw [rw', abs_of_pos h0, abs_of_pos (by linarith)]; linarith)
    rw [rw', abs_of_pos (by linarith : 0 < real v.hi + (2:ℝ)^(-k.toInt))] at t3
    rw [rw'] at d
    have s : dv v = realPair v := rfl
    rw [s] at d
    have near : |dv (asif_df_add_f v (scaleWord (-k))) - (1 + Y)*2^(-k.toInt)| ≤
        ((B + 3.002)*(Y*2^(-k.toInt)))/2^48 := by
      rw [show dv (asif_df_add_f v (scaleWord (-k))) - (1 + Y)*2^(-k.toInt) =
        (dv (asif_df_add_f v (scaleWord (-k))) - (realPair v + 2^(-k.toInt))) + (realPair v - Y*2^(-k.toInt)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [show ((B + 3.002)*(Y*(2:ℝ)^(-k.toInt)))/2^48 = B/2^48*(Y*2^(-k.toInt)) + 3.002*(Y*2^(-k.toInt))/2^48 by ring]
      generalize B/2^48*(Y*(2:ℝ)^(-k.toInt)) = Z at *
      generalize Y*(2:ℝ)^(-k.toInt) = T at *
      norm_num at d t3 hl P1 hY L ⊢; linarith
    refine ⟨ok, near, ?_⟩
    have b := (ok_parts ok)
    have d' := abs_le.mp d
    have pv : realPair v = real v.hi + real v.lo := rfl
    have hl' := abs_le.mp hl
    have pos : 0.965 ≤ dv (asif_df_add_f v (scaleWord (-k))) := by
      generalize (2:ℝ)^(-k.toInt) = p at d' t3 P1 P
      rw [pv] at d'; norm_num at d' t3 hl hl' P1 ⊢; linarith
    have top : dv (asif_df_add_f v (scaleWord (-k))) ≤ 2.035 := by
      generalize (2:ℝ)^(-k.toInt) = p at d' t3 P1 P
      rw [pv] at d'; norm_num at d' t3 hl hl' P1 ⊢; linarith
    have hp := hi_pos ok (by linarith)
    rw [abs_of_pos hp, abs_of_pos (by linarith : 0 < dv (asif_df_add_f v (scaleWord (-k))))] at b
    constructor <;> [have := b.2.1; have := b.1] <;> norm_num at this ⊢ <;> linarith
  · rw [decide_eq_false c, cond_f]
    have P2 : (2:ℝ)^(-k.toInt) ≤ 1/2^61 := by
      rw [show (1:ℝ)/2^61 = 2^(-61:ℤ) by norm_num [zpow_neg]]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine ⟨okv, ?_, by linarith, by linarith⟩
    have s : dv v = realPair v := rfl
    rw [s, show realPair v - (1 + Y)*2^(-k.toInt) = (realPair v - Y*2^(-k.toInt)) + -2^(-k.toInt) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos P,
      show ((B + 3.002)*(Y*(2:ℝ)^(-k.toInt)))/2^48 = B/2^48*(Y*2^(-k.toInt)) + 3.002*(Y*2^(-k.toInt))/2^48 by ring]
    generalize B/2^48*(Y*(2:ℝ)^(-k.toInt)) = Z at *
    generalize Y*(2:ℝ)^(-k.toInt) = T at *
    norm_num at P2 L ⊢; linarith

/-- From a denominator `d` near `D` and a quotient `q` near `x/d` to `x/D`. -/
theorem quotient_error {x d q D δ : ℝ} (hd : |d - D| ≤ δ/2^48*D) (hq : |d*q - x| ≤ (3/2^48 + 1/2^54)*|x|)
    (D0 : 0 < D) (_d0 : 0 ≤ δ) (d1 : δ ≤ 2000) : |q - x/D| ≤ (δ + 3.02)/2^48*|x/D| := by
  have s : δ/2^48 ≤ 1/2^37 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at d1 ⊢; linarith
  have b := abs_le.mp hd
  have n1 : δ/2^48*D ≤ 1/2^37*D := by gcongr
  have dD : (1 - 1/2^37)*D ≤ d := by linarith [b.1]
  have d0 : 0 < d := lt_of_lt_of_le (by have : (0:ℝ) < 1 - 1/2^37 := by norm_num
                                        positivity) dD
  -- `D*(q - x/D)` in terms of the two errors.
  have e : d*(D*q - x) = D*(d*q - x) - (d - D)*x := by ring
  have f : d*|D*q - x| ≤ D*((3/2^48 + 1/2^54)*|x|) + δ/2^48*D*|x| := by
    rw [show d*|D*q - x| = |d*(D*q - x)| by rw [abs_mul, abs_of_pos d0], e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos D0]; gcongr
  have g : |D*q - x| ≤ (δ + 3.02)/2^48*|x| := by
    have : (1 - 1/2^37)*D*|D*q - x| ≤ d*|D*q - x| := by gcongr
    have h : (1 - 1/2^37)*|D*q - x| ≤ (3/2^48 + 1/2^54 + δ/2^48)*|x| := by
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (this.trans (f.trans (le_of_eq ?_)))) D0 <;> ring
    have k : (3/2^48 + 1/2^54 + δ/2^48)*|x| ≤ (1 - 1/2^37)*((δ + 3.02)/2^48*|x|) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
      norm_num at d1 ⊢; linarith
    exact le_of_mul_le_mul_left (h.trans k) (by norm_num)
  rw [show q - x/D = (D*q - x)/D by field_simp, abs_div, abs_div, abs_of_pos D0, ← mul_div_assoc]
  gcongr

end Arithmetic

/-! ### Normalized quotients -/

section Division
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p

variable {r p d : DF} {a b : W}

/-- The result of `asif_df_add_f` is normalized. -/
theorem addf_norm {q : W} (hr : finite r.hi) (hr' : finite r.lo) (rs : |real r.lo| ≤ 1/2^23 * |real r.hi|)
    (hq : finite q) (h : |real r.hi| + |real q| ≤ 2^90)
    (grow : |real r.hi| ≤ 2^20 * |real r.hi + real q|) : ∃ x, Alg.Pair x (asif_df_add_f r q) := by
  obtain ⟨o1, e1⟩ := two_real hr hq (by crunch)
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o1.small
  have t1 := abs_add_le (dv S) (-real S.lo)
  rw [abs_neg, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t1
  have t2 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl, e1] at t2
  have t3 := abs_add_le (real S.lo) (real r.lo)
  have t4 := abs_add_le (real r.hi) (real q)
  obtain ⟨f1, d1⟩ := add_real o1.lo hr' (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo r.lo = L at *
  have order : |real L| ≤ |real S.hi| := by crunch
  have t5 := abs_add_le (real S.hi) (real L)
  exact ⟨_, fast_pair o1.hi f1 (by crunch) order⟩

/-- `r - p` for a pair `p` that is close to `r`. -/
theorem sub_near {A : ℝ} (hr : Ok r) (own : Alg.Pair (val p.hi + val p.lo) p) (big : |real r.hi| = A)
    (A1 : A ≤ 2^50) (close : |real p.hi - real r.hi| ≤ 1/2^20 * A) :
    finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).hi ∧ finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo ∧
      |dv (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩) - (dv r - dv p)| ≤ (4/2^48 + 1/2^60) * A ∧
      |real (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo| ≤ 1/2^42 * A := by
  have A0 : 0 ≤ A := big ▸ abs_nonneg _
  have hp : finite p.hi := own.hi
  have hl : finite p.lo := own.lo
  obtain ⟨sign, r1, r2⟩ := near_words (x := r.hi) (h := p.hi) (close.trans (by rw [big]; linarith))
  obtain ⟨fd, ed, -⟩ := cancel (h := p.hi) (l := p.lo) hr.hi own sign r1 r2
  have nh : finite (fneg p.hi) := finite_neg hp
  have vh : val (fneg p.hi) = -val p.hi := neg_val p.hi
  have sum : finite (fadd r.hi (fneg p.hi)) ∧ val (fadd r.hi (fneg p.hi)) = val r.hi - val p.hi := ⟨fd, ed⟩
  have back : finite (fsub (fadd r.hi (fneg p.hi)) r.hi) := (fsub_exact sum.1 hr.hi (by
    rw [sum.2, show val r.hi - val p.hi - val r.hi = val (fneg p.hi) by omega]; exact fits nh)).1
  have s := pair_2sum hr.hi nh sum.1 back
  have s0 : val (asif_df_2sum r.hi (fneg p.hi)).lo = 0 := by
    have := s.sum
    change val (fadd r.hi (fneg p.hi)) + _ = _ at this
    omega
  have sh : real (asif_df_2sum r.hi (fneg p.hi)).hi = real r.hi - real p.hi := by
    unfold real
    rw [show val (asif_df_2sum r.hi (fneg p.hi)).hi = val r.hi - val p.hi from sum.2]
    push_cast; ring
  have ps := (ok_of_pair own).1.small
  have rs := hr.small
  have pn := abs_near close
  rw [big] at rs pn
  obtain ⟨o2, e2⟩ := two_real hr.lo (finite_neg hl) (by
    change _ + |real (fneg p.lo)| ≤ _
    rw [Softsign.real_neg, abs_neg]; crunch)
  change dv (asif_df_2sum r.lo (fneg p.lo)) = real r.lo + real (fneg p.lo) at e2
  rw [Softsign.real_neg] at e2
  unfold asif_df_add
  dsimp only
  change Ok (asif_df_2sum r.lo (fneg p.lo)) at o2
  have fs := s.hi
  have fsl := s.lo
  generalize asif_df_2sum r.hi (fneg p.hi) = S at *
  generalize asif_df_2sum r.lo (fneg p.lo) = T at *
  have Ts := o2.small
  have Tb : |real T.hi| ≤ (2/2^24 + 1/2^40) * A := by
    have t := abs_add_le (dv T) (-real T.lo)
    rw [abs_neg, show dv T + -real T.lo = real T.hi by unfold dv; ring, e2] at t
    have := abs_add_le (real r.lo) (-real p.lo)
    rw [abs_neg] at this
    crunch
  have u := fadd_exact fsl o2.hi (by rw [s0, Int.zero_add]; exact fits o2.hi)
  have ur : real (fadd S.lo T.hi) = real T.hi := by
    unfold real; rw [u.2, s0, Int.zero_add]
  have fu := u.1
  generalize fadd S.lo T.hi = L at *
  rw [abs_sub_comm, ← sh] at close
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude fs fu (by rw [ur]; crunch)
  rw [ur] at d2 h2 l2
  have t2 := abs_add_le (real S.hi) (real T.hi)
  generalize asif_df_fast2sum S.hi L = V at *
  have vl : |real V.lo| ≤ 1/2^40 * A := by crunch
  have vh : |real V.hi| ≤ 1/2^19 * A := by crunch
  have t3 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 o2.lo (by crunch)
  have n3 := abs_near d3
  generalize fadd V.lo T.lo = N at *
  have l3 : |real N| ≤ 1/2^39 * A := by crunch
  obtain ⟨k1, k2, d4, h4, l4⟩ := fast_crude g1 f3 (by crunch)
  have t4 := abs_add_le (real V.hi) (real N)
  generalize asif_df_fast2sum V.hi N = Z at *
  refine ⟨k1, k2, ?_, by crunch⟩
  have a1 := abs_add_le (dv Z - (real V.hi + real N)) (real N - (real V.lo + real T.lo))
  have a2 := abs_add_le (dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)))
    (dv V - (real S.hi + real T.hi))
  rw [show dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)) +
    (dv V - (real S.hi + real T.hi)) = dv Z - (dv r - dv p) by
      have : dv T = real T.hi + real T.lo := rfl
      have : dv V = real V.hi + real V.lo := rfl
      have : dv r = real r.hi + real r.lo := rfl
      have : dv p = real p.hi + real p.lo := rfl
      linarith] at a2
  crunch

/-- `Softsign.quotient` for a larger divisor, of either sign. -/
theorem quotient_wide {a b : W} (ha : finite a) (hb : finite b) (lo : 1/2^6 ≤ |real b|) (hi : |real b| ≤ 2^56)
    (h : |real a| ≤ 2^60) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^94 := by
  obtain ⟨f, e⟩ := div_real ha hb (by intro z; rw [z, abs_zero] at lo; norm_num at lo) (by
    norm_num [-abs_nonneg] at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc]
  norm_num [-abs_nonneg] at *; linarith

set_option maxHeartbeats 2000000 in
/-- **`asif_df_div` of two pairs.** The result is normalized, and the error is `7*2^-48` and higher powers of `2^-24`. -/
theorem div_any (hr : Ok r) (hd : Ok d) (dl : 1/2^6 ≤ |real d.hi|) (dh : |real d.hi| ≤ 2^56)
    (xl : 1/2^30 ≤ |real r.hi|) (xh : |real r.hi| ≤ 2^50) :
    Ok (asif_df_div r d) ∧ (∃ x, Alg.Pair x (asif_df_div r d)) ∧
      |dv d * dv (asif_df_div r d) - dv r| ≤ (7/2^48 + 1/2^53) * |real r.hi| := by
  have ds := hd.small
  have rs := hr.small
  have Bp : 0 < |real d.hi| := lt_of_lt_of_le (by positivity) dl
  unfold asif_df_div
  dsimp only
  obtain ⟨A, hA⟩ : ∃ A, |real r.hi| = A := ⟨_, rfl⟩
  -- The first quotient.
  obtain ⟨f1, e1⟩ := quotient_wide hr.hi hd.hi dl dh (by crunch)
  have n1 := abs_near e1
  have m1 := abs_near (x := real r.hi) (y := real d.hi * real (fdiv r.hi d.hi))
    (le_of_eq_of_le (abs_sub_comm _ _) e1)
  rw [hA] at rs xl xh n1 m1 ⊢
  generalize fdiv r.hi d.hi = q1 at *
  obtain ⟨⟨_, pair⟩, h1, g1⟩ := mulf_real hd f1 (by crunch) (by crunch)
  have sum1 := pair.sum
  have c1 : |real (asif_df_mul_f d q1).hi - real r.hi| ≤ 1/2^20 * A := by
    have := abs_add_le (real (asif_df_mul_f d q1).hi - real d.hi * real q1) (real d.hi * real q1 - real r.hi)
    rw [sub_add_sub_cancel] at this
    crunch
  have own : Alg.Pair (val (asif_df_mul_f d q1).hi + val (asif_df_mul_f d q1).lo) (asif_df_mul_f d q1) := by
    rw [sum1]; exact pair
  generalize asif_df_mul_f d q1 = p1 at *
  obtain ⟨o1, o1', v1, R1l⟩ := sub_near hr own hA (by linarith) c1
  generalize asif_df_add r ⟨fneg p1.hi, fneg p1.lo⟩ = R1 at *
  -- The first remainder.
  have b1 := mul_small (z := real q1) ds
  have w1 : |dv r - dv p1| ≤ 7/2^25 * A := by
    have a1 := abs_add_le (-(dv p1 - dv d * real q1)) (-(real d.hi * real q1 - real r.hi))
    have a2 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi))
      (-(real d.lo * real q1))
    have a3 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) +
      -(real d.lo * real q1)) (real r.lo)
    rw [show -(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) + -(real d.lo * real q1) +
      real r.lo = dv r - dv p1 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R1d : |dv R1| ≤ 8/2^25 * A := by
    have t := abs_add_le (dv R1 - (dv r - dv p1)) (dv r - dv p1)
    rw [sub_add_cancel] at t
    crunch
  have R1h : |real R1.hi| ≤ 9/2^25 * A := by
    have t := abs_add_le (dv R1) (-real R1.lo)
    rw [abs_neg, show dv R1 + -real R1.lo = real R1.hi by unfold dv; ring] at t
    crunch
  -- The second quotient.
  obtain ⟨f2, e2⟩ := quotient_wide o1 hd.hi dl dh (by crunch)
  have n2 := abs_near e2
  generalize fdiv R1.hi d.hi = q2 at *
  obtain ⟨k1, k2, h2, l2, g2⟩ := mulf_crude hd f2 (by crunch)
  generalize asif_df_mul_f d q2 = p2 at *
  obtain ⟨j1, j2, g3, l3⟩ := add_crude (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) (M := 1/2^21 * A)
    o1 o1' (finite_neg k1) (finite_neg k2) (by crunch) (by crunch)
    (by dsimp only; rw [Softsign.real_neg, abs_neg]; crunch)
    (by dsimp only; rw [Softsign.real_neg, abs_neg]; crunch) (by crunch)
  rw [show dv (⟨fneg p2.hi, fneg p2.lo⟩ : DF) = -dv p2 by
    unfold dv; dsimp only; rw [Softsign.real_neg, Softsign.real_neg]; ring] at g3 l3
  generalize asif_df_add R1 ⟨fneg p2.hi, fneg p2.lo⟩ = R2 at *
  -- The second remainder.
  have b2 := mul_small (z := real q2) ds
  have w2 : |dv R1 + -dv p2| ≤ 1/2^41 * A := by
    have a1 := abs_add_le (-(dv p2 - dv d * real q2)) (-(real d.hi * real q2 - real R1.hi))
    have a2 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi))
      (-(real d.lo * real q2))
    have a3 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2)) (real R1.lo)
    rw [show -(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2) + real R1.lo = dv R1 + -dv p2 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R2h : |real R2.hi| ≤ 1/2^40 * A := by
    have t := abs_add_le (dv R2 - (dv R1 + -dv p2)) (dv R1 + -dv p2)
    have t2 := abs_add_le (dv R2) (-real R2.lo)
    rw [sub_add_cancel] at t
    rw [abs_neg, show dv R2 + -real R2.lo = real R2.hi by unfold dv; ring] at t2
    crunch
  -- The third quotient.
  obtain ⟨f3, e3⟩ := quotient_wide j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 2^6 * |real d.hi * y| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right dl (abs_nonneg y)
    norm_num [-abs_nonneg] at this ⊢; linarith
  have s2 : |real q2| ≤ 1/2^20 * |real q1| := scale (by crunch)
  have s3 : |real q3| ≤ 1/2^36 * |real q1| := scale (by crunch)
  have q1b := plain (real q1)
  have q10 := abs_nonneg (real q1)
  have t12 := abs_add_le (real q1) (real q2)
  obtain ⟨o4, v4⟩ := fast_real f1 f2 (by crunch) (by crunch)
  generalize asif_df_fast2sum q1 q2 = S at *
  have Ss := o4.small
  have Sh : |real S.hi - real q1| ≤ 1/2^18 * |real q1| := by
    have t := abs_add_le (real q2) (-real S.lo)
    rw [abs_neg, show real q2 + -real S.lo = real S.hi - real q1 by unfold dv at v4; linarith] at t
    have t2 := abs_near (le_refl |real S.hi - real q1|)
    clear plain scale
    crunch
  have Sn := abs_near Sh
  have Sm := abs_near (x := real q1) (y := real S.hi) (le_of_eq_of_le (abs_sub_comm _ _) Sh)
  have grow := abs_add_le (real S.hi + real q3) (-real q3)
  rw [abs_neg, add_neg_cancel_right] at grow
  have norm := addf_norm o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  obtain ⟨o5, t, t1, _, _, g5⟩ := addf_real o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  refine ⟨o5, norm, ?_⟩
  clear norm
  generalize asif_df_add_f S q3 = V at *
  -- Collect the errors.
  have last : |dv d * (dv V - (dv S + real q3))| ≤ (1/2^48 + 1/2^57) * A := by
    have D : |dv d| ≤ (1 + 1/2^24) * |real d.hi| := by
      have := abs_add_le (real d.hi) (real d.lo)
      unfold dv
      linarith
    have e : |dv V - (dv S + real q3)| ≤ (1/2^48 + 1/2^58) * |real q1| := by crunch
    calc |dv d * (dv V - (dv S + real q3))|
        ≤ (1 + 1/2^24) * |real d.hi| * ((1/2^48 + 1/2^58) * |real q1|) := by
          rw [abs_mul]
          exact mul_le_mul D e (abs_nonneg _) (by positivity)
      _ = (1 + 1/2^24) * (1/2^48 + 1/2^58) * |real d.hi * real q1| := by rw [abs_mul]; ring
      _ ≤ _ := by crunch
  have split : dv d * dv V - dv r = (dv R1 - (dv r - dv p1)) + -(dv p1 - dv d * real q1) +
      -(dv p2 - dv d * real q2) + real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo +
      (dv R2 - (dv R1 + -dv p2)) + dv d * (dv V - (dv S + real q3)) := by
    rw [v4]; unfold dv; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _) _).trans ?_
  rw [abs_neg, abs_neg, abs_neg]
  clear split scale plain
  crunch

theorem div_norm (hr : Ok r) (hd : Ok d) (dl : 1/2 ≤ real d.hi) (dh : real d.hi ≤ 2^56)
    (xl : 1/2^30 ≤ |real r.hi|) (xh : |real r.hi| ≤ 2^31) :
    Ok (asif_df_div r d) ∧ (∃ x, Alg.Pair x (asif_df_div r d)) ∧
      |dv d * dv (asif_df_div r d) - dv r| ≤ (7/2^48 + 1/2^53) * |real r.hi| := by
  have Ba : |real d.hi| = real d.hi := abs_of_pos (by linarith)
  exact div_any hr hd (by rw [Ba]; exact le_trans (by norm_num) dl) (by rw [Ba]; exact dh) xl (xh.trans (by norm_num))

end Division

/-! ### The quotient of `sigmoidf` and `siluf` -/

section Quotient
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p

variable {Y B δ : ℝ} {v : DF} {k n : W}

theorem zero_word : finite (0#32 : W) ∧ val (0#32 : W) = 0 := ⟨by unfold finite; decide, by decide +kernel⟩

/-- **`n/(1 + Y)`** is computed with a small relative error, and rounded once. -/
theorem quotient_value (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 500) (fn : finite n) (k1 : -70 ≤ k.toInt)
    (k2 : k.toInt ≤ 200) (n0 : 1/2^10 ≤ |real n|) (n1 : |real n| ≤ 2^10) (big : 25 ≤ k.toInt → 1/2 ≤ |real n|)
    (δ1 : δ ≤ 2000) (hδ : 1.001 + (B + 3.002)*Y ≤ δ*(1 + Y)) :
    ∃ V, Rounds V (quotient n v k) ∧ |V - real n/(1 + Y)| ≤ (δ + 3.02)/2^48*|real n/(1 + Y)| := by
  have B2 : B ≤ 2^20 := B1.trans (by norm_num)
  obtain ⟨Y0, -⟩ := I.sizes B0 B2
  have δ0 : 0 ≤ δ := by
    by_contra m
    have a : δ*(1 + Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp m).le (by linarith)
    have : 0 ≤ (B + 3.002)*Y := by positivity
    linarith
  obtain ⟨fz, vz⟩ := zero_word
  have q0 : 0 < |real n/(1 + Y)| := by
    rw [abs_div]
    have : 0 < |real n| := lt_of_lt_of_le (by positivity) n0
    have : 0 < |1 + Y| := abs_pos.mpr (by linarith)
    positivity
  have small : (δ + 3.02)/2^48 ≤ 1/2^30 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at δ1 ⊢; linarith
  have alive {V : ℝ} (h : |V - real n/(1 + Y)| ≤ (δ + 3.02)/2^48*|real n/(1 + Y)|) : V ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg] at h
    have : (δ + 3.02)/2^48*|real n/(1 + Y)| ≤ 1/2^30*|real n/(1 + Y)| := by gcongr
    linarith
  have ident : k.toInt = k.toInt := rfl
  unfold AsIf.Sigmoid1.quotient
  rw [show BitVec.slt k 25#32 = decide (k.toInt < 25) from rfl]
  by_cases c : k.toInt < 25
  · rw [decide_eq_true c, cond_t]
    obtain ⟨ok, near⟩ := lowDen_near I B0 B2 k1 c.le
    have near : |dv (lowDen v k) - (1 + Y)| ≤ δ/2^48*(1 + Y) := by
      refine near.trans ?_
      rw [div_mul_eq_mul_div]; gcongr
    have Ytop : 1 + Y ≤ 2^27 := by
      have a := I.high
      have b : (2:ℝ)^k.toInt ≤ 2^25 := by
        rw [show (2:ℝ)^25 = 2^(25:ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : Y*(2:ℝ)^(-k.toInt)*2^k.toInt = Y := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      have : Y ≤ 2.02*2^25 := by rw [← e]; gcongr
      norm_num at this ⊢; linarith
    have dn := abs_le.mp near
    have e1 : δ/2^48*(1 + Y) ≤ 1/2^30*(1 + Y) := by
      have : δ/2^48 ≤ (δ + 3.02)/2^48 := by gcongr; linarith
      have := this.trans small
      gcongr
    have d1 : 0.99 ≤ dv (lowDen v k) := by norm_num at e1 dn ⊢; linarith
    have hp := hi_pos ok (by linarith)
    have parts := ok_parts ok
    rw [abs_of_pos hp, abs_of_pos (by linarith : 0 < dv (lowDen v k))] at parts
    obtain ⟨-, e⟩ := df_div_real (x := n) (z := 0#32) fn fz vz ok
      (by have := parts.2.1; norm_num at this d1 ⊢; linarith)
      (by have := parts.1; norm_num at this dn e1 Ytop ⊢; linarith)
      (le_trans (by norm_num) n0) (n1.trans (by norm_num))
    have err := quotient_error near e (by linarith) δ0 δ1
    have F := (df_div_real (x := n) (z := 0#32) fn fz vz ok
      (by have := parts.2.1; norm_num at this d1 ⊢; linarith)
      (by have := parts.1; norm_num at this dn e1 Ytop ⊢; linarith)
      (le_trans (by norm_num) n0) (n1.trans (by norm_num))).1
    exact ⟨_, nearest_sum F.hi F.lo (alive err), err⟩
  · rw [decide_eq_false c, cond_f]
    obtain ⟨ok, near, d1, d2⟩ := highDen_near I B0 B2 (by omega)
    have P : (0:ℝ) < 2^(-k.toInt) := by positivity
    have near : |dv (highDen v k) - (1 + Y)*2^(-k.toInt)| ≤ δ/2^48*((1 + Y)*2^(-k.toInt)) := by
      refine near.trans ?_
      rw [show (B + 3.002)*(Y*(2:ℝ)^(-k.toInt))/2^48 = (B + 3.002)*Y/2^48*2^(-k.toInt) by ring,
        show δ/2^48*((1 + Y)*(2:ℝ)^(-k.toInt)) = δ*(1 + Y)/2^48*2^(-k.toInt) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) P.le
    have D0 : 0 < (1 + Y)*(2:ℝ)^(-k.toInt) := by positivity
    have nz : Ok (⟨n, 0#32⟩ : DF) ∧ dv (⟨n, 0#32⟩ : DF) = real n := by
      have r0 : real (0#32 : W) = 0 := by unfold real; rw [vz]; simp
      refine ⟨⟨fn, fz, ?_⟩, ?_⟩
      · dsimp only; rw [r0, abs_zero]; positivity
      · unfold dv; dsimp only; rw [r0, add_zero]
    obtain ⟨-, ⟨x, px⟩, -⟩ := div_norm nz.1 ok (by linarith) (by linarith) (le_trans (by norm_num) n0)
      (n1.trans (by norm_num))
    obtain ⟨oq, e⟩ := df_div_real (x := n) (z := 0#32) fn fz vz ok (by linarith) (by linarith)
      (le_trans (by norm_num) n0) (n1.trans (by norm_num))
    have err := quotient_error near e D0 δ0 δ1
    generalize asif_df_div ⟨n, 0#32⟩ (highDen v k) = q at *
    -- The size of the quotient.
    have qa : (2:ℝ)/9 ≤ |real n/((1 + Y)*2^(-k.toInt))| := by
      have Dt : (1 + Y)*(2:ℝ)^(-k.toInt) ≤ 2.03 := by
        have a := I.high
        have b : (2:ℝ)^(-k.toInt) ≤ 1/2^25 := by
          rw [show (1:ℝ)/2^25 = 2^(-25:ℤ) by norm_num [zpow_neg]]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [add_mul, one_mul]; norm_num at a b ⊢; linarith
      rw [abs_div, abs_of_pos D0, le_div_iff₀ D0]
      have := big (by omega)
      linarith
    have qb : |real n/((1 + Y)*2^(-k.toInt))| ≤ 1100 := by
      have Dt : 0.98 ≤ (1 + Y)*(2:ℝ)^(-k.toInt) := by
        rw [add_mul, one_mul]; linarith [I.low]
      rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]
      linarith
    have e1 : (δ + 3.02)/2^48*|real n/((1 + Y)*2^(-k.toInt))| ≤ 1/2^30*|real n/((1 + Y)*2^(-k.toInt))| := by gcongr
    have near1 := abs_near err
    have near2 := abs_near (x := real n/((1 + Y)*2^(-k.toInt))) (y := dv q) (le_of_eq_of_le (abs_sub_comm _ _) err)
    have parts := ok_parts oq
    have ql : 0.2 ≤ |dv q| := by norm_num [-abs_nonneg] at e1 near2 qa ⊢; linarith
    have qh : |dv q| ≤ 1200 := by norm_num [-abs_nonneg] at e1 near1 qb ⊢; linarith
    have pq := to_pair px (by
      intro z
      have := parts.2.1
      rw [z, abs_zero] at this; norm_num [-abs_nonneg] at this; linarith) (by
      have := parts.1
      norm_num [-abs_nonneg] at this ⊢; linarith)
    have nk : (-k).toInt = -k.toInt := by rw [BitVec.toInt_neg, Int.bmod_eq_of_le] <;> omega
    have sc := AsIfReal.Expm1.scale_rounds (t := q) (k := -k) pq (by change 0.1 ≤ |dv q|; linarith)
      (by change |dv q| ≤ _; norm_num [-abs_nonneg]; linarith) (by rw [nk]; have := I.small; omega)
    rw [nk] at sc
    refine ⟨_, sc, ?_⟩
    change |dv q*2^(-k.toInt) - _| ≤ _
    have e2 : real n/(1 + Y) = real n/((1 + Y)*2^(-k.toInt))*2^(-k.toInt) := by field_simp
    rw [e2, ← sub_mul, abs_mul, abs_mul, abs_of_pos P, ← mul_assoc]
    gcongr

end Quotient

/-! ### Small arguments of `sigmoidf` -/

section Small
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p

set_option exponentiation.threshold 600

/-- The square of a word that is not tiny is a pair. -/
theorem square_ok {x : W} (fx : finite x) (lo : 1/2^40 ≤ |real x|) (hi : |real x| ≤ 2^20) :
    Ok (asif_df_2prod x x) ∧ dv (asif_df_2prod x x) = real x*real x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fp := (Softsign.mul_real fx fx (by
    rw [abs_mul]
    calc |real x| * |real x| ≤ 2^20*2^20 := by gcongr
      _ ≤ _ := by norm_num)).1
  have r := product_result fx fx fp
  obtain ⟨c, hc⟩ : (2^86 : ℤ) ∣ val x := by
    have l1 : 2^109 ≤ (val x).natAbs := by
      unfold real at lo
      rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T] at lo
      have : ((2^109 : ℕ) : ℝ) ≤ (val x).natAbs := le_trans (by norm_num) lo
      exact_mod_cast this
    obtain ⟨m, s, e, m1, -, -⟩ := mantissa fx
    have s2 : 86 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have : m*2^s ≤ (2^24-1)*2^85 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [← Int.natAbs_dvd_natAbs, e, Int.natAbs_pow]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 s2) m
  have eq := r.exact.mpr ⟨2^23*c*c, by rw [hc]; change _ = (2^149 : Int)*_; ring⟩
  change val x * val x = (2^149 : ℤ) * (val (fmul x x) + val (prodError x x)) at eq
  have bd := r.product.bound
  have mg := r.product.mag
  generalize round F (Product.scale F) (val x * val x).natAbs = i at bd mg
  change 2 * (val x * val x - ((2^149 : ℕ) : ℤ) * val (fmul x x)).natAbs ≤ 2^149 * spacing F.n i at bd
  have k : (val x * val x - ((2^149 : ℕ) : ℤ) * val (fmul x x)).natAbs = 2^149 * (val (prodError x x)).natAbs := by
    rw [eq, show (2^149 : ℤ) * (val (fmul x x) + val (prodError x x)) -
      ((2^149 : ℕ) : ℤ) * val (fmul x x) = (2^149 : ℤ) * val (prodError x x) by push_cast; ring,
      Int.natAbs_mul]
    rfl
  rw [k] at bd
  have two : 2 * (val (prodError x x)).natAbs ≤ spacing F.n i := by
    generalize (val (prodError x x)).natAbs = E at bd
    generalize spacing F.n i = S at bd ⊢
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.two_pow_pos 149)
  have small : 2^24 * (val (prodError x x)).natAbs ≤ (val (fmul x x)).natAbs := by
    change _ ≤ (val (mul x x)).natAbs
    rw [← mg]
    rcases Real32.spacing_le i with h | h <;> omega
  refine ⟨⟨fp, r.low, ?_⟩, ?_⟩
  · unfold real; exact natAbs_real small
  · have eqR : (val x : ℝ) * val x = 2^149 * (val (fmul x x) + val (prodError x x)) := by exact_mod_cast eq
    unfold dv real
    change (val (fmul x x) : ℝ)/2^149 + (val (prodError x x) : ℝ)/2^149 = (val x : ℝ)/2^149 * ((val x : ℝ)/2^149)
    rw [div_mul_div_comm, eqR]
    field_simp

/-- A word with a rational value. -/
theorem real_const {w : W} {q : ℚ} (h : Real32.rv w = q) : real w = (q:ℝ) := by rw [Softsign.real_rv, h]

/-- The last steps: `s + c`, rounded once. -/
theorem finish_near {s c : DF} {L : ℝ} (os : Ok s) (s1 : 2/5 ≤ dv s) (s2 : dv s ≤ 3/5) (f1 : finite c.hi)
    (f2 : finite c.lo) (ch : |real c.hi| ≤ 1/2^17) (cl : |real c.lo| ≤ L) (L1 : L ≤ 1/2^30) :
    ∃ V, Nearest V (asif_mc_rto_add3 s.hi (asif_df_2sum s.lo c.hi).hi (fadd (asif_df_2sum s.lo c.hi).lo c.lo)) ∧
      |V - (dv s + dv c)| ≤ (1 + 1/2^20)/2^24*(|real c.hi| + L) ∧
      |V - (dv s + dv c)| ≤ (1 + 1/2^20)/2^24*(1/2^40 + L) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have p := ok_parts os
  have sp := hi_pos os (by linarith)
  rw [abs_of_pos sp, abs_of_pos (by linarith : 0 < dv s)] at p
  have pair := two_pair os.lo f1 (by crunch)
  obtain ⟨o1, e1⟩ := two_real os.lo f1 (by crunch)
  have best : |real (asif_df_2sum s.lo c.hi).lo| ≤ |real c.hi| := by
    apply real_le_iff.mpr
    have := pair.near.best (fits os.lo)
    have := pair.sum
    omega
  clear pair
  generalize asif_df_2sum s.lo c.hi = S at *
  have q := ok_parts o1
  rw [e1] at q
  have t := abs_add_le (real s.lo) (real c.hi)
  have sm := o1.small
  have low : |real S.lo| ≤ 1/2^40 := by crunch
  have t2 := abs_add_le (real S.lo) (real c.lo)
  obtain ⟨f3, e3⟩ := add_real o1.lo f2 (by crunch)
  have n3 := abs_near e3
  generalize fadd S.lo c.lo = u at *
  have size (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have ub : |real u| ≤ 1/2^29 := by crunch
  have Sb : |real S.hi| ≤ 1/2^16 := by crunch
  have r := AsIf.LogTools.rto_sum os.hi o1.hi f3 (by
      have : 32*(|real S.hi| + |real u|) ≤ |real s.hi| := by rw [abs_of_pos sp]; crunch
      rw [size, size, size, ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at this
      exact_mod_cast this)
    (by intro z; unfold real at sp; rw [z] at sp; simp at sp)
    (by
      have : |real s.hi| ≤ 1 := by rw [abs_of_pos sp]; crunch
      rw [size, div_le_iff₀ T] at this
      have : ((val s.hi).natAbs : ℝ) ≤ ((2^240 : ℕ) : ℝ) := this.trans (by norm_num)
      exact_mod_cast this)
  dsimp only at r
  obtain ⟨ne, code, -⟩ := r
  have N := AsIfReal.Expm1.rounds_code (p := 0) (q := 0) ne (by rw [pow_zero, mul_one]; exact code)
  have V : ((val s.hi + val S.hi + val u : ℤ) : ℝ)/2^149*(2^0/2^0) = real s.hi + real S.hi + real u := by
    unfold real; push_cast; ring
  rw [V] at N
  have pos : 0 < real s.hi + real S.hi + real u := by
    have a := (abs_le.mp Sb).1
    have b := (abs_le.mp ub).1
    norm_num at a b p; linarith
  have diff : real s.hi + real S.hi + real u - (dv s + dv c) = real u - (real S.lo + real c.lo) := by
    unfold dv at e1 ⊢; linarith
  have h0 := abs_nonneg (real c.hi)
  have l0 := (abs_nonneg _).trans cl
  refine ⟨real s.hi + real S.hi + real u, ?_, ?_, ?_⟩
  · rcases N with N | N
    · exact N.2
    · linarith [N.1]
  · rw [diff]
    refine e3.trans ?_
    crunch
  · rw [diff]
    refine e3.trans ?_
    crunch

/-- The Taylor polynomial of the sigmoid. -/
noncomputable def taylor (X : ℝ) : ℝ := 1/2 + X/4 + X^3*(-1/48 + X^2/480 - 17*X^4/80640 + 31*X^6/1451520)

theorem taylor_near {X : ℝ} (h : |X| ≤ 1/16) : |sigmoid X - taylor X| ≤ 3/2^20*|X|^11 := by
  have a0 := abs_nonneg X
  have b := exp_bound (x := -X) (by rw [abs_neg]; exact h.trans (by norm_num)) (show 0 < 12 by norm_num)
  rw [abs_neg] at b
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = exp (-X) - ∑ m ∈ Finset.range 12, (-X)^m/(m.factorial : ℝ) := ⟨_, rfl⟩
  rw [← hρ] at b
  have e : exp (-X) = ∑ m ∈ Finset.range 12, (-X)^m/(m.factorial : ℝ) + ρ := by rw [hρ]; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e
  have p := exp_pos (-X)
  obtain ⟨R, hR⟩ : ∃ R, R = 691/159667200 - 1037/479001600*X + X^2/1555200 - 79/558835200*X^3 + 3659/146313216000*X^4 -
    5969/1609445376000*X^5 + 23/48771072000*X^6 - 97/1810626048000*X^7 + 31/5267275776000*X^8 -
    31/57940033536000*X^9 := ⟨_, rfl⟩
  have key : 1 - taylor X*(1 + exp (-X)) = -(X^11*R) - taylor X*ρ := by
    rw [e, hR]; unfold taylor; push_cast; ring
  -- Sizes.
  have pw (n : ℕ) : |X^n| ≤ (1/16)^n := by rw [abs_pow]; gcongr
  have Rb : |R| ≤ 4.6/10^6 := by
    have p1 := abs_le.mp h
    have p2 := abs_le.mp (pw 2)
    have p3 := abs_le.mp (pw 3)
    have p4 := abs_le.mp (pw 4)
    have p5 := abs_le.mp (pw 5)
    have p6 := abs_le.mp (pw 6)
    have p7 := abs_le.mp (pw 7)
    have p8 := abs_le.mp (pw 8)
    have p9 := abs_le.mp (pw 9)
    rw [hR, abs_le]
    norm_num at p1 p2 p3 p4 p5 p6 p7 p8 p9 ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2,
      p8.1, p8.2, p9.1, p9.2]
  have Tb : |taylor X| ≤ 1 := by
    have p1 := abs_le.mp h
    have p3 := abs_le.mp (pw 3)
    have p5 := abs_le.mp (pw 5)
    have p7 := abs_le.mp (pw 7)
    have p9 := abs_le.mp (pw 9)
    rw [show taylor X = 1/2 + X/4 - X^3/48 + X^5/480 - 17*X^7/80640 + 31*X^9/1451520 by unfold taylor; ring, abs_le]
    norm_num at p1 p3 p5 p7 p9 ⊢
    constructor <;> linarith [p1.1, p1.2, p3.1, p3.2, p5.1, p5.2, p7.1, p7.2, p9.1, p9.2]
  have ρb : |ρ| ≤ 1/10^8*|X|^11 := by
    refine b.trans ?_
    rw [pow_succ |X| 11, mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc |X| *(((12:ℕ).succ : ℕ)/((((12:ℕ).factorial : ℕ) : ℝ)*((12 : ℕ) : ℝ))) ≤
        1/16*(((12:ℕ).succ : ℕ)/((((12:ℕ).factorial : ℕ) : ℝ)*((12 : ℕ) : ℝ))) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have half : 1/2 ≤ 1 + exp (-X) - 1 := by
    have := add_one_le_exp (-X)
    have := (abs_le.mp h).2
    linarith
  have D : 0 < 1 + exp (-X) := by linarith
  rw [sigmoid_def, show (1 + exp (-X))⁻¹ - taylor X = (1 - taylor X*(1 + exp (-X)))/(1 + exp (-X)) by field_simp,
    abs_div, abs_of_pos D, div_le_iff₀ D, key]
  have X11 : 0 ≤ |X|^11 := by positivity
  have t1 : |X^11*R| ≤ |X|^11*(4.6/10^6) := by rw [abs_mul, abs_pow]; gcongr
  have t2 : |taylor X*ρ| ≤ 1*(1/10^8*|X|^11) := by rw [abs_mul]; gcongr
  have t3 := abs_sub (-(X^11*R)) (taylor X*ρ)
  rw [abs_neg] at t3
  have dn : 1.93 ≤ 1 + exp (-X) := by
    have := add_one_le_exp (-X)
    have := (abs_le.mp h).2
    norm_num at this ⊢; linarith
  have : 3/2^20*|X|^11*1.93 ≤ 3/2^20*|X|^11*(1 + exp (-X)) := by gcongr
  norm_num [-abs_mul, -abs_neg] at t1 t2 t3 this ⊢; linarith

/-- The polynomial of the C function in `z = x^2`. -/
def smallPoly (x2 : DF) : DF :=
  asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) (asif_df_mul (asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32)
    (fmul x2.hi (fmaf x2.hi 0x37b327a4#32 0xb95d0dd1#32))) x2)

theorem small_eq (x : W) : small x =
    let s := asif_df_2sum 0x3f000000#32 (fmul x 0x3e800000#32)
    let c := asif_df_mul (smallPoly (asif_df_2prod x x)) (asif_df_mul_f (asif_df_2prod x x) x)
    asif_mc_rto_add3 s.hi (asif_df_2sum s.lo c.hi).hi (fadd (asif_df_2sum s.lo c.hi).lo c.lo) := rfl

set_option maxHeartbeats 1000000 in
theorem smallPoly_near {t : DF} (o : Ok t) (z0 : 0 < dv t) (z1 : dv t ≤ 1/2^8) :
    Ok (smallPoly t) ∧ |dv (smallPoly t) - (-1/48 + dv t/480 - 17*dv t^2/80640 + 31*dv t^3/1451520)| ≤ 1/3/2^48 := by
  unfold smallPoly
  have c9 : real 0x37b327a4#32 = 2935273/2^37 := (real_const (q := 2935273/2^37) (by decide +kernel)).trans (by norm_num)
  have c7 : real 0xb95d0dd1#32 = -14486993/2^36 := (real_const (q := -14486993/2^36) (by decide +kernel)).trans (by norm_num)
  have c5 : real 0x3b088889#32 = 8947849/2^32 := (real_const (q := 8947849/2^32) (by decide +kernel)).trans (by norm_num)
  have c5' : real 0xaeeeeeef#32 = -15658735/2^57 := (real_const (q := -15658735/2^57) (by decide +kernel)).trans (by norm_num)
  have c3 : real 0xbcaaaaab#32 = -11184811/2^29 := (real_const (q := -11184811/2^29) (by decide +kernel)).trans (by norm_num)
  have c3' : real 0x302aaaab#32 = 11184811/2^54 := (real_const (q := 11184811/2^54) (by decide +kernel)).trans (by norm_num)
  have f9 : finite 0x37b327a4#32 := by unfold finite; decide
  have f7 : finite 0xb95d0dd1#32 := by unfold finite; decide
  have f5 : finite 0x3b088889#32 := by unfold finite; decide
  have f5' : finite 0xaeeeeeef#32 := by unfold finite; decide
  have f3 : finite 0xbcaaaaab#32 := by unfold finite; decide
  have f3' : finite 0x302aaaab#32 := by unfold finite; decide
  have p := ok_parts o
  have hp := hi_pos o z0
  rw [abs_of_pos hp, abs_of_pos z0] at p
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨z, hz⟩ : ∃ z, z = dv t := ⟨_, rfl⟩
  have near : |real t.hi - z| ≤ 1/2^23*z := by
    rw [show real t.hi - z = -real t.lo by rw [hz]; unfold dv; ring, abs_neg, hz]; exact p3
  rw [← hz] at z0 z1 p1 p2 p3 ⊢
  obtain ⟨H, hH⟩ : ∃ H, H = real t.hi := ⟨_, rfl⟩
  rw [← hH] at hp p1 p2 near
  have H1 : H ≤ 1.001/2^8 := by norm_num at p1 z1 ⊢; linarith
  -- The two words at the end.
  have m1 : |H*(2935273/2^37)| ≤ 1/2^23 := by
    rw [abs_of_pos (by positivity)]
    calc H*(2935273/2^37) ≤ 1.001/2^8*(2935273/2^37) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨g1, e1⟩ := fma_real o.hi f9 f7 (by
    rw [← hH, c9, c7]
    have := abs_le.mp m1
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2])
  rw [← hH, c9, c7] at e1
  have pb : |H*(2935273/2^37) + -14486993/2^36| ≤ 2.12/10^4 := by
    have := abs_le.mp m1
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
  have n1 := abs_near e1
  generalize fmaf t.hi 0x37b327a4#32 0xb95d0dd1#32 = w at *
  have w1 : |real w| ≤ 2.13/10^4 := by norm_num [-abs_mul, -abs_nonneg] at n1 pb ⊢; linarith
  have w2 : |real w - (H*(2935273/2^37) + -14486993/2^36)| ≤ 1.3/10^11 := by
    norm_num [-abs_mul, -abs_nonneg] at e1 pb ⊢; linarith
  have m2 : |H*real w| ≤ 8.4/10^7 := by
    rw [abs_mul, abs_of_pos hp]
    calc H*|real w| ≤ 1.001/2^8*(2.13/10^4) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨g2, e2⟩ := Softsign.mul_real o.hi g1 (by rw [← hH]; exact m2.trans (by norm_num))
  rw [← hH] at e2
  have n2 := abs_near e2
  generalize fmul t.hi w = m at *
  have mb : |real m| ≤ 8.5/10^7 := by norm_num [-abs_mul, -abs_nonneg] at n2 m2 ⊢; linarith
  -- The coefficient of `x^5`.
  have sum5 : 0.00208 ≤ real 0x3b088889#32 + real m := by
    rw [c5]; have := (abs_le.mp mb).1; norm_num at this ⊢; linarith
  obtain ⟨o5, q, q1, -, q3, e5⟩ := addf_real (r := DF.mk 0x3b088889#32 0xaeeeeeef#32) (q := m) f5 f5'
    (by rw [c5, c5']; norm_num [abs_of_pos, abs_of_neg]) g2
    (by dsimp only; rw [c5]; norm_num [abs_of_pos, -abs_nonneg] at mb ⊢; linarith)
    (by
      dsimp only; rw [c5] at sum5 ⊢
      rw [abs_of_pos (by norm_num : (0:ℝ) < 8947849/2^32), abs_of_pos (by linarith : 0 < 8947849/2^32 + real m)]
      norm_num at sum5 ⊢; linarith)
  dsimp only at e5 q3
  have v5 : dv (DF.mk 0x3b088889#32 0xaeeeeeef#32) = 8947849/2^32 + -15658735/2^57 := by
    unfold dv; dsimp only; rw [c5, c5']
  rw [v5, c5'] at e5
  rw [c5] at q3
  have e5 : |dv (asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32) m) - (8947849/2^32 + -15658735/2^57 + real m)| ≤
      5.8/10^17 := by
    have q4 : |8947849/2^32 + real m| ≤ 0.0021 := by
      have := abs_le.mp mb
      rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
    norm_num [-abs_mul, -abs_nonneg] at q3 q4 e5 ⊢
    linarith
  generalize asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32) m = P at *
  have Pd := abs_le.mp e5
  have mb' := abs_le.mp mb
  have P0 : 0.002 ≤ dv P := by norm_num at Pd mb' ⊢; linarith [Pd.1, mb'.1]
  have P1 : dv P ≤ 0.0021 := by norm_num at Pd mb' ⊢; linarith [Pd.2, mb'.2]
  have pp := ok_parts o5
  have hP := hi_pos o5 (by linarith)
  rw [abs_of_pos hP, abs_of_pos (by linarith : 0 < dv P)] at pp
  -- Times `z`.
  obtain ⟨g3, g4, h3, h4, e6⟩ := df_mul_crude (r := P) (s := t) (D := 1.001/2^8) o5
    (by rw [abs_of_pos hP]; have := pp.2.1; norm_num at this P0 ⊢; linarith)
    (by rw [abs_of_pos hP]; have := pp.1; norm_num at this P1 ⊢; linarith) (by norm_num) (by norm_num) o.hi o.lo
    (by rw [← hH, abs_of_pos hp]; exact H1) (by norm_num at p3 z1 ⊢; linarith)
  rw [abs_of_pos hP] at h3 h4 e6
  rw [← hz] at e6
  have Ph : real P.hi ≤ 0.00211 := by have := pp.1; norm_num at this P1 ⊢; linarith
  generalize asif_df_mul P t = Q at *
  -- The coefficient of `x^3`.
  have v3 : dv (DF.mk 0xbcaaaaab#32 0x302aaaab#32) = -11184811/2^29 + 11184811/2^54 := by
    unfold dv; dsimp only; rw [c3, c3']
  have Qh : |real Q.hi| ≤ 8.3/10^6 := by norm_num [-abs_nonneg] at h3 Ph ⊢; linarith
  have Ql : |real Q.lo| ≤ 4/10^12 := by norm_num [-abs_nonneg] at h4 Ph ⊢; linarith
  have big : 0.0208 ≤ |real 0xbcaaaaab#32 + real Q.hi| := by
    rw [c3]
    have := abs_le.mp Qh
    refine le_trans ?_ (neg_le_abs _)
    norm_num at this ⊢; linarith [this.2]
  have top : |real 0xbcaaaaab#32 + real Q.hi| ≤ 0.0209 := by
    rw [c3]
    have := abs_le.mp Qh
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
  obtain ⟨o7, e7⟩ := Asin.df_add_real (r := DF.mk 0xbcaaaaab#32 0x302aaaab#32) (s := Q) (L := 6.3/10^10) f3 f3' g3 g4
    (by dsimp only; rw [c3', abs_of_pos (by norm_num)]; norm_num [-abs_nonneg] at Ql ⊢; linarith)
    (by dsimp only; norm_num [-abs_nonneg] at big ⊢; linarith)
    (by dsimp only; rw [c3, abs_of_neg (by norm_num)]; norm_num [-abs_nonneg] at Qh ⊢; linarith)
  dsimp only at e7
  rw [v3] at e7
  refine ⟨o7, ?_⟩
  -- Collect.
  have k1 : |real m - (z*(-17/80640) + z*(z*(31/1451520)))| ≤ 2.1/10^13 := by
    have a1 : |H*(real w - (H*(2935273/2^37) + -14486993/2^36))| ≤ 1.001/2^8*(1.3/10^11) := by
      rw [abs_mul, abs_of_pos hp]; gcongr
    have a2 : |(H - z)*(-14486993/2^36)| ≤ 1/2^23*(1/2^8)*(2.11/10^4) := by
      rw [abs_mul]
      have : |H - z| ≤ 1/2^23*(1/2^8) := near.trans (by gcongr)
      gcongr
      norm_num [abs_of_neg]
    have a3 : |(H - z)*((H + z)*(2935273/2^37))| ≤ 1/2^23*(1/2^8)*(1/2^22) := by
      rw [abs_mul]
      have : |H - z| ≤ 1/2^23*(1/2^8) := near.trans (by gcongr)
      gcongr
      rw [abs_of_pos (by positivity)]
      calc (H + z)*(2935273/2^37) ≤ (1.001/2^8 + 1/2^8)*(2935273/2^37) := by gcongr
        _ ≤ _ := by norm_num
    have a4 : |z*(-14486993/2^36 - -17/80640)| ≤ 1/2^8*(2/10^12) := by
      rw [abs_mul, abs_of_pos z0]; gcongr; norm_num [abs_le]
    have a5 : |z*(z*(2935273/2^37 - 31/1451520))| ≤ 1/2^8*(1/2^8*(5/10^13)) := by
      rw [abs_mul, abs_mul, abs_of_pos z0]; gcongr; norm_num [abs_le]
    have split : real m - (z*(-17/80640) + z*(z*(31/1451520))) = (real m - H*real w) +
        H*(real w - (H*(2935273/2^37) + -14486993/2^36)) + (H - z)*(-14486993/2^36) + (H - z)*((H + z)*(2935273/2^37)) +
        z*(-14486993/2^36 - -17/80640) + z*(z*(2935273/2^37 - 31/1451520)) := by ring
    rw [split]
    have a0 := abs_le.mp e2
    have a1 := abs_le.mp a1
    have a2 := abs_le.mp a2
    have a3 := abs_le.mp a3
    have a4 := abs_le.mp a4
    have a5 := abs_le.mp a5
    clear split
    rw [abs_le]
    constructor <;> norm_num [-abs_mul, -abs_nonneg] at a0 a1 a2 a3 a4 a5 m2 ⊢ <;>
      linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]
  have k2 : |dv P - (1/480 + (z*(-17/80640) + z*(z*(31/1451520))))| ≤ 2.2/10^13 := by
    have k1 := abs_le.mp k1
    rw [abs_le]; constructor <;> norm_num at Pd k1 ⊢ <;> linarith [Pd.1, Pd.2, k1.1, k1.2]
  have k3 : |z*(dv P - (1/480 + (z*(-17/80640) + z*(z*(31/1451520)))))| ≤ 1/2^8*(2.2/10^13) := by
    rw [abs_mul, abs_of_pos z0]; gcongr
  have split : dv (asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) Q) -
      (-1/48 + z/480 - 17*z^2/80640 + 31*z^3/1451520) =
      (dv (asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) Q) - (-11184811/2^29 + 11184811/2^54 + dv Q)) +
      (dv Q - dv P*z) + z*(dv P - (1/480 + (z*(-17/80640) + z*(z*(31/1451520))))) +
      (-11184811/2^29 + 11184811/2^54 + 1/48) := by ring
  rw [split]
  have e6 := abs_le.mp e6
  have e7 := abs_le.mp e7
  have k3 := abs_le.mp k3
  clear split
  rw [abs_le]
  constructor <;> norm_num [-abs_nonneg] at e6 e7 k3 Ph top ⊢ <;>
    linarith [e6.1, e6.2, e7.1, e7.2, k3.1, k3.2]

/-- The first two terms are exact. -/
theorem start_real {x : W} (fx : finite x) (lo : 1/2^30 ≤ |real x|) (hi : |real x| ≤ 1/16) :
    Ok (asif_df_2sum 0x3f000000#32 (fmul x 0x3e800000#32)) ∧
      dv (asif_df_2sum 0x3f000000#32 (fmul x 0x3e800000#32)) = 1/2 + real x/4 := by
  obtain ⟨f1, e1⟩ := mul_two (k := -2) (w := 0x3e800000#32) fx (by unfold finite; decide) (by decide +kernel)
    (le_trans (by norm_num) lo) (hi.trans (by norm_num)) (by norm_num) (by norm_num)
  have h : real 0x3f000000#32 = 1/2 := (real_const (q := 1/2) (by decide +kernel)).trans (by norm_num)
  have e1 : real (fmul x 0x3e800000#32) = real x/4 := by rw [e1]; norm_num [zpow_neg]; ring
  obtain ⟨o, e⟩ := two_real (a := 0x3f000000#32) (by unfold finite; decide) f1 (by
    rw [h, e1, abs_div (real x)]; norm_num [-abs_nonneg] at hi ⊢; linarith)
  exact ⟨o, by rw [e, h, e1]⟩

theorem taylor_split (X c : ℝ) : 1/2 + X/4 + c - taylor X =
    c - X^3*(-1/48 + X*X/480 - 17*(X*X)^2/80640 + 31*(X*X)^3/1451520) := by unfold taylor; ring

/-- **The result for `2^-11 ≤ |x| < 1/16`.** -/
theorem small_value {x : W} (fx : finite x) (lo : 1/2^12 ≤ |real x|) (hi : |real x| ≤ 1/16) :
    ∃ V, Nearest V (small x) ∧ |V - sigmoid (real x)| ≤ 3/2^61 := by
  obtain ⟨os, es⟩ := start_real fx (le_trans (by norm_num) lo) hi
  obtain ⟨o2, e2⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have ax := abs_le.mp hi
  have A0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have sq : real x*real x = |real x| * |real x| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have z0 : 1/2^24 ≤ real x*real x := by
    rw [sq]
    calc (1:ℝ)/2^24 = 1/2^12*(1/2^12) := by norm_num
      _ ≤ _ := by gcongr
  have z1 : real x*real x ≤ 1/2^8 := by
    rw [sq]
    calc |real x| * |real x| ≤ 1/16*(1/16) := by gcongr
      _ = _ := by norm_num
  obtain ⟨op, ep⟩ := smallPoly_near o2 (by rw [e2]; linarith) (by rw [e2]; exact z1)
  rw [e2] at ep
  have p2 := ok_parts o2
  have h2 := hi_pos o2 (by rw [e2]; linarith)
  rw [abs_of_pos h2, abs_of_pos (by rw [e2]; linarith : 0 < dv (asif_df_2prod x x)), e2] at p2
  -- The cube.
  have c0 : |real (asif_df_2prod x x).hi*real x| ≤ 1.001*|real x|^3 := by
    rw [abs_mul, abs_of_pos h2]
    calc real (asif_df_2prod x x).hi*|real x| ≤ (1 + 1/2^23)*(real x*real x)*|real x| := by gcongr; exact p2.1
      _ = (1 + 1/2^23)*|real x|^3 := by rw [sq]; ring
      _ ≤ _ := by gcongr; norm_num
  have c1 : 0.999*|real x|^3 ≤ |real (asif_df_2prod x x).hi*real x| := by
    rw [abs_mul, abs_of_pos h2]
    calc _ ≤ (1 - 1/2^23)*|real x|^3 := by gcongr; norm_num
      _ = (1 - 1/2^23)*(real x*real x)*|real x| := by rw [sq]; ring
      _ ≤ _ := by gcongr; exact p2.2.1
  have a3 : |real x|^3 ≤ 1/2^12 := by
    calc |real x|^3 ≤ (1/16)^3 := by gcongr
      _ = _ := by norm_num
  have a3' : 1/2^36 ≤ |real x|^3 := by
    calc (1:ℝ)/2^36 = (1/2^12)^3 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨⟨_, pc⟩, -, ec⟩ := mulf_real o2 fx (by norm_num [-abs_mul] at c0 a3 ⊢; linarith)
    (by norm_num [-abs_mul] at c1 a3' ⊢; linarith)
  have oc := (ok_of_pair pc).1
  rw [e2, show real x*real x*real x = real x^3 by ring] at ec
  rw [small_eq]
  dsimp only
  generalize asif_df_mul_f (asif_df_2prod x x) x = C at *
  generalize smallPoly (asif_df_2prod x x) = P at *
  obtain ⟨G, hG⟩ : ∃ G, G = -1/48 + real x*real x/480 - 17*(real x*real x)^2/80640 + 31*(real x*real x)^3/1451520 :=
    ⟨_, rfl⟩
  rw [← hG] at ep
  have X3 : |real x^3| = |real x|^3 := abs_pow _ _
  have G0 : |G| ≤ 0.0209 := by
    have q2 : (real x*real x)^2 ≤ (1/2^8)^2 := by gcongr
    have q3 : (real x*real x)^3 ≤ (1/2^8)^3 := by gcongr
    have q2' : 0 ≤ (real x*real x)^2 := by positivity
    have q3' : 0 ≤ (real x*real x)^3 := by positivity
    rw [hG, abs_le]; constructor <;> norm_num at q2 q3 z1 ⊢ <;> linarith
  have G1 : 0.0208 ≤ |G| := by
    have q2 : (real x*real x)^2 ≤ (1/2^8)^2 := by gcongr
    have q3 : (real x*real x)^3 ≤ (1/2^8)^3 := by gcongr
    have q2' : 0 ≤ (real x*real x)^2 := by positivity
    refine le_trans ?_ (neg_le_abs _)
    rw [hG]; norm_num at q2 q3 z1 ⊢; linarith
  have Cn := abs_near ec
  rw [X3] at Cn
  have Cm := abs_near (x := real x^3) (y := dv C) (le_of_eq_of_le (abs_sub_comm _ _) ec)
  rw [X3] at Cm
  have pC := ok_parts oc
  have pP := ok_parts op
  have Pn := abs_near ep
  have Pm := abs_near (x := G) (y := dv P) (le_of_eq_of_le (abs_sub_comm _ _) ep)
  have Ch : |real C.hi| ≤ 1.01*|real x|^3 := by
    have := pC.1; norm_num [-abs_mul, -abs_nonneg] at this Cn c0 ⊢; linarith
  have Ch' : 0.99*|real x|^3 ≤ |real C.hi| := by
    have := pC.2.1; norm_num [-abs_mul, -abs_nonneg] at this Cm c0 ⊢; linarith
  have Ph : |real P.hi| ≤ 0.021 := by
    have := pP.1; norm_num [-abs_nonneg] at this Pn G0 ⊢; linarith
  have Ph' : 0.0207 ≤ |real P.hi| := by
    have := pP.2.1; norm_num [-abs_nonneg] at this Pm G1 ⊢; linarith
  have M : |real P.hi*real C.hi| ≤ 0.0213*|real x|^3 := by
    rw [abs_mul]
    calc |real P.hi| * |real C.hi| ≤ 0.021*(1.01*|real x|^3) := by gcongr
      _ ≤ _ := by have := pow_nonneg A0.le 3; norm_num; linarith
  have M' : 0.02*|real x|^3 ≤ |real P.hi*real C.hi| := by
    rw [abs_mul]
    calc 0.02*|real x|^3 ≤ 0.0207*(0.99*|real x|^3) := by have := pow_nonneg A0.le 3; norm_num; linarith
      _ ≤ _ := by gcongr
  obtain ⟨ok, ek⟩ := Hypot1.df_mul_real op.hi op.lo oc.hi oc.lo
    (op.small.trans (by gcongr; norm_num)) (oc.small.trans (by gcongr; norm_num))
    (by norm_num [-abs_mul] at M a3 ⊢; linarith) (by norm_num [-abs_mul] at M' a3' ⊢; linarith)
  generalize asif_df_mul P C = K at *
  -- The correction against the polynomial.
  have near : |dv K - real x^3*G| ≤ 0.6/2^60 := by
    have t1 : |dv P*(dv C - real x^3)| ≤ 0.021*(2.01/2^48*|real x|^3) := by
      rw [abs_mul]
      have : |dv P| ≤ 0.021 := by norm_num [-abs_nonneg] at Pn G0 ⊢; linarith
      have : |dv C - real x^3| ≤ 2.01/2^48*|real x|^3 := by norm_num [-abs_mul, -abs_nonneg] at ec c0 ⊢; linarith
      gcongr
    have t2 : |real x^3*(dv P - G)| ≤ |real x|^3*(1/3/2^48) := by rw [abs_mul, X3]; gcongr
    have a := abs_add_le (dv K - dv P*dv C) (dv P*(dv C - real x^3) + real x^3*(dv P - G))
    have b := abs_add_le (dv P*(dv C - real x^3)) (real x^3*(dv P - G))
    rw [show dv K - dv P*dv C + (dv P*(dv C - real x^3) + real x^3*(dv P - G)) = dv K - real x^3*G by ring] at a
    norm_num [-abs_mul, -abs_nonneg] at a b t1 t2 ek M a3 ⊢; linarith
  have pK := ok_parts ok
  have Kn := abs_near near
  have KG : |real x^3*G| ≤ 0.0209*|real x|^3 := by
    rw [abs_mul, X3, mul_comm]; gcongr
  have Kh : |dv K| ≤ 0.0000052 := by norm_num [-abs_mul, -abs_nonneg] at Kn KG a3 ⊢; linarith
  obtain ⟨V, N, -, near2⟩ := finish_near (L := 1/2^40) os (by rw [es]; linarith) (by rw [es]; linarith) ok.hi ok.lo
    (by have := pK.1; norm_num [-abs_nonneg] at this Kh ⊢; linarith)
    (by have := pK.2.2; norm_num [-abs_nonneg] at this Kh ⊢; linarith) (by norm_num)
  refine ⟨V, N, ?_⟩
  have T := taylor_near hi
  have a11 : |real x|^11 ≤ (1/16)^11 := by gcongr
  have s := taylor_split (real x) (dv K)
  rw [← hG] at s
  rw [es] at near2
  have a := abs_add_le (V - (1/2 + real x/4 + dv K)) (dv K - real x^3*G)
  have b := abs_sub (V - (1/2 + real x/4 + dv K) + (dv K - real x^3*G)) (sigmoid (real x) - taylor (real x))
  rw [show V - (1/2 + real x/4 + dv K) + (dv K - real x^3*G) - (sigmoid (real x) - taylor (real x)) =
    V - sigmoid (real x) by rw [← s]; ring] at b
  norm_num [-abs_mul, -abs_nonneg] at a b near near2 T a11 ⊢; linarith

end Small

/-! ### Very small arguments: no midpoint lies between the computed sum and the sigmoid -/

section Tiny
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p

theorem cut_grid {i : ℕ} (h : 2/5 ≤ cut i) : ∃ n : ℤ, cut i = n/2^26 := by
  obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
  have c : cut i = ((2*M+1 : ℕ) : ℝ)*2^E/2^150 := by unfold cut; rw [em]; push_cast; ring
  have e : 124 ≤ E := by
    by_contra lt
    have a : ((2*M+1 : ℕ) : ℝ) ≤ 2^25 := by
      have : 2*M+1 ≤ 2^25 := by omega
      exact_mod_cast this
    have b : (2:ℝ)^E ≤ 2^123 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : cut i ≤ 2^25*2^123/2^150 := by rw [c]; gcongr
    norm_num at this h; linarith
  refine ⟨((2*M+1)*2^(E-124) : ℕ), ?_⟩
  rw [c, show (2:ℝ)^E = 2^(E-124)*2^124 by rw [← pow_add]; congr 1; omega]
  push_cast
  field_simp

/-- Two numbers on the same side of every midpoint. -/
theorem nearest_same {V Y : ℝ} {w : W} (N : Nearest V w)
    (h : ∀ i, (cut i < V ∧ cut i < Y) ∨ (V < cut i ∧ Y < cut i)) : Nearest Y w := by
  refine ⟨N.1, fun i hi => ?_⟩
  rw [N.2 i hi]
  rcases h i with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c)
    · linarith
    · linarith [c.1]
    · linarith
    · linarith [c.1]

/-- `V` and `Y` are both in the same open interval of length `1/2^h` next to the multiple `S` of `1/2^h`. -/
theorem same_side {V Y S : ℝ} {h : ℕ} {c : ℤ} {w : W} (N : Nearest V w) (hh : 26 ≤ h) (hS : S = c/2^h) (S0 : 0.45 ≤ S)
    (near : (S - 1/2^h < V ∧ V < S ∧ S - 1/2^h < Y ∧ Y < S) ∨ (S < V ∧ V < S + 1/2^h ∧ S < Y ∧ Y < S + 1/2^h)) :
    Nearest Y w := by
  have P : (0:ℝ) < 2^h := by positivity
  have small : 1/(2:ℝ)^h ≤ 1/2^26 := by gcongr; norm_num
  refine nearest_same N fun i => ?_
  by_cases low : cut i < 2/5
  · left
    have small := small.trans (show (1:ℝ)/2^26 ≤ 1/1000 by norm_num)
    rcases near with n | n <;> constructor <;> linarith [n.1, n.2.1, n.2.2.1, n.2.2.2]
  obtain ⟨n, hn⟩ := cut_grid (not_lt.mp low)
  have e : cut i = ((n*2^(h-26) : ℤ) : ℝ)/2^h := by
    rw [hn, show (2:ℝ)^h = 2^(h-26)*2^26 by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  generalize n*2^(h-26) = m at e
  have lo {a b : ℤ} (h1 : a ≤ b) : (a:ℝ)/2^h ≤ b/2^h := by
    have : (a:ℝ) ≤ b := by exact_mod_cast h1
    gcongr
  rcases near with near | near
  · rcases lt_or_ge m c with l | l
    · have := lo (show m ≤ c - 1 by omega)
      rw [← e] at this; push_cast at this
      rw [sub_div, ← hS] at this
      left; constructor <;> linarith [near.1, near.2.2.1]
    · have := lo l
      rw [← e, ← hS] at this
      right; constructor <;> linarith [near.2.1, near.2.2.2]
  · rcases lt_or_ge c m with l | l
    · have := lo (show c + 1 ≤ m by omega)
      rw [← e] at this; push_cast at this
      rw [add_div, ← hS] at this
      right; constructor <;> linarith [near.2.1, near.2.2.2]
    · have := lo l
      rw [← e, ← hS] at this
      left; constructor <;> linarith [near.1, near.2.2.1]

/-- The sigmoid near 0. -/
theorem sigmoid_side {X : ℝ} (h : |X| ≤ 1/2^10) : |sigmoid X - (1/2 + X/4) + X^3/48| ≤ 1/2^10*|X|^3 := by
  have T := taylor_near (h.trans (by norm_num))
  have A := abs_nonneg X
  have p3 : 0 ≤ |X|^3 := by positivity
  have a11 : |X|^11 ≤ 1/2^80*|X|^3 := by
    calc |X|^11 = |X|^8*|X|^3 := by ring
      _ ≤ (1/2^10)^8*|X|^3 := by gcongr
      _ = _ := by norm_num
  have q : |X^3*(X^2/480 - 17*X^4/80640 + 31*X^6/1451520)| ≤ |X|^3*(1/2^20) := by
    rw [abs_mul, abs_pow]
    have b2 : |X^2| ≤ (1/2^10)^2 := by rw [abs_pow]; gcongr
    have b4 : |X^4| ≤ (1/2^10)^4 := by rw [abs_pow]; gcongr
    have b6 : |X^6| ≤ (1/2^10)^6 := by rw [abs_pow]; gcongr
    have b2 := abs_le.mp b2
    have b4 := abs_le.mp b4
    have b6 := abs_le.mp b6
    gcongr
    rw [abs_le]; constructor <;> norm_num at b2 b4 b6 ⊢ <;> linarith [b2.1, b2.2, b4.1, b4.2, b6.1, b6.2]
  have a := abs_add_le (sigmoid X - taylor X) (X^3*(X^2/480 - 17*X^4/80640 + 31*X^6/1451520))
  rw [show sigmoid X - taylor X + X^3*(X^2/480 - 17*X^4/80640 + 31*X^6/1451520) =
    sigmoid X - (1/2 + X/4) + X^3/48 by unfold taylor; ring] at a
  norm_num [-abs_mul, -abs_nonneg] at a T q a11 ⊢; linarith

/-- **The computed sum for `2^-24 ≤ |x| < 2^-11`.** -/
theorem tiny_value {x : W} (fx : finite x) (lo : 1/2^24 ≤ |real x|) (hi : |real x| ≤ 1/2^10) :
    ∃ V, Nearest V (small x) ∧ |V - (1/2 + real x/4) + real x^3/48| ≤ 1/2^10*|real x|^3 := by
  obtain ⟨os, es⟩ := start_real fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨o2, e2⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have ax := abs_le.mp hi
  have A0 : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have sq : real x*real x = |real x| * |real x| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have z0 : 0 < real x*real x := by rw [sq]; positivity
  have z1 : real x*real x ≤ 1/2^20 := by
    rw [sq]
    calc |real x| * |real x| ≤ 1/2^10*(1/2^10) := by gcongr
      _ = _ := by norm_num
  obtain ⟨op, ep⟩ := smallPoly_near o2 (by rw [e2]; exact z0) (by rw [e2]; exact z1.trans (by norm_num))
  rw [e2] at ep
  have p2 := ok_parts o2
  have h2 := hi_pos o2 (by rw [e2]; exact z0)
  rw [abs_of_pos h2, abs_of_pos (by rw [e2]; exact z0 : 0 < dv (asif_df_2prod x x)), e2] at p2
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = |real x|^3 := ⟨_, rfl⟩
  have c0 : |real (asif_df_2prod x x).hi*real x| ≤ 1.0000002*a3 := by
    rw [abs_mul, abs_of_pos h2]
    calc real (asif_df_2prod x x).hi*|real x| ≤ (1 + 1/2^23)*(real x*real x)*|real x| := by gcongr; exact p2.1
      _ = (1 + 1/2^23)*a3 := by rw [sq, ha3]; ring
      _ ≤ _ := by rw [ha3]; gcongr; norm_num
  have a30 : 1/2^72 ≤ a3 := by
    rw [ha3]
    calc (1:ℝ)/2^72 = (1/2^24)^3 := by norm_num
      _ ≤ _ := by gcongr
  have a31 : a3 ≤ 1/2^30 := by
    rw [ha3]
    calc |real x|^3 ≤ (1/2^10)^3 := by gcongr
      _ = _ := by norm_num
  obtain ⟨g1, g2, h3, h4, ec⟩ := mulf_crude o2 fx (by norm_num [-abs_mul] at c0 a31 ⊢; linarith)
  rw [e2, show real x*real x*real x = real x^3 by ring] at ec
  rw [small_eq]
  dsimp only
  generalize asif_df_mul_f (asif_df_2prod x x) x = C at *
  generalize smallPoly (asif_df_2prod x x) = P at *
  have Pc : |dv P + 1/48| ≤ 1/2^28 := by
    have q2 : (real x*real x)^2 ≤ (1/2^20)^2 := by gcongr
    have q3 : (real x*real x)^3 ≤ (1/2^20)^3 := by gcongr
    have q2' : 0 ≤ (real x*real x)^2 := by positivity
    have q3' : 0 ≤ (real x*real x)^3 := by positivity
    have := abs_le.mp ep
    rw [abs_le]; constructor <;> norm_num at q2 q3 z1 this ⊢ <;> linarith [this.1, this.2]
  have Pb : |dv P| ≤ 0.0209 := by
    have := abs_le.mp Pc
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
  have Pb' : 0.0208 ≤ |dv P| := by
    have := abs_le.mp Pc
    refine le_trans ?_ (neg_le_abs _)
    norm_num at this ⊢; linarith [this.2]
  have pP := ok_parts op
  have Ph : |real P.hi| ≤ 0.021 := by have := pP.1; norm_num [-abs_nonneg] at this Pb ⊢; linarith
  have Ph' : 0.02 ≤ |real P.hi| := by have := pP.2.1; norm_num [-abs_nonneg] at this Pb' ⊢; linarith
  obtain ⟨k1, k2, h5, h6, ek⟩ := df_mul_crude (r := P) (s := C) (D := 1/2^40 + 1.01*a3) op
    (le_trans (by norm_num) Ph') (Ph.trans (by norm_num)) (by linarith) (by norm_num at a31 ⊢; linarith) g1 g2
    (by norm_num [-abs_mul] at h3 c0 a30 ⊢; linarith) (by norm_num [-abs_mul] at h4 c0 a30 ⊢; linarith)
  have PD : |real P.hi| *(1/2^40 + 1.01*a3) ≤ 0.021*(1/2^40 + 1.01*a3) := by
    have : 0 ≤ 1/2^40 + 1.01*a3 := by linarith
    gcongr
  generalize asif_df_mul P C = K at *
  have X3 : |real x^3| = a3 := by rw [ha3]; exact abs_pow _ _
  have near : |dv K + real x^3/48| ≤ 1/2^11*a3 := by
    have t1 : |dv P*(dv C - real x^3)| ≤ 0.0209*(1/2^40*a3) := by
      rw [abs_mul]
      have : |dv C - real x^3| ≤ 1/2^40*a3 := by norm_num [-abs_mul, -abs_nonneg] at ec c0 a30 ⊢; linarith
      gcongr
    have t2 : |real x^3*(dv P + 1/48)| ≤ a3*(1/2^28) := by rw [abs_mul, X3]; gcongr
    have a := abs_add_le (dv K - dv P*dv C) (dv P*(dv C - real x^3) + real x^3*(dv P + 1/48))
    have b := abs_add_le (dv P*(dv C - real x^3)) (real x^3*(dv P + 1/48))
    rw [show dv K - dv P*dv C + (dv P*(dv C - real x^3) + real x^3*(dv P + 1/48)) = dv K + real x^3/48 by ring] at a
    norm_num [-abs_mul, -abs_nonneg] at a b t1 t2 ek PD a30 ⊢; linarith
  have Kb : |dv K| ≤ 0.022*a3 := by
    have a := abs_sub (dv K + real x^3/48) (real x^3/48)
    rw [add_sub_cancel_right, abs_div, X3] at a
    norm_num [-abs_nonneg] at a near ⊢; linarith
  have Kh : |real K.hi| ≤ |dv K| + |real K.lo| := by
    have a := abs_sub (dv K) (real K.lo)
    rwa [show dv K - real K.lo = real K.hi by unfold dv; ring] at a
  obtain ⟨V, N, near2, -⟩ := finish_near (L := 1/2^21*(0.021*(1/2^40 + 1.01*a3))) os (by rw [es]; linarith)
    (by rw [es]; linarith) k1 k2
    (by norm_num [-abs_nonneg, -abs_mul] at Kh h6 PD Kb a31 ⊢; linarith) (by norm_num [-abs_nonneg, -abs_mul] at h6 PD ⊢; linarith)
    (by norm_num at a31 ⊢; linarith)
  refine ⟨V, N, ?_⟩
  rw [es] at near2
  have a := abs_add_le (V - (1/2 + real x/4 + dv K)) (dv K + real x^3/48)
  rw [show V - (1/2 + real x/4 + dv K) + (dv K + real x^3/48) = V - (1/2 + real x/4) + real x^3/48 by ring] at a
  rw [← ha3]
  norm_num [-abs_mul, -abs_nonneg] at a near near2 Kh h6 PD Kb a30 ⊢; linarith

/-- **`2^-24 ≤ |x| < 2^-11`.** -/
theorem tiny_rounds {x : W} (fx : finite x) (h1 : 0x33800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x3a000000) :
    Nearest (sigmoid (real x)) (small x) := by
  obtain ⟨g, s, hg, hs, -, s1, s2, e, -⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := AsIfReal.Expm1.word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := AsIfReal.Expm1.scale_bounds hX (by omega) (by omega)
  have g1 : 35 ≤ g := by omega
  have g2 : g ≤ 47 := by omega
  have G : (0:ℝ) < 2^g := by positivity
  have hi : |real x| ≤ 1/2^10 := by
    refine Z2.trans ?_
    rw [div_le_div_iff₀ G (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have lo : 1/2^24 ≤ |real x| := by
    refine le_trans ?_ Z1
    rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨V, N, v⟩ := tiny_value fx lo hi
  have y := sigmoid_side hi
  -- The correction is smaller than the spacing of `x/4`.
  have cube : 0.025*|real x|^3 < 1/2^(g+2) := by
    have : |real x|^3 ≤ (2^24/2^g)^3 := by gcongr
    have p : (2:ℝ)^70 ≤ 2^(g+g) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 0.025*|real x|^3 ≤ 0.025*(2^24/2^g)^3 := by gcongr
      _ = 0.025*2^72/(2^(g+g)*2^g) := by rw [pow_add]; field_simp
      _ ≤ 0.025*2^72/(2^70*2^g) := by gcongr
      _ < 1/2^(g+2) := by
        rw [pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (0:ℝ) < 2^g := G
        norm_num; linarith
  have pos : 0 < |real x|^3 := by
    have : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
    positivity
  have hS : 1/2 + real x/4 = ((2^(g+1) + s : ℤ) : ℝ)/2^(g+2) := by
    push_cast; rw [← hX, pow_add, pow_add]; field_simp; ring
  have ax := abs_le.mp hi
  refine same_side N (h := g+2) (by omega) hS (by norm_num at ax ⊢; linarith [ax.1]) ?_
  obtain ⟨T, hT⟩ : ∃ T, T = 1/(2:ℝ)^(g+2) := ⟨_, rfl⟩
  rw [← hT] at cube ⊢
  have v := abs_le.mp v
  have y := abs_le.mp y
  norm_num at v y
  rcases le_total 0 (real x) with p | p
  · left
    rw [abs_of_nonneg p] at v y cube pos
    norm_num at cube
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [v.1, v.2, y.1, y.2]
  · right
    have e : |real x|^3 = -real x^3 := by rw [abs_of_nonpos p]; ring
    rw [e] at v y cube pos
    norm_num at cube
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [v.1, v.2, y.1, y.2]

/-- **`|x| < 2^-24`**, zeros included: the result is 1/2. -/
theorem half_rounds {x : W} (h : x.toNat % 2^31 < 0x33800000) : Nearest (sigmoid (real x)) 0x3f000000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have hi : |real x| < 1/2^24 := by
    have : (val x).natAbs < 2^125 := by
      rw [(val_code x).1, show 2^125 = value F.n 0x33800000 by decide +kernel]
      by_contra m
      have := value_le.mp (not_lt.mp m); omega
    unfold real
    rw [abs_div, abs_of_pos T, abs_int, div_lt_iff₀ T]
    have : ((val x).natAbs : ℝ) < ((2^125 : ℕ) : ℝ) := by exact_mod_cast this
    refine this.trans_le ?_
    norm_num
  have y := abs_le.mp (sigmoid_side (hi.le.trans (by norm_num)))
  have ax := abs_lt.mp hi
  have c0 : cut 0x3effffff = 1/2 - 1/2^26 := by
    unfold cut; rw [show mid 0x3effffff = 2^149 - 2^124 by decide +kernel]; norm_num
  have c1 : cut 0x3f000000 = 1/2 + 1/2^25 := by
    unfold cut; rw [show mid 0x3f000000 = 2^149 + 2^125 by decide +kernel]; norm_num
  have a3 : |real x|^3 ≤ 1/2^48*|real x| := by
    calc |real x|^3 = |real x|^2*|real x| := by ring
      _ ≤ (1/2^24)^2*|real x| := by gcongr
      _ = _ := by norm_num
  refine AsIfReal.nearest_between (y := 0x3f000000#32) (by decide) (by decide) ?_ ?_
  · rw [show (0x3f000000#32 : W).toNat - 1 = 0x3effffff by decide, c0]
    rcases le_total 0 (real x) with p | p
    · rw [abs_of_nonneg p] at a3 y
      norm_num at a3 y ax ⊢; linarith [y.1]
    · have e : |real x|^3 = -real x^3 := by rw [abs_of_nonpos p]; ring
      have : real x^3 ≤ 0 := by have := pow_nonneg (abs_nonneg (real x)) 3; linarith
      rw [e] at y
      norm_num at y ax ⊢; linarith [y.1, ax.1]
  · rw [show (0x3f000000#32 : W).toNat = 0x3f000000 by decide, c1]
    have q := abs_le.mp (abs_pow (real x) 3).le
    norm_num at q a3 y ax ⊢
    linarith [y.2, ax.1, ax.2, q.1, q.2]

end Tiny

/-! ### `sigmoidf` -/

section Final
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIf.Exp (scaleOf)

/-- A model times `2^k` for `k ≤ 0`. -/
theorem shift_is {y v : ℝ} {m : Near} {k : ℤ} (hk : k ≤ 0) (h1 : |y| ≤ 1) (h : Is y m v) :
    Is y ⟨divP (2^(-k).toNat) m.p, m.e/2^(-k).toNat + 1 + m.p.length⟩ (v*2^k) := by
  have P : (0:ℝ) < 2^(-k).toNat := by positivity
  have e : (2:ℝ)^k = 1/2^(-k).toNat := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  have a := line_div (c := 2^(-k).toNat) (Nat.pow_pos (by decide)) h1 m.p
  have g := floor_div (a := m.e) (b := 2^(-k).toNat) (Nat.pow_pos (by decide))
  unfold Is at h ⊢
  dsimp only
  have b : |(v*2^100 - line m.p y)/2^(-k).toNat| ≤ (m.e:ℝ)/2^(-k).toNat := by
    rw [abs_div, abs_of_pos P]; gcongr
  have s := abs_add_le ((v*2^100 - line m.p y)/2^(-k).toNat) (line m.p y/2^(-k).toNat - line (divP (2^(-k).toNat) m.p) y)
  rw [show (v*2^100 - line m.p y)/2^(-k).toNat + (line m.p y/2^(-k).toNat - line (divP (2^(-k).toNat) m.p) y) =
    v*2^k*2^100 - line (divP (2^(-k).toNat) m.p) y by rw [e]; ring] at s
  push_cast at a g ⊢
  linarith

theorem one_is (y : ℝ) : Is y (const ((2^100 : ℕ) : ℤ)) 1 := by
  have := const_is ((2^100 : ℕ) : ℤ) y
  rwa [show (((2^100 : ℕ) : ℤ) : ℝ)/2^100 = 1 by push_cast; norm_num] at this

/-- **The maker describes the sigmoid.** -/
theorem sigmoid_makes (n d : ℕ) : Makes (sigmoidAt n d) (fun _ => True) sigmoid := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold sigmoidAt at h
  cases c : decide (z < 0)
  · rw [c, cond_f] at h
    have neg : Is y ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (-(z/2^80 + y)) := by
      unfold Is
      simp only [line]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR neg h
    cases k0 : decide (k ≤ 0)
    · rw [k0, cond_f] at h; exact absurd h (by decide)
    rw [k0, cond_t, hold_eq] at h
    have sh := shift_is (of_decide_eq_true k0) y1 hm
    rw [show exp (-(z/2^80 + y))/2^k*2^k = exp (-(z/2^80 + y)) by field_simp] at sh
    obtain ⟨u, hu, h⟩ := add_is (one_is y) sh h
    obtain ⟨-, q, hq, h⟩ := div_is hy (one_is y) hu h
    exact ⟨q, 0, by rw [zpow_zero, div_one, sigmoid_def, ← one_div]; exact hq, h⟩
  · rw [c, cond_t] at h
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR (argument_is z y) h
    cases k0 : decide (k ≤ 0)
    · rw [k0, cond_f] at h; exact absurd h (by decide)
    rw [k0, cond_t, hold_eq] at h
    have sh := shift_is (of_decide_eq_true k0) y1 hm
    rw [show exp (z/2^80 + y)/2^k*2^k = exp (z/2^80 + y) by field_simp] at sh
    obtain ⟨u, hu, h⟩ := add_is (one_is y) sh h
    obtain ⟨pos, q, hq, h⟩ := div_is hy hm hu h
    refine ⟨q, k, ?_, h⟩
    have e : sigmoid (z/2^80 + y) = exp (z/2^80 + y)/(1 + exp (z/2^80 + y)) := by
      rw [sigmoid_def, exp_neg]; field_simp; ring
    rw [e, div_right_comm]; exact hq

/-- The value of the ordinary branch, for any numerator. -/
theorem outcome_value {x n : W} (fx : finite x) (lo : 1/2^5 ≤ |real x|) (hi : |real x| ≤ 111) (top : real x ≤ 17.5)
    (fn : finite n) (n0 : 1/2^10 ≤ |real n|) (n1 : |real n| ≤ 2^10) (big : 1/2 ≤ |real x| → 1/2 ≤ |real n|) :
    ∃ V, Rounds V (outcome n x) ∧ |V - real n*sigmoid (real x)| ≤
      (if real x < 0 then 23.03 + 2.15*|real x| else 13.53 + 1.075*|real x|)/2^48*|real n*sigmoid (real x)| := by
  have I := inline_power fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have A := abs_nonneg (real x)
  obtain ⟨Y0, -⟩ := I.sizes (by positivity) (by norm_num [-abs_nonneg] at hi ⊢; linarith)
  -- The exponent.
  have l := ln2_bounds
  have two (m : ℤ) : (2:ℝ)^m = exp (m*log 2) := by
    rw [mul_comm, exp_mul, exp_log (by norm_num), rpow_intCast]
  have k1 : -70 ≤ (scaleOf (argument x)).toInt := by
    by_contra m
    have a := I.high
    have b : (2:ℝ)^(71:ℤ) ≤ 2^(-(scaleOf (argument x)).toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c : 1/2^30 ≤ exp (-real x) := by
      rw [show (1:ℝ)/2^30 = 2^(-30:ℤ) by norm_num [zpow_neg], two]
      apply exp_le_exp.mpr; push_cast; linarith [l.1]
    have : (1:ℝ)/2^30*2^(71:ℤ) ≤ exp (-real x)*2^(-(scaleOf (argument x)).toInt) := by gcongr
    norm_num at this a; linarith
  have k2 : (scaleOf (argument x)).toInt ≤ 200 := by
    by_contra m
    have a := I.low
    have b : (2:ℝ)^(-(scaleOf (argument x)).toInt) ≤ 2^(-201:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c : exp (-real x) ≤ 2^(161:ℤ) := by
      rw [two]
      have := (abs_le.mp hi).1
      apply exp_le_exp.mpr; push_cast; linarith [l.1]
    have : exp (-real x)*(2:ℝ)^(-(scaleOf (argument x)).toInt) ≤ 2^(161:ℤ)*2^(-201:ℤ) := by gcongr
    rw [← zpow_add₀ (by norm_num)] at this
    norm_num at this a; linarith
  have far : 25 ≤ (scaleOf (argument x)).toInt → 1/2 ≤ |real x| := by
    intro m
    by_contra c
    have a := I.low
    have b : (2:ℝ)^(-(scaleOf (argument x)).toInt) ≤ 2^(-25:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : exp (-real x) ≤ 2^(1:ℤ) := by
      rw [two]
      have := (abs_lt.mp (not_le.mp c)).1
      apply exp_le_exp.mpr; push_cast; linarith [l.1]
    have : exp (-real x)*(2:ℝ)^(-(scaleOf (argument x)).toInt) ≤ 2^(1:ℤ)*2^(-25:ℤ) := by gcongr
    norm_num at this a; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = if real x < 0 then 20.005 + 2.15*|real x| else 10.505 + 1.075*|real x| := ⟨_, rfl⟩
  have key : 1.001 + (17 + 2.15*|real x| + 3.002)*exp (-real x) ≤ δ*(1 + exp (-real x)) := by
    rw [hδ]
    split
    · linarith
    · rename_i n
      have Y1 : exp (-real x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have := mul_nonneg (show 0 ≤ 9.5 + 1.075*|real x| by positivity) (sub_nonneg.mpr Y1)
      linarith
  obtain ⟨V, N, e⟩ := quotient_value (δ := δ) I (by positivity)
    (by norm_num [-abs_nonneg] at hi ⊢; linarith) fn k1 k2 n0 n1
    (fun h => big (far h)) (by rw [hδ]; split <;> norm_num [-abs_nonneg] at hi ⊢ <;> linarith) key
  rw [show real n/(1 + exp (-real x)) = real n*sigmoid (real x) by rw [sigmoid_def, div_eq_mul_inv]] at e
  refine ⟨V, N, e.trans ?_⟩
  gcongr
  rw [hδ]
  split <;> linarith

/-- The value of the ordinary branch. -/
theorem ordinary_value {x : W} (fx : finite x) (lo : 1/2^5 ≤ |real x|) (hi : |real x| ≤ 104) (top : real x ≤ 17.5) :
    ∃ V, Nearest V (outcome 0x3f800000#32 x) ∧ |V - sigmoid (real x)| ≤
      (if real x < 0 then 23.03 + 2.15*|real x| else 13.53 + 1.075*|real x|)/2^48*sigmoid (real x) := by
  obtain ⟨f1, r1⟩ := one_word
  obtain ⟨V, N, e⟩ := outcome_value fx lo (hi.trans (by norm_num)) top f1 (by rw [r1]; norm_num) (by rw [r1]; norm_num)
    (fun _ => by rw [r1]; norm_num)
  have S0 := sigmoid_pos (real x)
  rw [r1, one_mul, abs_of_pos S0] at e
  refine ⟨V, ?_, e⟩
  rcases N with N | N
  · exact N.2
  · have := (abs_le.mp e).1
    have small : (if real x < 0 then 23.03 + 2.15*|real x| else 13.53 + 1.075*|real x|)/2^48 ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      split <;> norm_num [-abs_nonneg] at hi ⊢ <;> linarith
    have := mul_le_mul_of_nonneg_right small S0.le
    linarith [N.1]

theorem fle_real {a b : W} (ha : finite a) (hb : finite b) : fle a b = decide (real a ≤ real b) := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [Bool.eq_iff_iff, fle_iff ha hb, decide_eq_true_eq]
  unfold real
  rw [div_le_div_iff_of_pos_right T, Int.cast_le]

theorem ends_real : finite 0x418c0000#32 ∧ real 0x418c0000#32 = 17.5 ∧ finite (fneg 0x42d00000#32) ∧
    real (fneg 0x42d00000#32) = -104 :=
  ⟨by unfold finite; decide, (real_const (q := 35/2) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -104) (by decide +kernel)).trans (by norm_num)⟩

theorem runF_sound {g : ℕ} {x : W} {f : ℕ → Bool} (h : runF g x f = true) :
    f (cond (Nat.ble 28 g) (small x) (outcome 0x3f800000#32 x)).toNat = true := by
  unfold runF at h
  cases c : Nat.ble 28 g
  · rw [c, cond_f] at h; rw [cond_f]
    exact outcomeF_sound (f := fun y => f y.toNat) h
  · rw [c, cond_t, smallF_eq] at h; rwa [cond_t]

theorem scale_le {A : ℝ} {K : ℕ} (h : A ≤ K) : A*2^80 ≤ ((K*2^32 : ℕ) : ℝ)*2^48 := by push_cast; linarith

/-- **`2^-11 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x3a000000 ≤ x.toNat % 2^31) (top : real x < 17.5) (low : -104 < real x)
    (soft : x ∉ hardWords) :
    Nearest (sigmoid (real x)) (cond (Nat.ble 28 (150 - x.toNat % 2^31/2^23)) (small x) (outcome 0x3f800000#32 x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have h2 : x.toNat % 2^31 < 0x42d00000 := by
    by_contra m
    have a : value F.n 0x42d00000 ≤ (val x).natAbs := by rw [(val_code x).1]; exact value_le.mpr (by omega)
    rw [show value F.n 0x42d00000 = 104*2^149 by decide +kernel] at a
    have : 104 ≤ |real x| := by
      unfold real
      rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T]; exact_mod_cast a
    rcases abs_cases (real x) with c | c <;> linarith [c.1]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := AsIfReal.Expm1.word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := AsIfReal.Expm1.scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have sr := AsIfReal.Expm1.sign_word hX
  have hi : |real x| ≤ 104 := by rw [abs_le]; constructor <;> linarith
  rw [← hg]
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have : x.toNat % 2^31 < 0x418c0000 := by
        by_contra m
        have a : value F.n 0x418c0000 ≤ (val x).natAbs := by rw [(val_code x).1]; exact value_le.mpr (by omega)
        rw [show value F.n 0x418c0000 = 35*2^148 by decide +kernel] at a
        have : 17.5 ≤ |real x| := by
          unfold real
          rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T]
          have : ((35*2^148 : ℕ) : ℝ) ≤ (val x).natAbs := by exact_mod_cast a
          refine le_trans ?_ this
          norm_num
        have : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
        rw [abs_of_nonneg this] at *; linarith
      exact coverOk_sound spans_cover.1 h1 this hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  simp only [spanFits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at fit
  obtain ⟨⟨⟨sound, g17⟩, hrel⟩, sides⟩ := fit
  subst rg
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    exact point_nearest (sigmoid_makes 1 12) (runF_sound ok) hX trivial
  obtain ⟨F0, far⟩ := span_far (sigmoid_makes r.n r.n) sound swept rlo rhi sk hX trivial
  have neg : (r.lo < 0) = (real x < 0) := by
    rw [sr, eq_iff_iff]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  cases c : Nat.ble 28 r.g
  · have lt : r.g < 28 := by
      by_contra m
      rw [Nat.ble_eq_true_of_le (by omega)] at c; exact absurd c (by decide)
    rw [cond_f]
    have lo : 1/2^5 ≤ |real x| := by
      refine le_trans ?_ Z1
      rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨V, N, near⟩ := ordinary_value fx lo hi top.le
    refine nearest_of_far N (near.trans ?_) far
    have S0 := sigmoid_pos (real x)
    refine mul_le_mul_of_nonneg_right ?_ S0.le
    rw [c, cond_f] at hrel
    rw [hrel, div_le_div_iff₀ (by positivity) (by positivity)]
    have dn : decide (r.lo < 0) = decide (real x < 0) := by rw [decide_eq_decide, neg]
    refine scale_le ?_
    rw [dn]
    have cases : r.g = 17 ∨ r.g = 18 ∨ r.g = 19 ∨ r.g = 20 ∨ r.g = 21 ∨ r.g = 22 ∨ r.g = 23 ∨ r.g = 24 ∨ r.g = 25 ∨
      r.g = 26 ∨ r.g = 27 := by omega
    by_cases m : real x < 0
    · rw [ite_eq_left m, decide_eq_true m]
      rcases cases with c | c | c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 ⊢ <;>
        norm_num [rates, -abs_nonneg] at Z2 hi ⊢ <;> linarith
    · have a : |real x| ≤ 17.5 := by rw [abs_of_nonneg (not_lt.mp m)]; exact top.le
      rw [ite_eq_right m, decide_eq_false m]
      have g19 : 19 ≤ r.g := by
        by_contra m
        have : (2:ℝ)^23/2^18 ≤ 2^23/2^r.g := by gcongr <;> [norm_num; omega]
        have := this.trans Z1
        norm_num [-abs_nonneg] at this a; linarith
      rcases cases with c | c | c | c | c | c | c | c | c | c | c <;> rw [c] at Z2 g19 ⊢ <;>
        first | (exfalso; omega) | (norm_num [rates, -abs_nonneg] at Z2 a ⊢; linarith)
  · have ge : 28 ≤ r.g := Nat.le_of_ble_eq_true c
    rw [cond_t]
    have h16 : |real x| ≤ 1/16 := by
      refine Z2.trans ?_
      rw [div_le_iff₀ G]
      calc (2:ℝ)^24 = 1/16*2^28 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    have lo : 1/2^12 ≤ |real x| := by
      refine le_trans ?_ Z1
      rw [div_le_div_iff₀ (by positivity) G, one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨V, N, near⟩ := small_value fx lo h16
    refine nearest_of_far N (near.trans ?_) far
    rw [c, cond_t] at hrel
    have S1 : 0.48 ≤ sigmoid (real x) := by
      have D : 0 < 1 + exp (-real x) := by positivity
      rw [sigmoid_def, ← one_div, le_div_iff₀ D]
      have b := exp_bound (x := -real x) (by rw [abs_neg]; exact h16.trans (by norm_num)) (show 0 < 2 by norm_num)
      rw [abs_neg] at b
      have sq : |real x|^2 ≤ (1/16)^2 := by gcongr
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
      have b := (abs_le.mp b).2
      have c := (abs_le.mp h16).1
      norm_num [-abs_nonneg, -sq_abs] at b c sq ⊢; linarith
    rw [hrel]
    push_cast
    norm_num at S1 ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (sigmoid (real x)) (as_if_sigmoidf_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  unfold hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  exact point_nearest (sigmoid_makes 1 12) ok.2 (AsIfReal.Expm1.word_real ok.1.2 ok.1.1) trivial

theorem high_rounds {X : ℝ} (h : 17.5 ≤ X) : Nearest (sigmoid X) 0x3f800000#32 := by
  have l := ln2_bounds
  have E := exp_pos (-X)
  have e : exp (-X) < 1/2^25 := by
    have : (1:ℝ)/2^25 = exp (-(log 2*(25:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_lt_exp.mpr; push_cast; linarith [l.2]
  refine AsIfReal.nearest_one ?_ ?_
  · rw [sigmoid_def, ← one_div, lt_div_iff₀ (by linarith)]
    have : (1 - 1/2^25)*(1 + exp (-X)) ≤ 1 - 1/2^25 + exp (-X) := by
      have : 0 ≤ 1/2^25*exp (-X) := by positivity
      linarith
    linarith
  · exact (sigmoid_lt_one X).trans (by norm_num)

theorem low_rounds {X : ℝ} (h : X ≤ -104) : Nearest (sigmoid X) 0#32 := by
  have l := ln2_bounds
  have E := exp_pos X
  have e : exp X ≤ 1/2^150 := by
    have : (1:ℝ)/2^150 = exp (-(log 2*(150:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  refine AsIfReal.nearest_zero (le_trans ?_ e)
  rw [sigmoid_def, exp_neg, inv_le_comm₀ (by positivity) E]
  linarith [inv_pos.mpr E]

end Final
end AsIfReal.Sigmoid1

namespace AsIfReal
open AsIf AsIf.Sigmoid1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1

set_option maxRecDepth 10000

/-- **`as_if_sigmoidf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the result is
the binary32 number nearest to `1/(1 + e^-x)`, ties to even, with gradual underflow to zero. -/
theorem sigmoidf_correct {x : BitVec 32} (fx : finite x) : Nearest (1/(1 + exp (-real x))) (as_if_sigmoidf_cr x) := by
  have f := AsIf.Exp.fields fx
  obtain ⟨f1, r1, f2, r2⟩ := ends_real
  rw [one_div, ← sigmoid_def]
  by_cases zero : x.toNat % 2^31 = 0
  · rw [unfolded, of_zero zero]; exact half_rounds (by omega)
  by_cases hi : 17.5 ≤ real x
  · rw [unfolded, of_high (by omega) zero (by rw [fle_real f1 fx, r1]; exact decide_eq_true hi)]
    exact high_rounds hi
  have hi' : fle 0x418c0000#32 x = false := by rw [fle_real f1 fx, r1]; exact decide_eq_false hi
  by_cases lo : real x ≤ -104
  · rw [unfolded, of_low (by omega) zero hi' (by rw [fle_real fx f2, r2]; exact decide_eq_true lo)]
    exact low_rounds lo
  have lo' : fle x (fneg 0x42d00000#32) = false := by rw [fle_real fx f2, r2]; exact decide_eq_false lo
  by_cases half : x.toNat % 2^31 < 0x33800000
  · rw [unfolded, of_tiny zero hi' lo' half]; exact half_rounds half
  by_cases tiny : x.toNat % 2^31 < 0x3a000000
  · rw [unfolded, of_small hi' lo' (by omega) (by omega)]; exact tiny_rounds fx (by omega) tiny
  by_cases hard : x ∈ hardWords
  · exact hard_rounds hard
  have r := ordinary_rounds fx (by omega) (not_le.mp hi) (not_le.mp lo) hard
  rw [unfolded]
  by_cases sm : x.toNat % 2^31 < 0x3d800000
  · rw [of_small hi' lo' (by omega) sm]
    rwa [Nat.ble_eq_true_of_le (by omega), cond_t] at r
  · rw [ordinary hi' lo' (by omega) (by omega) hard]
    rwa [show Nat.ble 28 (150 - x.toNat % 2^31/2^23) = false by
      rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f] at r

/-- The remaining inputs: `+inf` gives 1, `-inf` gives `+0`, and a NaN gives a NaN. -/
theorem sigmoidf_special : as_if_sigmoidf_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_sigmoidf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sigmoidf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.Sigmoid1.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
