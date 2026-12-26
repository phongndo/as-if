import AsIfReal.HypotGrid
import AsIfReal.HypotLegs
import AsIfReal.HypotLow
import AsIfReal.HypotWindow
import Mathlib.SetTheory.Cardinal.Finite

/-!
# An integer census of widened binary32 norm hits

`hit_iff` characterizes the midpoint equality in `HypotMidpoint.narrow_adjusted`
by the arithmetic of `tests/oracle/norm_cells.cpp` at precision 24. A cell
has no scale or input order. Its natural-number divisors witness the search
conditions. This specification assumes no particular way of finding them
and makes no claim about execution of the scanner or its libraries.
-/

namespace AsIfReal.HypotCensus

open AsIf.Format (binary32 binary64)
open AsIf.Grid (value)
open AsIf.HypotExact (f32ToF64Shift)
open AsIf.HypotMidpoint (wide)
open HypotGrid (exponent coefficient units)
open HypotLegs (area gap total)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def Hit (x y c : ℕ) : Prop :=
  let S := value binary32.n x ^ 2 + value binary32.n y ^ 2
  let r := wide binary64 (S * (2^f32ToF64Shift)^2)
  2 * value binary64.n r = (value binary32.n c + value binary32.n (c+1)) * 2^f32ToF64Shift

structure Cell where
  d : ℕ
  n : ℕ
  k : ℕ
  X : ℕ

/-- The two gap filters have different endpoint ownership. The ordered
factor pair omits any square-root divisor paired with itself. -/
structure Cell.Valid (r : Cell) : Prop where
  denom : r.d ≤ 11
  odd : r.n % 2 = 1
  small : r.n < 2^24
  outer : 32 * gap r.n r.d < 3 * 4^r.d
  large : 2 * 2^24 < area r.n r.d
  residue : area r.n r.d % 4 ≠ 2
  divisors : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a*b = area r.n r.d ∧ b < 4 * 2^24 ∧
    (a+b) % 4 = 2 ∧ r.k = (a+b) / 2 ∧ r.X = (b-a) / 2
  lo : 2^24 < r.k
  hi : r.k < 2^25
  fits : 2^24 ≤ r.X → r.X % 2 = 0
  inner : 2^49 ≤ r.k^2 → 16 * gap r.n r.d ≤ 4^r.d

/-- The first leg has coefficient X. The second has coefficient n/2^d. -/
def Cell.Legs (r : Cell) (j x y : ℕ) : Prop :=
  value binary32.n x * 2 = r.X * 2^j ∧ value binary32.n y * 2^(r.d+1) = r.n * 2^j

structure Cell.Matches (r : Cell) (x y c : ℕ) : Prop where
  valid : r.Valid
  center : coefficient c = r.k
  shift : r.d+1 ≤ exponent c
  inputs : r.Legs (exponent c) x y ∨ r.Legs (exponent c) y x

variable {r s : Cell} {x y c j k : ℕ} {z : ℝ}

theorem Hit.cut_unique {b : ℕ} (a : Hit x y c) (h : Hit x y b) : c = b := by
  have inc : StrictMono (fun i => value binary32.n i + value binary32.n (i+1)) :=
    fun _ _ lt => Nat.add_lt_add (AsIf.Grid.increasing binary32.nt lt)
      (AsIf.Grid.increasing binary32.nt (Nat.succ_lt_succ lt))
  dsimp only [Hit] at a h
  exact inc.injective (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (a.symm.trans h))

private theorem legs_iff :
    r.Legs j x y ↔ units j x = (r.X:ℝ) ∧ units j y = (r.n:ℝ) / 2^r.d := by
  have first := HypotGrid.dyadic_iff (j := j) (i := x) (n := r.X) (d := 0)
  rw [pow_zero, div_one, zero_add, pow_one] at first
  exact and_congr first.symm HypotGrid.dyadic_iff.symm

theorem Cell.Valid.factors (v : r.Valid) :
    0 < r.X ∧ r.X < r.k ∧ r.k % 2 = 1 ∧ (r.k-r.X)*(r.k+r.X) = area r.n r.d := by
  obtain ⟨a, b, ha, hab, product, _, pair⟩ := v.divisors
  obtain ⟨pos, lt, odd, left, right⟩ := (HypotLegs.reconstruct ha hab).mpr pair
  exact ⟨pos, lt, odd, by rw [left, right, product]⟩

private def Band (k : ℕ) (z : ℝ) : Prop :=
  if k^2 < 2^49 then |z - (k:ℝ)^2| < 3/32 else |z - (k:ℝ)^2| ≤ 1/16

private theorem Band.outer (b : Band k z) : |z - (k:ℝ)^2| < 3/32 := by
  unfold Band at b
  split at b
  · exact b
  · exact b.trans_lt (by norm_num)

private theorem normalized (lo : 2^23 ≤ c) (hc : c < 0x7f800000) :
    Hit x y c ↔ Band (coefficient c) (units (exponent c) x ^ 2 + units (exponent c) y ^ 2) := by
  refine (HypotWindow.wide_cut_iff lo hc
    (value binary32.n x ^ 2 + value binary32.n y ^ 2)).trans ?_
  have eq : coefficient c = 2 * (2^23 + c % 2^23) + 1 := by
    rw [coefficient, ite_eq_right (by omega)]
  have pos : (0:ℝ) < ((2:ℝ)^(exponent c) / 2^150)^2 := by positivity
  dsimp only [HypotWindow.Window, HypotWindow.scale]
  rw [← eq, HypotGrid.error]
  unfold Band
  split
  · exact mul_lt_mul_iff_left₀ pos
  · exact mul_le_mul_iff_left₀ pos

private theorem Cell.Valid.band (v : r.Valid) : Band r.k (total r.X r.n r.d) :=
  (HypotLegs.window_iff v.factors.2.1.le r.n r.d).mpr ⟨v.factors.2.2.2, v.outer, v.inner⟩

theorem Cell.Valid.tie (v : r.Valid) :
    r.d ≠ 1 ∧ (total r.X r.n r.d = (r.k:ℝ)^2 ↔ r.d = 0) := by
  obtain ⟨_, no, _, _, exactTie⟩ :=
    HypotLegs.reduction v.lo v.small v.odd v.factors.2.1 v.band.outer
  exact ⟨no, exactTie⟩

private theorem Cell.Matches.sum (m : r.Matches x y c) :
    units (exponent c) x ^ 2 + units (exponent c) y ^ 2 = total r.X r.n r.d := by
  rcases m.inputs with legs | legs
  · obtain ⟨a, b⟩ := legs_iff.mp legs
    rw [a, b, total]
  · obtain ⟨a, b⟩ := legs_iff.mp legs
    rw [add_comm, a, b, total]

/-- An exact squared sum on the cut is distinguished from a hit caused
by the wide roundings. This test uses only the denominator class. -/
theorem Cell.Matches.tie (m : r.Matches x y c) :
    ((value binary32.n x ^ 2 + value binary32.n y ^ 2 : ℕ) : ℝ) / (2^149)^2 = cut c ^ 2 ↔
    r.d = 0 := by
  rw [← sub_eq_zero, ← abs_eq_zero, HypotGrid.error,
    mul_eq_zero_iff_right (by positivity), abs_eq_zero, sub_eq_zero, m.sum, m.center]
  exact m.valid.tie.2

private theorem encode (lo : 2^24 < k) (hi : k < 2^25) (odd : k % 2 = 1)
    (row : HypotGrid.Row j (units j x) (units j y))
    (hit : Band k (units j x ^ 2 + units j y ^ 2)) :
    ∃ r : Cell, r.Valid ∧ k = r.k ∧ r.d+1 ≤ j ∧ r.Legs j x y := by
  obtain ⟨X, n, d, hx, hy, hn, small, shift, fits, _⟩ := row
  rw [hx, hy] at hit
  change Band k (total X n d) at hit
  obtain ⟨pos, lt, size, _, big, product, _⟩ :=
    HypotLegs.binary32 lo odd small hn fits hit.outer
  obtain ⟨_, outer, inner⟩ := (HypotLegs.window_iff lt.le n d).mp hit
  have pair := (HypotLegs.reconstruct (k := k) (X := X) (a := k-X) (b := k+X)
    (by omega) (by omega)).mp ⟨pos, lt, odd, rfl, rfl⟩
  refine ⟨⟨d, n, k, X⟩, ?_, rfl, shift, legs_iff.mpr ⟨hx, hy⟩⟩
  exact ⟨size, hn, small, outer, big, HypotLegs.area_mod lt.le hit.outer,
    ⟨k-X, k+X, by omega, by omega, product, by omega, pair⟩, lo, hi, fits, inner⟩

/-- All finite unsigned inputs and all lower neighbors, including zero
and the largest finite code. Only integer equalities and tests occur on
the two sides. -/
theorem hit_iff (hx : x < 0x7f800000) (hy : y < 0x7f800000) (hc : c < 0x7f800000) :
    Hit x y c ↔ ∃ r : Cell, r.Matches x y c := by
  obtain ⟨_, odd, hi, normal⟩ := HypotGrid.cut_bounds hc
  constructor
  · intro h
    have lo : 2^23 ≤ c := le_of_not_gt fun lt =>
      HypotLow.avoided lt (value binary32.n x ^ 2 + value binary32.n y ^ 2) h
    have band := (normalized lo hc).mp h
    have big := normal.mpr lo
    rcases HypotGrid.orient hx hy big odd (band.outer.trans (by norm_num)) with row | row
    · obtain ⟨r, v, eq, shift, legs⟩ := encode big hi odd row band
      exact ⟨r, v, eq, shift, .inl legs⟩
    · rw [add_comm] at band
      obtain ⟨r, v, eq, shift, legs⟩ := encode big hi odd row band
      exact ⟨r, v, eq, shift, .inr legs⟩
  · rintro ⟨r, m⟩
    have lo := normal.mp (by rw [m.center]; exact m.valid.lo)
    apply (normalized lo hc).mpr
    rw [m.sum, m.center]
    exact m.valid.band

/-! ### Uniqueness of the normalized row -/

private theorem Cell.Valid.row (v : r.Valid) (shift : r.d+1 ≤ j) (legs : r.Legs j x y) :
    HypotGrid.Row j (units j x) (units j y) := by
  obtain ⟨a, b⟩ := legs_iff.mp legs
  refine ⟨r.X, r.n, r.d, a, b, v.odd, v.small, shift, v.fits, ?_⟩
  intro hd
  obtain ⟨_, _, odd, product⟩ := v.factors
  have prodOdd : (r.k-r.X)*(r.k+r.X) % 2 = 1 := by
    rw [product, hd]
    have sqOdd : r.n^2 % 2 = 1 := by rw [sq, Nat.mul_mod, v.odd]
    simpa [area] using sqOdd
  by_contra ne
  rw [Nat.mul_mod, show (r.k+r.X) % 2 = 0 by omega, Nat.mul_zero] at prodOdd
  omega

theorem Cell.Matches.unique (a : r.Matches x y c) (b : s.Matches x y c) : r = s := by
  have same {i l : ℕ} (p : r.Legs (exponent c) i l) (q : s.Legs (exponent c) i l) : r = s := by
    obtain ⟨px, py⟩ := legs_iff.mp p
    obtain ⟨qx, qy⟩ := legs_iff.mp q
    have X : r.X = s.X := Nat.cast_inj.mp (px.symm.trans qx)
    obtain ⟨n, d⟩ := HypotGrid.odd_unique a.valid.odd b.valid.odd (py.symm.trans qy)
    have k := a.center.symm.trans b.center
    cases r
    cases s
    rw [Cell.mk.injEq]
    exact ⟨d, n, k, X⟩
  have clash {i l : ℕ} (p : r.Legs (exponent c) i l) (q : s.Legs (exponent c) l i) : False :=
    (a.valid.row a.shift p).asymm (b.valid.row b.shift q)
  rcases a.inputs with p | p <;> rcases b.inputs with q | q
  · exact same p q
  · exact False.elim (clash p q)
  · exact False.elim (clash p q)
  · exact same p q

/-! ### The scale multiplicity -/

/-- A canonical copy counts one order of the two unsigned codes. The
exponent is read from the cut, without imposing any range on it here. -/
structure Copy (r : Cell) where
  x : ℕ
  y : ℕ
  c : ℕ
  hx : x < 0x7f800000
  hy : y < 0x7f800000
  hc : c < 0x7f800000
  center : coefficient c = r.k
  legs : r.Legs (exponent c) x y

theorem Copy.range (p : Copy r) (v : r.Valid) :
    r.d+1 ≤ exponent p.c ∧ exponent p.c ≤ 253 :=
  ⟨(HypotGrid.odd_bounds p.hy v.odd (legs_iff.mp p.legs).2).2,
    (HypotGrid.cut_bounds p.hc).1⟩

theorem Copy.hit (p : Copy r) (v : r.Valid) : Hit p.x p.y p.c :=
  (hit_iff p.hx p.hy p.hc).mpr ⟨r, v, p.center, (p.range v).1, .inl p.legs⟩

theorem Copy.distinct (p : Copy r) (v : r.Valid) : 0 < p.x ∧ 0 < p.y ∧ p.x ≠ p.y := by
  obtain ⟨a, b⟩ := p.legs
  have pos := v.factors.1
  have pn : 0 < r.n := by have := v.odd; omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra bad
    rw [show p.x = 0 by omega, show value binary32.n 0 = 0 from rfl, Nat.zero_mul] at a
    exact (Nat.mul_pos pos (Nat.two_pow_pos _)).ne' a.symm
  · by_contra bad
    rw [show p.y = 0 by omega, show value binary32.n 0 = 0 from rfl, Nat.zero_mul] at b
    exact (Nat.mul_pos pn (Nat.two_pow_pos _)).ne' b.symm
  · intro same
    have row := v.row (p.range v).1 p.legs
    rw [same] at row
    exact row.asymm row

theorem Copy.same (p q : Copy r) (v : r.Valid) (same : exponent p.c = exponent q.c) :
    p = q := by
  have cutEq : p.c = q.c :=
    (HypotGrid.normal_cut (p.range v).2 v.lo v.hi v.factors.2.2.1).unique
      ⟨p.hc, rfl, p.center⟩ ⟨q.hc, same.symm, q.center⟩
  have h := p.legs
  rw [same] at h
  obtain ⟨a, b⟩ := legs_iff.mp h
  obtain ⟨a', b'⟩ := legs_iff.mp q.legs
  have inj := (HypotGrid.units_strict (exponent q.c)).injective
  have xEq := inj (a.trans a'.symm)
  have yEq := inj (b.trans b'.symm)
  rcases p with ⟨x, y, c, _, _, _, _, _⟩
  rcases q with ⟨x', y', c', _, _, _, _, _⟩
  change c = c' at cutEq
  change x = x' at xEq
  change y = y' at yEq
  subst_vars
  rfl

/-- Exactly one ordered copy at every allowed scale, none at other scales. -/
theorem Cell.Valid.scale (v : r.Valid) (j : ℕ) :
    (∃! p : Copy r, exponent p.c = j) ↔ r.d+1 ≤ j ∧ j ≤ 253 := by
  constructor
  · rintro ⟨p, rfl, _⟩
    exact p.range v
  · rintro ⟨lo, hi⟩
    obtain ⟨_, lt, odd, _⟩ := v.factors
    obtain ⟨c, hc, shift, center⟩ := (HypotGrid.normal_cut hi v.lo v.hi odd).exists
    obtain ⟨x, hx, a⟩ := (HypotGrid.integer_iff hi (lt.trans v.hi)).mpr
      (fun h => v.fits (by omega))
    obtain ⟨y, hy, b⟩ := (HypotGrid.odd_iff (d := r.d) hi v.odd).mpr ⟨v.small, lo⟩
    have legs : r.Legs (exponent c) x y := by rw [shift, legs_iff]; exact ⟨a, b⟩
    refine ⟨⟨x, y, c, hx, hy, hc, center, legs⟩, shift, ?_⟩
    intro q eq
    exact Copy.same _ _ v (eq.trans shift.symm)

/-- The factor used by `copies` in `tests/oracle/norm_table.h`. No extra
multiplicity for signs or swapping the two arguments is included. -/
theorem Cell.Valid.copies (v : r.Valid) : Nat.card (Copy r) = 253 - r.d := by
  let index (p : Copy r) : Fin (253 - r.d) :=
    ⟨exponent p.c - (r.d+1), by have := p.range v; omega⟩
  refine (Nat.card_eq_of_bijective index ⟨?_, ?_⟩).trans (Nat.card_fin _)
  · intro p q eq
    have e := congrArg Fin.val eq
    change exponent p.c - (r.d+1) = exponent q.c - (r.d+1) at e
    have hp := p.range v
    have hq := q.range v
    exact p.same q v (by omega)
  · intro i
    have := i.isLt
    obtain ⟨p, hp⟩ := ((v.scale (i.val + (r.d+1))).mpr ⟨by omega, by omega⟩).exists
    refine ⟨p, Fin.ext ?_⟩
    change exponent p.c - (r.d+1) = i.val
    omega

end AsIfReal.HypotCensus
