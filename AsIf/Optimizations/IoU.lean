import AsIf.Optimizations.DivideGuard
import AsIf.Optimizations.DividePromote

/-!
Intersection over union with each operation rounded separately.

The area guard is linear in the number of rectangles. It certifies the
denominator of *every* pair, including pairs whose sum of areas overflows.
The proof does not postulate that a rounded intersection is bounded by
the smaller area. It derives this from the rounded coordinate differences,
the clamps and the products. Inverted rectangles are permitted.
-/

namespace AsIf.NMS.IoU
open Grid Ordered Fused Division

variable {f : Format} {nan x y : Nat}

def sub (f : Format) (nan x y : Nat) :=
  write f .nearest nan (((read f x).add .nearest (read f y).neg).scale f.q)

structure Span (f : Format) where
  lo : Fin (2*f.sign)
  hi : Fin (2*f.sign)

structure Box (f : Format) where
  x : Span f
  y : Span f

def diff (nan : Nat) (a : Span f) := sub f nan a.hi a.lo

def area (nan : Nat) (a : Box f) :=
  mul f nan (diff nan a.x) (diff nan a.y)

/-- `std::max` and `std::min` with the anchor first, including ties. -/
def overlap (a b : Span f) : Span f :=
  ⟨if gt f b.lo a.lo then b.lo else a.lo, if gt f a.hi b.hi then b.hi else a.hi⟩

def extent (nan : Nat) (a : Span f) :=
  if gt f (diff nan a) 0 then diff nan a else 0

def inter (nan : Nat) (a b : Box f) :=
  mul f nan (extent nan (overlap a.x b.x)) (extent nan (overlap a.y b.y))

def total (nan : Nat) (a b : Box f) :=
  Sum.add f nan (area nan a) (area nan b)

def denominator (nan : Nat) (a b : Box f) :=
  sub f nan (total nan a b) (inter nan a b)

def Finite (f : Format) (x : Nat) := x % f.sign < f.inf

private def real : Exact → Prop
  | .finite .. => True
  | _ => False

private theorem at_read (f : Format) (x : Nat) :
    real (read f x) ↔ Finite f x := by
  rcases Nat.lt_trichotomy (x % f.sign) f.inf with lt|eq|big
  · simp [Fused.read, Finite, lt, Nat.ne_of_lt lt, Nat.not_lt.mpr (Nat.le_of_lt lt), real]
  · simp [Fused.read, Finite, eq, real]
  · simp [Fused.read, Finite, big, Nat.not_lt.mpr (Nat.le_of_lt big), real]

private theorem at_write (hn : f.inf < nan % f.sign) (z : Exact)
    (fin : Finite f (write f .nearest nan z)) : real z := by
  cases z with
  | nan => exact False.elim (Nat.not_le.mpr hn (Nat.le_of_lt fin))
  | infinity s => simp [Finite, write, (Format.packed s f.room).1] at fin
  | finite => trivial

theorem mul_finite (hn : f.inf < nan % f.sign) (fin : Finite f (mul f nan x y)) :
    Finite f x ∧ Finite f y := by
  have h := at_write hn _ fin
  rw [← at_read, ← at_read]
  revert h
  cases read f x <;> cases read f y <;> simp only [Exact.mul, apply_ite real] <;> simp [real]

theorem sub_finite (hn : f.inf < nan % f.sign) (fin : Finite f (sub f nan x y)) :
    Finite f x ∧ Finite f y := by
  have h := at_write hn _ fin
  rw [← at_read, ← at_read]
  revert h
  cases read f x <;> cases read f y <;> simp only [Exact.add, Exact.neg] <;>
    try split
  all_goals simp [Exact.scale, real]

private theorem coord {x : Fin (2*f.sign)} (h : Finite f x) :
    0 < word f x ∧ read f x =
      .finite (integer f (word f x)) (decide (f.sign ≤ x.val)) := by
  have r := (at_read ..).mpr h
  rw [read_eq x.isLt] at r ⊢
  split at r
  · contradiction
  split at r
  · contradiction
  split at r
  · contradiction
  simp [*] <;> omega

def delta (a : Span f) :=
  integer f (word f a.hi) - integer f (word f a.lo)

def Bounded (a : Span f) := Finite f a.hi ∧ Finite f a.lo

theorem diff_eq {a : Span f} (h : Bounded a) (nan : Nat) :
    ∃ s, diff nan a = f.pack s (round f 1 (delta a).natAbs) ∧
      (delta a ≠ 0 → s = decide (delta a < 0)) := by
  rw [diff, sub, (coord h.1).2, (coord h.2).2, Exact.neg, Exact.add,
    ← Int.sub_eq_add_neg, Sum.write_scaled]
  refine ⟨_, rfl, ?_⟩
  intro nz
  unfold delta at nz ⊢
  simp [negative, nz]

private theorem mag_diff {a : Span f} (h : Bounded a) (nan : Nat) :
    diff nan a % f.sign = round f 1 (delta a).natAbs := by
  obtain ⟨s, eq, _⟩ := diff_eq h nan
  rw [eq, (Format.packed s (Nat.lt_of_le_of_lt (round_correct f (by decide) _).1 f.room)).1]

theorem extent_eq {a : Span f} (h : Bounded a) (nan : Nat) :
    extent nan a = round f 1 (delta a).toNat := by
  have rz : round f 1 0 = 0 := by
    simpa [value] using round_exact f (by decide : 0 < 1) (Nat.zero_le f.inf)
  obtain ⟨s, eq, sign⟩ := diff_eq h nan
  rw [extent, eq, gt_pack f s (round_correct f (by decide) _).1 (Nat.zero_le _)]
  rcases Int.lt_trichotomy (delta a) 0 with neg|z|pos
  · rw [sign (by omega)]
    simp [neg, Int.toNat_of_nonpos (Int.le_of_lt neg), rz]
  · simp [z, rz]
  rw [sign (by omega), show (delta a).natAbs = (delta a).toNat by omega]
  simp [show ¬delta a < 0 by omega, Format.pack]
  omega

theorem overlap_bound {a b : Span f} (ha : Bounded a) (hb : Bounded b) :
    Bounded (overlap a b) ∧ delta (overlap a b) ≤ delta a ∧
      delta (overlap a b) ≤ delta b := by
  have hi := (coord hb.1).1
  have lo := (coord ha.2).1
  have upper : Finite f (overlap a b).hi ∧
      word f (overlap a b).hi ≤ word f a.hi ∧ word f (overlap a b).hi ≤ word f b.hi := by
    simp only [overlap, gt, decide_eq_true_eq, hi, true_and]
    split
    · exact ⟨hb.1, by omega, by omega⟩
    · exact ⟨ha.1, by omega, by omega⟩
  have lower : Finite f (overlap a b).lo ∧
      word f a.lo ≤ word f (overlap a b).lo ∧ word f b.lo ≤ word f (overlap a b).lo := by
    simp only [overlap, gt, decide_eq_true_eq, lo, true_and]
    split
    · exact ⟨hb.2, by omega, by omega⟩
    · exact ⟨ha.2, by omega, by omega⟩
  exact ⟨⟨upper.1, lower.1⟩,
    Int.sub_le_sub (integer_mono f upper.2.1) (integer_mono f lower.2.1),
    Int.sub_le_sub (integer_mono f upper.2.2) (integer_mono f lower.2.2)⟩

theorem extent_le (hn : f.inf < nan % f.sign) {a b : Span f}
    (ha : Finite f (diff nan a)) (hb : Finite f (diff nan b)) :
    extent nan (overlap a b) ≤ diff nan a % f.sign ∧
    extent nan (overlap a b) ≤ diff nan b % f.sign := by
  have h : Bounded a := sub_finite hn ha
  have g : Bounded b := sub_finite hn hb
  obtain ⟨bound, _, _⟩ := overlap_bound h g
  rw [extent_eq bound, mag_diff h, mag_diff g]
  constructor <;> apply round_mono f (by decide) (by decide) <;> omega

theorem mul_mag (hx : Finite f x) (hy : Finite f y) (nan : Nat) :
    mul f nan x y % f.sign = round f (2^f.q)
      (value f.n (x % f.sign) * value f.n (y % f.sign)) := by
  unfold Finite at hx hy
  have abs (s : Bool) (a : Nat) : (if s then -↑a else ↑a : Int).natAbs = a := by
    cases s <;> simp
  simp only [mul, Fused.read, Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.ne_of_lt hx,
    Nat.not_lt.mpr (Nat.le_of_lt hy), Nat.ne_of_lt hy, ↓reduceIte, Exact.mul, write,
    Int.natAbs_mul, abs, magnitude]
  exact (Format.packed _ (Nat.lt_of_le_of_lt (round_correct f (Nat.two_pow_pos _) _).1 f.room)).1

variable {a b : Box f}

/-- In both dimensions the intersection is clamped, but a source area
uses the *unclamped* differences. Bound the magnitudes separately. -/
theorem inter_le (hn : f.inf < nan % f.sign) (ha : area nan a < f.inf)
    (hb : area nan b < f.inf) :
    inter nan a b ≤ area nan a ∧ inter nan a b ≤ area nan b := by
  have ma := Nat.mod_eq_of_lt (Nat.lt_trans ha f.room)
  have mb := Nat.mod_eq_of_lt (Nat.lt_trans hb f.room)
  have ⟨ax, ay⟩ := mul_finite hn (show Finite f (area nan a) by rw [Finite, ma]; exact ha)
  have ⟨bx, by'⟩ := mul_finite hn (show Finite f (area nan b) by rw [Finite, mb]; exact hb)
  have ⟨xa, xb⟩ := extent_le hn ax bx
  have ⟨ya, yb⟩ := extent_le hn ay by'
  have px := Nat.lt_of_le_of_lt xa ax
  have py := Nat.lt_of_le_of_lt ya ay
  have m := mul_pack false px py nan
  simp only [Format.pack, Bool.false_eq_true, ↓reduceIte] at m
  rw [inter, m, ← ma, ← mb, area, area, mul_mag ax ay, mul_mag bx by']
  constructor <;> apply round_mono f (Nat.two_pow_pos _) (Nat.two_pow_pos _) <;>
    apply Nat.mul_le_mul_left
  · exact Nat.mul_le_mul (monotone f.nt xa) (monotone f.nt ya)
  · exact Nat.mul_le_mul (monotone f.nt xb) (monotone f.nt yb)

theorem read_pos (h : x < f.inf) :
    read f x = .finite ↑(value f.n x) false := by
  have lt := Nat.lt_trans h f.room
  simp [Fused.read, Nat.mod_eq_of_lt lt, Nat.not_le.mpr lt, Nat.ne_of_lt h,
    Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem read_inf (f : Format) :
    read f f.inf = .infinity false := by
  simp [Fused.read, Nat.mod_eq_of_lt f.room, Nat.not_le.mpr f.room]

theorem sum_pos (hx : x < f.inf) (hy : y < f.inf) (nan : Nat) :
    Sum.add f nan x y = round f 1 (value f.n x + value f.n y) := by
  rw [Sum.add, read_pos hx, read_pos hy, Exact.add, Sum.write_scaled, ← Int.natCast_add]
  simp [-Int.natCast_add, negative, Format.pack]
  omega

theorem sub_pos (hx : x < f.inf) (hy : y ≤ x) (nan : Nat) :
    sub f nan x y = round f 1 (value f.n x - value f.n y) := by
  rw [sub, read_pos hx, read_pos (Nat.lt_of_le_of_lt hy hx), Exact.neg, Exact.add,
    Sum.write_scaled, ← Int.sub_eq_add_neg, ← Int.ofNat_sub (monotone f.nt hy)]
  simp [negative, Format.pack]
  omega

theorem sub_inf (hy : y < f.inf) (nan : Nat) :
    sub f nan f.inf y = f.inf := by
  rw [sub, read_inf, read_pos hy]; rfl

theorem round_ge {i z : Nat} (hi : i ≤ f.inf) (le : value f.n i ≤ z) :
    i ≤ round f 1 z := by
  apply Nat.le_trans (Nat.le_of_eq (round_exact f (by decide : 0 < 1) hi).symm)
  exact round_mono f (by decide) (by decide) (by simpa)

/-- Even if the larger area dwarfs the smaller one, the rounded sum
cannot fall below twice the smaller, unless it has overflowed. -/
theorem sum_bound (hx : x < f.inf) (hy : y < f.inf) (nan : Nat) :
    let s := Sum.add f nan x y
    s = f.inf ∨ (s < f.inf ∧ 2*value f.n (min x y) ≤ value f.n s) := by
  rw [sum_pos hx hy]
  obtain ⟨i, twice⟩ := shifted f (min x y) 1
  rw [Nat.pow_one, Nat.mul_comm] at twice
  have h : value f.n i ≤ value f.n x + value f.n y := by
    have := monotone f.nt (Nat.min_le_left x y)
    have := monotone f.nt (Nat.min_le_right x y)
    omega
  have bound := (round_correct f (by decide : 0 < 1) (value f.n x + value f.n y)).1
  dsimp
  by_cases fin : i ≤ f.inf
  · have le := monotone f.nt (round_ge fin h)
    omega
  · have := round_ge (Nat.le_refl f.inf)
      (Nat.le_trans (monotone f.nt (Nat.le_of_not_ge fin)) h)
    omega

theorem sub_bound {i m s : Nat} (small : i ≤ m) (fin : m < f.inf)
    (sum : s = f.inf ∨ (s < f.inf ∧ 2*value f.n m ≤ value f.n s)) (nan : Nat) :
    m ≤ sub f nan s i ∧ sub f nan s i ≤ f.inf := by
  rcases sum with eq | ⟨hs, twice⟩
  · rw [eq, sub_inf (Nat.lt_of_le_of_lt small fin)]
    omega
  have h := monotone f.nt small
  have le : i ≤ s := (le_value f.nt).mp (by omega)
  rw [sub_pos hs le]
  exact ⟨round_ge (Nat.le_of_lt fin) (by omega), (round_correct f (by decide) _).1⟩

/-- Unsigned area comparisons certify both operands in every pair.
The denominator can be positive infinity, which also passes the
guarded residual test's precondition. -/
theorem bounds (hn : f.inf < nan % f.sign) (ha : area nan a < f.inf)
    (hb : area nan b < f.inf) :
    let m := min (area nan a) (area nan b)
    inter nan a b ≤ m ∧ m ≤ denominator nan a b ∧ denominator nan a b ≤ f.inf := by
  have h := Nat.le_min.mpr (inter_le hn ha hb)
  exact ⟨h, sub_bound h (by omega) (sum_bound ha hb nan) nan⟩

end AsIf.NMS.IoU
