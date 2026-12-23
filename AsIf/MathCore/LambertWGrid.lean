import AsIf.MathCore.ExpPoints
import AsIf.MathCore.LambertWMain
import AsIf.MathCore.Exp2Right

/-!
The rounding midpoints `m` of the results of `lambert_w0f`, and the inputs `m * e^m` that they
belong to. A result rounds wrongly only if an input lies very close to such a number, so the sweeps
walk over the midpoints and separate `m * e^m` from every multiple of the input spacing. The cells
have the width `ln 2/32`, as for `exp`, and `m` enters its polynomial exactly.
-/

namespace AsIf.Lam
open Packed Poly Sweep Cell Program MathCore EFT EFT.Lane Grid
open Exp (LN ceilDiv taylor ceilDiv_le lt_ceilDiv)
open Exp2 (entry entry_size)

/-! The polynomial of a cell. -/

/-- The coefficients of `p + (y+k) * l(y)`. -/
def times (k : Int) : Int → List Int → List Int
  | p, [] => [p]
  | p, a::l => (p + k*a) :: times k a l

theorem eval_times (k p : Int) (l : List Int) (y : Int) : eval (times k p l) y = p + (y+k)*eval l y := by
  induction l generalizing p with
  | nil => simp [times, eval]
  | cons a l ih => simp only [times, eval, ih]; grind

/-- The coefficients of `h + e * l(y)`. -/
def lift (h e : Int) : List Int → List Int
  | [] => [h]
  | a::l => (h + e*a) :: l.map (e*·)

theorem eval_map (e : Int) (l : List Int) (y : Int) : eval (l.map (e*·)) y = e*eval l y := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp only [List.map_cons, eval, ih]; grind

theorem eval_lift (h e : Int) (l : List Int) (y : Int) : eval (lift h e l) y = h + e*eval l y := by
  cases l with
  | nil => simp [lift, eval]
  | cons a l => simp only [lift, eval, eval_map]; grind

/-- The midpoints `h*(2*s+1)/2^80` for `lo ≤ s < hi`, all of one sign. `rel/4` is the separation of
`m * e^m` from the inputs, relative to it and in units of `2^-48`. `skip` lists `s - lo` for the
midpoints that are closer. Cells are tested in one step each (`one`), or in blocks of `2^k`. -/
structure Walk where
  h : Nat
  lo : Int
  hi : Int
  c0 : Int
  count : Nat
  rel : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

/-- The midpoint in units of `2^-80`. -/
def Walk.point (r : Walk) (s : Int) : Int := r.h*(2*s+1)

/-- The binary exponent of the inputs, at most, in units of the cell. -/
def scaleAt (e z : Nat) : Nat := Nat.log2 (e*z*63/64)

def Walk.least (r : Walk) (c : Int) : Nat := cond (decide (0 ≤ r.lo))
  (max (2*c*LN) (r.h*(2*r.lo))).toNat (max (-(2*(c+1)*LN)) (r.h*(2*-r.hi))).toNat

def Walk.most (r : Walk) (c : Int) : Nat := cond (decide (0 ≤ r.lo))
  (min (2*(c+1)*LN) (r.h*(2*r.hi))).toNat (min (-(2*c*LN)) (r.h*(2*-r.lo))).toNat

def Walk.cell (r : Walk) (i : Nat) : Cell :=
  let c := r.c0 + i
  let a := max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h))
  let b := min r.hi (ceilDiv (2*(c+1)*LN - r.h) (2*r.h))
  let e : Nat := entry (2*(c%32).toNat+1)
  let q := scaleAt e (r.least c)
  { start := (a - r.lo).toNat, size := (b - a).toNat, a := 1, c := 2*r.h,
    s := r.h*(2*a+1) - (2*c+1)*LN, p := lift (2^(q+424)) e (times ((2*c+1)*LN) 0 taylor), v := q+424 - r.t,
    D := e*(r.rel*(r.most c*2^398)) }

/-- The cells `i, ..., i+n-1` of a walk. -/
noncomputable def Walk.part (r : Walk) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t 7) 7 r.k fun S => every (Cell.clearOnce S r.k r.t 7 r.skip) r.cell i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => every (Cell.clear m r.k r.t r.skip) r.cell i n)

theorem Walk.join {r : Walk} {i n j m k : Nat} (h : r.part i n = true) (g : r.part j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.part i k = true := by
  subst ej ek
  unfold Walk.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact every_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact every_append h g

theorem Walk.part_sound {r : Walk} {i n j : Nat} (h : r.part i n = true) (lo : i ≤ j) (hi : j < i+n)
    {m : Nat} (hm : m < (r.cell j).size) (hs : (r.cell j).start + m ∉ r.skip) {z : Int}
    (hz : z % 2 = 1) : (r.cell j).D ≤ ((r.cell j).a * eval (r.cell j).p ((r.cell j).c*m + (r.cell j).s) -
      z*2^((r.cell j).v+r.t)).natAbs := by
  unfold Walk.part at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    exact Cell.clear_sound (moments_of _ _) (every_sound h lo hi) hm hs hz
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    exact Cell.clearOnce_sound (every_sound h lo hi) hm hs hz

/-- The cells cover the walk. -/
def Walk.sound (r : Walk) : Bool :=
  decide (0 < r.h) && decide (2*r.c0*LN ≤ r.h*(2*r.lo+1)) &&
  decide (r.h*(2*r.hi-1) < 2*(r.c0+r.count)*LN) && decide (r.t ≤ 424) &&
  (decide (0 < r.lo) || decide (r.hi < 0))

theorem LN_pos : (0:Int) < 2*LN := by decide

/-- What the bounds of a cell say about the midpoint, in magnitude. -/
theorem Walk.bounds {r : Walk} {c s : Int} (pos : 0 < r.h) (side : 0 < r.lo ∨ r.hi < 0) (lo : r.lo ≤ s)
    (hi : s < r.hi) (c1 : 2*c*LN ≤ r.point s) (c2 : r.point s < 2*(c+1)*LN) :
    r.least c ≤ (r.point s).natAbs ∧ (r.point s).natAbs ≤ r.most c ∧ 0 < r.least c := by
  have H : (0:Int) < r.h := by omega
  unfold Walk.least Walk.most Walk.point at *
  have up {a b : Int} (h : a ≤ b) : r.h*a ≤ r.h*b := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt H)
  have gt {a : Int} (h : 0 < a) : 0 < (r.h:Int)*a := Int.mul_pos H h
  generalize 2*(c+1)*LN = B at *
  generalize 2*c*LN = A at *
  rcases side with p | n
  · rw [decide_eq_true (show 0 ≤ r.lo by omega), cond_t, cond_t]
    have a := up (show 2*r.lo ≤ 2*s+1 by omega)
    have b := up (show 2*s+1 ≤ 2*r.hi by omega)
    have c := gt (show 0 < 2*r.lo by omega)
    generalize (r.h:Int)*(2*r.lo) = P at *
    generalize (r.h:Int)*(2*r.hi) = Q at *
    generalize (r.h:Int)*(2*s+1) = Z at *
    omega
  · rw [decide_eq_false (show ¬ 0 ≤ r.lo by omega), cond_f, cond_f]
    have a := up (show 2*s+1 ≤ -(2*-r.hi) by omega)
    have b := up (show -(2*-r.lo) ≤ 2*s+1 by omega)
    have c := gt (show 0 < 2*-r.hi by omega)
    rw [Int.mul_neg] at a b
    generalize (r.h:Int)*(2*-r.lo) = P at *
    generalize (r.h:Int)*(2*-r.hi) = Q at *
    generalize (r.h:Int)*(2*s+1) = Z at *
    omega

theorem scaleAt_le {e z : Nat} (he : 2 ≤ e) (hz : 0 < z) : 64*2^scaleAt e z ≤ 63*(e*z) := by
  have big : 2*1 ≤ e*z := Nat.mul_le_mul he hz
  have ne : e*z*63/64 ≠ 0 := by omega
  have := Nat.log2_self_le ne
  unfold scaleAt
  omega

/-- **What a sweep proves.** For a midpoint that is not skipped, `m * e^m` is separated from all
multiples of the spacing of the inputs. -/
theorem Walk.clear {r : Walk} (ok : r.sound = true) (h : r.part 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ (c : Int) (q : Nat), 2*c*LN ≤ r.point s ∧ r.point s < 2*(c+1)*LN ∧
      64*2^q ≤ 63*(entry (2*(c%32).toNat+1)*(r.point s).natAbs) ∧ ∀ z : Int,
      entry (2*(c%32).toNat+1)*(r.rel*((r.point s).natAbs*2^398)) ≤
        ((entry (2*(c%32).toNat+1) : Int)*(r.point s*eval taylor (r.point s - (2*c+1)*LN)) -
          z*2^(q+425)).natAbs := by
  simp only [Walk.sound, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pos, first⟩, last⟩, ht⟩, side⟩ := ok
  have H : (0:Int) < r.h := by omega
  have H2 : 0 < 2*r.h := by omega
  let c := r.point s/(2*LN)
  have c1 : 2*c*LN ≤ r.point s := by
    have := Int.ediv_mul_le (r.point s) (show (2*LN:Int) ≠ 0 by decide)
    have e : 2*c*LN = c*(2*LN) := by grind
    rw [e]; exact this
  have c2 : r.point s < 2*(c+1)*LN := by
    have := Int.lt_ediv_add_one_mul_self (r.point s) LN_pos
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    rw [e]; exact this
  have up : (r.h:Int)*(2*r.lo+1) ≤ r.point s := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have dn : r.point s ≤ r.h*(2*r.hi-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have i1 : r.c0 ≤ c := by
    apply Int.not_lt.mp; intro lt
    have := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ r.c0 by omega) (Int.le_of_lt LN_pos)
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    have e' : 2*r.c0*LN = r.c0*(2*LN) := by grind
    omega
  have i2 : c < r.c0+r.count := by
    apply Int.not_le.mp; intro ge
    have := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt LN_pos)
    have e : 2*c*LN = c*(2*LN) := by grind
    have e' : 2*(r.c0+r.count)*LN = (r.c0+r.count)*(2*LN) := by grind
    omega
  generalize c = c at *
  obtain ⟨b1, b2, b3⟩ := Walk.bounds pos side lo hi c1 c2
  have e2 : 2 ≤ entry (2*(c%32).toNat+1) := by
    have := (entry_size (j := 2*(c%32).toNat+1) (by omega)).1
    omega
  refine ⟨c, scaleAt (entry (2*(c%32).toNat+1)) (r.least c), c1, c2, ?_, fun z => ?_⟩
  · exact Nat.le_trans (scaleAt_le e2 b3) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b1))
  have ci : r.c0 + ((c - r.c0).toNat : Nat) = c := by omega
  -- The bounds of the cell in `s`.
  have pt : r.point s = ((2*r.h : Nat) : Int)*s + r.h := by
    unfold Walk.point; push_cast; grind
  have a1 : max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h)) ≤ s :=
    Int.max_le.mpr ⟨lo, ceilDiv_le H2 (by omega)⟩
  have b1' : s < min r.hi (ceilDiv (2*(c+1)*LN - r.h) (2*r.h)) :=
    Int.lt_min.mpr ⟨hi, lt_ceilDiv H2 (by omega)⟩
  have a0 : r.lo ≤ max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h)) := Int.le_max_left _ _
  generalize hq : scaleAt (entry (2*(c%32).toNat+1)) (r.least c) = q
  have shape : r.cell (c - r.c0).toNat =
      { start := (max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h)) - r.lo).toNat,
        size := (min r.hi (ceilDiv (2*(c+1)*LN - r.h) (2*r.h)) -
          max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h))).toNat,
        a := 1, c := 2*r.h,
        s := r.h*(2*(max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h)))+1) - (2*c+1)*LN,
        p := lift (2^(q+424)) (entry (2*(c%32).toNat+1)) (times ((2*c+1)*LN) 0 taylor), v := q+424 - r.t,
        D := entry (2*(c%32).toNat+1)*(r.rel*(r.most c*2^398)) } := by
    simp only [Walk.cell, ci, hq]
  have key := Walk.part_sound h (j := (c - r.c0).toNat) (Nat.zero_le _) (by omega)
    (m := (s - max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h))).toNat) (z := 2*z+1)
  rw [shape] at key
  dsimp only at key
  generalize max r.lo (ceilDiv (2*c*LN - r.h) (2*r.h)) = a at *
  generalize min r.hi (ceilDiv (2*(c+1)*LN - r.h) (2*r.h)) = b at *
  have key := key (by omega) (by rwa [show (a - r.lo).toNat + (s - a).toNat = (s - r.lo).toNat by omega])
    (by omega)
  have arg : (2*r.h:Int)*((s-a).toNat : Nat) + (r.h*(2*a+1) - (2*c+1)*LN) = r.point s - (2*c+1)*LN := by
    rw [show (((s-a).toNat : Nat) : Int) = s - a by omega]
    unfold Walk.point; grind
  rw [arg, show q+424 - r.t + r.t = q+424 by omega, eval_lift, eval_times, Int.sub_add_cancel] at key
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b2))) ?_
  refine Nat.le_trans key (Nat.le_of_eq (congrArg Int.natAbs ?_))
  rw [show q+425 = q+424+1 by omega, Int.pow_succ]
  grind

end AsIf.Lam
