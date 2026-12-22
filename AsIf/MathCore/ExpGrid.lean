import AsIf.MathCore.ExpCell
import AsIf.MathCore.Exp2Grid

/-!
The input line of `exp` and `10^x`, cut into cells of width `ln 2/32` of the exponent. In cell
`c` the function is `2^((2*c+1)/64)` times the exponential of the distance from the centre, which
a Taylor polynomial of degree 5 gives within `2^-48`. An input is `s/2^g`; a run holds the inputs
with one `g` and one sign.
-/

namespace AsIf.Exp
open Packed Poly Sweep Cell Program

/-- `ln 2/64` in units of `2^-80`. -/
def LN : Nat := 13093180052687519395624

def ceilDiv (a : Int) (b : Nat) : Int := -((-a) / (b : Int))

/-- `1/i!` in units of `2^-48`, as coefficients of `Y^i` for `Y` in units of `2^-80`. The value is
in units of `2^-448`. -/
def taylor : List Int := [281474976710656*2^400, 281474976710656*2^320, 140737488355328*2^240,
  46912496118443*2^160, 11728124029611*2^80, 2345624805922]

/-- The inputs `lo ≤ s < hi`. A step of `s` moves the exponent by `step/2^80`. `rel/4` is the
separation from the midpoints in units of `2^-48`. `skip` lists `s - lo` for the inputs that are
closer, in ascending order. Cells are tested in one step each (`one`), or in blocks of `2^k`. -/
structure Run where
  g : Nat
  lo : Int
  hi : Int
  step : Nat
  c0 : Int
  count : Nat
  rel : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

/-- The spacing of the midpoints for a result between `2^K` and `2^(K+1)`: they are odd
multiples of `2^(gapOf K - 548)`, relative to `2^K`. -/
def gapOf (K : Int) : Nat := 524 + (-126 - K).toNat

def Run.cell (r : Run) (i : Nat) : Cell :=
  let c := r.c0 + i
  let a := max r.lo (ceilDiv (2*c*LN) r.step)
  let b := min r.hi (ceilDiv (2*(c+1)*LN) r.step)
  let e : Nat := Exp2.entry (2*(c%32).toNat+1)
  { start := (a - r.lo).toNat, size := (b - a).toNat, a := e, c := r.step,
    s := r.step*a - (2*c+1)*LN, p := taylor, v := gapOf (c/32) - r.t, D := e*(r.rel*2^398) }

/-- The cells `i, ..., i+n-1` of a run. -/
noncomputable def Run.part (r : Run) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t 6) 6 r.k fun S => every (Cell.clearOnce S r.k r.t 6 r.skip) r.cell i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => every (Cell.clear m r.k r.t r.skip) r.cell i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem Run.join {r : Run} {i n j m k : Nat} (h : r.part i n = true) (g : r.part j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.part i k = true := by
  subst ej ek
  unfold Run.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact every_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact every_append h g

theorem Run.part_sound {r : Run} {i n j : Nat} (h : r.part i n = true) (lo : i ≤ j) (hi : j < i+n)
    {m : Nat} (hm : m < (r.cell j).size) (hs : (r.cell j).start + m ∉ r.skip) {z : Int}
    (hz : z % 2 = 1) : (r.cell j).D ≤ ((r.cell j).a * eval (r.cell j).p ((r.cell j).c*m + (r.cell j).s) -
      z*2^((r.cell j).v+r.t)).natAbs := by
  unfold Run.part at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    exact Cell.clear_sound (moments_of _ _) (every_sound h lo hi) hm hs hz
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    exact Cell.clearOnce_sound (every_sound h lo hi) hm hs hz

/-- The cells cover the run. -/
def Run.sound (r : Run) : Bool :=
  decide (0 < r.step) && decide (2*r.c0*LN ≤ r.step*r.lo) &&
  decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*LN) && decide (r.t ≤ 524)

theorem ceilDiv_le {a s : Int} {b : Nat} (hb : 0 < b) (h : a ≤ b*s) : ceilDiv a b ≤ s := by
  have B : (0:Int) < b := by omega
  unfold ceilDiv
  have := (Int.le_ediv_iff_mul_le (a := -s) (b := -a) B).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
  omega

theorem lt_ceilDiv {a s : Int} {b : Nat} (hb : 0 < b) (h : b*s < a) : s < ceilDiv a b := by
  have B : (0:Int) < b := by omega
  unfold ceilDiv
  have := (Int.ediv_lt_iff_lt_mul (a := -a) (b := -s) B).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
  omega

/-- **What a sweep proves.** Every input of a run that is not skipped lies in a cell `c`, and the
polynomial of that cell is separated from every odd multiple of the half spacing. -/
theorem Run.clear {r : Run} (ok : r.sound = true) (h : r.part 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ c : Int, 2*c*LN ≤ r.step*s ∧ r.step*s < 2*(c+1)*LN ∧ ∀ z : Int, z % 2 = 1 →
      Exp2.entry (2*(c%32).toNat+1)*(r.rel*2^398) ≤ ((Exp2.entry (2*(c%32).toNat+1) : Int) *
        eval taylor (r.step*s - (2*c+1)*LN) - z*2^gapOf (c/32)).natAbs := by
  simp only [Run.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, first⟩, last⟩, ht⟩ := ok
  have L0 : (0:Int) < 2*LN := by decide
  let c := r.step*s/(2*LN)
  have c1 : 2*c*LN ≤ r.step*s := by
    have := Int.ediv_mul_le (r.step*s) (show (2*LN:Int) ≠ 0 by omega)
    have e : 2*c*LN = c*(2*LN) := by grind
    rw [e]; exact this
  have c2 : r.step*s < 2*(c+1)*LN := by
    have := Int.lt_ediv_add_one_mul_self (r.step*s) L0
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    rw [e]; exact this
  have S0 : (0:Int) ≤ r.step := by omega
  have up := Int.mul_le_mul_of_nonneg_left lo S0
  have dn := Int.mul_le_mul_of_nonneg_left (show s ≤ r.hi-1 by omega) S0
  have i1 : r.c0 ≤ c := by
    apply Int.not_lt.mp; intro lt
    have := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ r.c0 by omega) (Int.le_of_lt L0)
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    have e' : 2*r.c0*LN = r.c0*(2*LN) := by grind
    omega
  have i2 : c < r.c0+r.count := by
    apply Int.not_le.mp; intro ge
    have := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt L0)
    have e : 2*c*LN = c*(2*LN) := by grind
    have e' : 2*(r.c0+r.count)*LN = (r.c0+r.count)*(2*LN) := by grind
    omega
  refine ⟨c, c1, c2, fun z hz => ?_⟩
  generalize c = c at *
  have ci : r.c0 + ((c - r.c0).toNat : Nat) = c := by omega
  have a1 : max r.lo (ceilDiv (2*c*LN) r.step) ≤ s := Int.max_le.mpr ⟨lo, ceilDiv_le pos c1⟩
  have b1 : s < min r.hi (ceilDiv (2*(c+1)*LN) r.step) := Int.lt_min.mpr ⟨hi, lt_ceilDiv pos c2⟩
  have a0 : r.lo ≤ max r.lo (ceilDiv (2*c*LN) r.step) := Int.le_max_left _ _
  have start : (r.cell (c - r.c0).toNat).start = (max r.lo (ceilDiv (2*c*LN) r.step) - r.lo).toNat := by
    simp only [Run.cell, ci]
  have size : (r.cell (c - r.c0).toNat).size = (min r.hi (ceilDiv (2*(c+1)*LN) r.step) -
      max r.lo (ceilDiv (2*c*LN) r.step)).toNat := by simp only [Run.cell, ci]
  have shift : (r.cell (c - r.c0).toNat).s = r.step*(max r.lo (ceilDiv (2*c*LN) r.step)) - (2*c+1)*LN := by
    simp only [Run.cell, ci]
  have scale : (r.cell (c - r.c0).toNat).v = gapOf (c/32) - r.t := by simp only [Run.cell, ci]
  have lead : (r.cell (c - r.c0).toNat).a = (Exp2.entry (2*(c%32).toNat+1) : Int) := by
    simp only [Run.cell, ci]
  have dist : (r.cell (c - r.c0).toNat).D = Exp2.entry (2*(c%32).toNat+1)*(r.rel*2^398) := by
    simp only [Run.cell, ci]
  have key := Run.part_sound h (j := (c - r.c0).toNat) (Nat.zero_le _) (by omega)
    (m := (s - max r.lo (ceilDiv (2*c*LN) r.step)).toNat) (z := z)
  rw [start, size, shift, scale, lead, dist] at key
  generalize max r.lo (ceilDiv (2*c*LN) r.step) = a at *
  generalize min r.hi (ceilDiv (2*(c+1)*LN) r.step) = b at *
  have key := key (by omega) (by rwa [show (a - r.lo).toNat + (s - a).toNat = (s - r.lo).toNat by omega]) hz
  have arg : (r.step:Int)*((s-a).toNat : Nat) + (r.step*a - (2*c+1)*LN) = r.step*s - (2*c+1)*LN := by
    rw [show (((s-a).toNat : Nat) : Int) = s - a by omega, Int.mul_sub]; omega
  have g : gapOf (c/32) - r.t + r.t = gapOf (c/32) := by unfold gapOf; omega
  have poly : (r.cell (c - r.c0).toNat).p = taylor := rfl
  have cc : (r.cell (c - r.c0).toNat).c = r.step := rfl
  rw [poly, cc, arg, g] at key
  exact key

end AsIf.Exp
