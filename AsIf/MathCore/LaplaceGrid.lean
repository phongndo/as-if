import AsIf.MathCore.ExpGrid

/-! The sweep of `e^t/2` where it is subnormal: that of `e^t` with midpoints one binade lower. -/

namespace AsIf.Laplace
open Packed Poly Sweep Cell Exp

/-- A cell of `Exp.Run` whose results are halved. The spacing of the midpoints changes only below `2^-126`. -/
def tailCell (r : Run) (i : Nat) : Cell := { r.cell i with v := gapOf ((r.c0 + i)/32 - 1) - r.t }

/-- The cells `i, ..., i+n-1` of a run. -/
noncomputable def tailPart (r : Run) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t 6) 6 r.k fun S => every (Cell.clearOnce S r.k r.t 6 r.skip) (tailCell r) i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => every (Cell.clear m r.k r.t r.skip) (tailCell r) i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem tail_join {r : Run} {i n j m k : Nat} (h : tailPart r i n = true) (g : tailPart r j m = true)
    (ej : j = i+n) (ek : k = n+m) : tailPart r i k = true := by
  subst ej ek
  unfold tailPart at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact every_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact every_append h g

theorem tail_sound {r : Run} {i n j : Nat} (h : tailPart r i n = true) (lo : i ≤ j) (hi : j < i+n)
    {m : Nat} (hm : m < (tailCell r j).size) (hs : (tailCell r j).start + m ∉ r.skip) {z : Int}
    (hz : z % 2 = 1) : (tailCell r j).D ≤ ((tailCell r j).a * eval (tailCell r j).p ((tailCell r j).c*m + (tailCell r j).s) -
      z*2^((tailCell r j).v+r.t)).natAbs := by
  unfold tailPart at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    exact Cell.clear_sound (moments_of _ _) (every_sound h lo hi) hm hs hz
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    exact Cell.clearOnce_sound (every_sound h lo hi) hm hs hz

/-- **What a sweep proves.** Every input of a run that is not skipped lies in a cell `c`, and the
polynomial of that cell is separated from every odd multiple of the half spacing. -/
theorem tail_clear {r : Run} (ok : r.sound = true) (h : tailPart r 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ c : Int, 2*c*LN ≤ r.step*s ∧ r.step*s < 2*(c+1)*LN ∧ ∀ z : Int, z % 2 = 1 →
      Exp2.entry (2*(c%32).toNat+1)*(r.rel*2^398) ≤ ((Exp2.entry (2*(c%32).toNat+1) : Int) *
        eval taylor (r.step*s - (2*c+1)*LN) - z*2^gapOf (c/32 - 1)).natAbs := by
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
  have start : (tailCell r (c - r.c0).toNat).start = (max r.lo (ceilDiv (2*c*LN) r.step) - r.lo).toNat := by
    simp only [tailCell, Run.cell, ci]
  have size : (tailCell r (c - r.c0).toNat).size = (min r.hi (ceilDiv (2*(c+1)*LN) r.step) -
      max r.lo (ceilDiv (2*c*LN) r.step)).toNat := by simp only [tailCell, Run.cell, ci]
  have shift : (tailCell r (c - r.c0).toNat).s = r.step*(max r.lo (ceilDiv (2*c*LN) r.step)) - (2*c+1)*LN := by
    simp only [tailCell, Run.cell, ci]
  have scale : (tailCell r (c - r.c0).toNat).v = gapOf (c/32 - 1) - r.t := by simp only [tailCell, Run.cell, ci]
  have lead : (tailCell r (c - r.c0).toNat).a = (Exp2.entry (2*(c%32).toNat+1) : Int) := by
    simp only [tailCell, Run.cell, ci]
  have dist : (tailCell r (c - r.c0).toNat).D = Exp2.entry (2*(c%32).toNat+1)*(r.rel*2^398) := by
    simp only [tailCell, Run.cell, ci]
  have key := tail_sound h (j := (c - r.c0).toNat) (Nat.zero_le _) (by omega)
    (m := (s - max r.lo (ceilDiv (2*c*LN) r.step)).toNat) (z := z)
  rw [start, size, shift, scale, lead, dist] at key
  generalize max r.lo (ceilDiv (2*c*LN) r.step) = a at *
  generalize min r.hi (ceilDiv (2*(c+1)*LN) r.step) = b at *
  have key := key (by omega) (by rwa [show (a - r.lo).toNat + (s - a).toNat = (s - r.lo).toNat by omega]) hz
  have arg : (r.step:Int)*((s-a).toNat : Nat) + (r.step*a - (2*c+1)*LN) = r.step*s - (2*c+1)*LN := by
    rw [show (((s-a).toNat : Nat) : Int) = s - a by omega, Int.mul_sub]; omega
  have g : gapOf (c/32 - 1) - r.t + r.t = gapOf (c/32 - 1) := by unfold gapOf; omega
  have poly : (tailCell r (c - r.c0).toNat).p = taylor := rfl
  have cc : (tailCell r (c - r.c0).toNat).c = r.step := rfl
  rw [poly, cc, arg, g] at key
  exact key

end AsIf.Laplace
