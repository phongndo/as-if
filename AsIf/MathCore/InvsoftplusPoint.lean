import AsIf.MathCore.InvsoftplusMain

/-! The checks of `invsoftplusf` at single inputs and midpoints. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

/-- `sizeAt` with one coefficient, as `within` asks: the sum of `x` and the logarithm has two. -/
noncomputable def sizeOne (up : Bool) (c : Nat) : Make := fun R z f => sizeAt up 1 12 14 c R z fun m k =>
  trim R 1 (scaleP ((2^100 : Nat) : Int) m.p) m.e fun m => f m k

/-- The value lies between the neighbours `x` and `y`, away from both. The sweep skips such midpoints in a cell that contains a
power of 2, where it separates the values from the inputs of both binades. -/
def apart (m : Near) (k : Int) (x y : W) : Bool :=
  let h := m.p.headD 0
  let a := ((h - m.e)*((2^(k+249).toNat : Nat) : Int))
  let b := ((h + m.e)*((2^(k+249).toNat : Nat) : Int))
  let v := val x*((2^200 : Nat) : Int)
  let w := val y*((2^200 : Nat) : Int)
  Nat.ble m.p.length 1 && decide (0 ≤ k + 249) && decide (v*(2^28+1) ≤ a*2^28) && decide (b*2^28 ≤ w*(2^28-1)) &&
    (Nat.beq y.toNat (x.toNat+1) && Nat.blt y.toNat 0x7f800000)

/-- No input is next to `log(1 + e^t)` for the midpoint `t` below `s/2^g`. `x` is one of the neighbours. -/
noncomputable def gapOk (g : Nat) (s : Int) (x : W) : Bool :=
  Nat.ble g 79 && forceInt (s*((2^(80-g) : Nat) : Int) - ((2^(79-g) : Nat) : Int)) fun z =>
  Softplus.softplusAt 1 12 14 0 z fun m k => apart m k (x - 1#32) x || apart m k x (x + 1#32)

/-- The skipped midpoints of a walk: the input next to each is right, or there is none. -/
noncomputable def settled (w : Walk) (i n : Nat) : Bool :=
  (((w.r.skip.zip w.words).drop i).take n).all fun p => decide (w.r.hi ≤ w.r.lo + (p.1 : Int)) ||
    (besideOk 12 14 w.r.g (w.r.lo + (p.1 : Int)) p.2 || gapOk w.r.g (w.r.lo + (p.1 : Int)) p.2)

theorem settled_join {w : Walk} {i n j p k : Nat} (h : settled w i n = true) (h' : settled w j p = true)
    (ej : j = i+n) (ek : k = n+p) : settled w i k = true := by
  subst ej ek
  unfold settled at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

end AsIf.Invsoftplus
