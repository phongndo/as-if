import AsIf.MathCore.InvsoftplusAll
import AsIf.MathCore.Sigmoid1Table

/-! The table of `as_if_invsoftplusf_cr`, and the ranges of its inputs. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Grid Sigmoid1

set_option maxRecDepth 100000

/-! The inputs below 1/4, one binade after the other. -/

/-- The lower end of binade `i`, in units of `2^-149`. The subnormal numbers belong to the first binade. -/
def floorOf (i : Nat) : Nat := cond (Nat.beq i 0) 1 (2^(i+23))

theorem edges_below : ((List.range 125).all fun i => edgeAt 8 10 (2^30) (edges.getD i 0) (floorOf i) false) = true := by
  decide +kernel

theorem edges_above : ((List.range 125).all fun i => edgeAt 8 10 (2^30) (edges.getD i 0 - 1) (floorOf i) true) = true := by
  decide +kernel

theorem walks_cover : ((List.range 124).all fun i =>
    coverOk ((walks.filter fun w => w.u == (i : Int) - 150).map (·.r)) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by
  decide +kernel

/-- The parameters that the error bounds rely on. -/
def walkFits (w : Walk) : Bool :=
  w.r.sound && Nat.ble w.r.g 79 && Nat.ble (lossOf (w.u + 150).toNat*2^32*1001) (w.r.rel*1000) && Nat.ble w.r.skip.length w.words.length

theorem walks_fit : walks.all walkFits = true := by decide +kernel

/-! The other inputs. -/

/-- `e^x - 1` up to its term of degree 11. -/
def powers (x : Rat) : Rat :=
  x*(1 + x/2*(1 + x/3*(1 + x/4*(1 + x/5*(1 + x/6*(1 + x/7*(1 + x/8*(1 + x/9*(1 + x/10*(1 + x/11))))))))))

/-- A lower bound of `log e`, for `1 ≤ e`. -/
def logLow (e : Rat) : Rat := 2*((e-1)/(e+1) + ((e-1)/(e+1))^3/3 + ((e-1)/(e+1))^5/5)

/-- The separation of a span exceeds the error of the arithmetic. -/
def Direct.fits (d : Direct) : Bool :=
  let a : Rat := (d.r.lo : Rat)/2^d.r.g
  let b : Rat := (d.r.hi : Rat)/2^d.r.g
  let ρ : Rat := (d.r.rel : Rat)/2^32
  let e := powers a
  d.r.sound && decide (0 < d.r.lo) &&
  cond d.up
    (decide (b ≤ 18) && decide (1 + 1/2^17 ≤ e) &&
      (decide (2180/100 + 10001/10000*((17002/1000 + 215/100*b)/e + 101/100*(1 + 1/e)) ≤ (ρ - 221/100)*logLow e) ||
       decide (0 ≤ a - 1/e) && decide (2180/100 + 10001/10000*((17002/1000 + 215/100*b)/e + 101/100*(1 + 1/e)) ≤ (ρ - 221/100)*(a - 1/e))))
    (let f := powers b + 1/(2:Rat)^34
     decide (1/4 ≤ a) && decide (26/100 ≤ e) && decide (b ≤ 7/10) && decide (f ≤ 1 - 1/(2:Rat)^20) &&
     decide ((cond (decide (5001/10000 ≤ e)) (1576/100) (2326/100)) + 531/100 +
       10001/10000*((18012/1000 + 215/100*b)*((1 + e)/e) + 101/100) ≤ ρ*logLow (1/f)))

theorem directs_fit : directs.all Direct.fits = true := by decide +kernel

theorem direct_cover : coverOk ((directs.filter fun d => !d.up).map (·.r)) false 0x3e800000 (0x3f000000 + (closeLow - 2^23)) = true ∧
    coverOk ((directs.filter fun d => d.up).map (·.r)) false (0x3f000000 + (closeHigh - 2^23)) 0x41900000 = true := by decide +kernel

theorem close_ends : 2^23 ≤ closeLow ∧ closeLow ≤ 11629080 ∧ 11629080 ≤ closeHigh ∧ closeHigh ≤ 2^24 := by decide

theorem close_above_one : 0x3f317218 < 0x3f000000 + (closeHigh - 2^23) := by decide

/-- The size of `1 - e^-x` at an entry from 1/4 on, for `sizeAt`. -/
def sizeOf (x : W) : Nat := cond (Nat.ble 0x3f317218 x.toNat) 1 2

/-- The table entries below 1/4, and the others. -/
theorem entries_ok : (hardWords.all fun x => Nat.blt (x.toNat) (2^31) && Nat.blt 0 x.toNat &&
    cond (Nat.blt x.toNat 0x3e800000) (Nat.blt (2^31) (as_if_invsoftplusf_cr x).toNat &&
      backIs 12 14 (val x).toNat ((as_if_invsoftplusf_cr x).toNat % 2^31))
      (cond (Nat.ble 0x3f317218 x.toNat) (Nat.blt (as_if_invsoftplusf_cr x).toNat (2^31)) (Nat.blt (2^31) (as_if_invsoftplusf_cr x).toNat) &&
        hardOk (sizeOne (Nat.ble 0x3f317218 x.toNat) (sizeOf x)) x ((as_if_invsoftplusf_cr x).toNat % 2^31))) = true := by
  decide +kernel

end AsIf.Invsoftplus
