import AsIf.MathCore.SinhOverGrid

/-! The derivative of the logistic function as a quotient of polynomials, for the sweeps of `SinhOverGrid.lean`. -/

namespace AsIf.Quot
open Packed Poly MathCore Grid Hyp
open AsIf.Exp (LN)

/-- `e^y + 2*e^-z + e^-2z*e^-y` for the centre `z` of cell `c`, in units of `2^-548`. -/
def square (c : Int) : List Int := ((plus c).headD 0 + ((Sech.root c*2^(448 - c/32).toNat : Nat) : Int)) :: (plus c).tail

theorem eval_square (c Y : Int) : eval (square c) Y = eval (plus c) Y + ((Sech.root c*2^(448 - c/32).toNat : Nat) : Int) := by
  have e : ∃ a l, plus c = a :: l := by unfold plus pairOf; exact ⟨_, _, rfl⟩
  obtain ⟨a, l, e⟩ := e
  unfold square
  rw [e]
  simp only [List.headD_cons, List.tail_cons, eval]
  omega

/-- `2^j/(e^x + e^-x + 2)`. -/
def slope (j : Nat) : Kind where
  num _ := [2^548]
  den := square
  root := Sech.root
  up c := j - 1 - c/32
  floor _ := 2^548
  pnum g := [((2^(100 + 14*g + j) : Nat) : Int)]
  pden g := Mix.series ⟨1, 1, 2⟩ g 0 inverse
  pfloor g _ := 2^(100 + 14*g + j)
  mix _ _ m w := ⟨-m, -m, ((2^(w+j) : Nat) : Int) - 2*m⟩

end AsIf.Quot
