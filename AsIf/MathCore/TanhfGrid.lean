import AsIf.MathCore.SinhOverGrid

/-! `tanh x` and `tanh x/x` as quotients of polynomials, for the sweeps of `SinhOverGrid.lean`. -/

namespace AsIf.Quot
open Packed Poly Sweep MathCore Grid Hyp
open AsIf.Exp (LN)

theorem eval_append_zero (p : List Int) (Y : Int) : eval (p ++ [0]) Y = eval p Y := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp only [List.cons_append, eval, ih]

theorem eval_times (z : Int) (p : List Int) (Y : Int) : eval (times z p) Y = (z + Y)*eval p Y := by
  unfold times
  rw [eval_blend 1 (by simp), eval_append_zero, eval_scale]
  simp only [eval]
  grind

/-- `tanh x`. -/
def tanhKind : Kind where
  num := minus
  den := plus
  root _ := 2^100
  up _ := 0
  floor _ := 2^546
  pnum g := Mix.series ⟨1, -1, 0⟩ g 0 inverse
  pden g := Mix.series ⟨1, 1, 0⟩ g 0 inverse
  pfloor g lo := lo.toNat*2^(100 + 13*g)
  mix _ _ m w := ⟨((2^w : Nat) : Int) - m, -(((2^w : Nat) : Int) + m), 0⟩

/-- `tanh x/x`. -/
def tanhOver : Kind where
  num := minus
  den c := times ((2*c+1)*LN) (plus c)
  root _ := 2^100
  up _ := 80
  floor _ := 2^546
  pnum g := (Mix.series ⟨1, -1, 0⟩ g 0 inverse).tail.map (·*((2^g : Nat) : Int))
  pden g := Mix.series ⟨1, 1, 0⟩ g 0 inverse
  pfloor g _ := 2^(100 + 14*g)
  mix g s m w := ⟨((2^(w+g) : Nat) : Int) - m*s, -(((2^(w+g) : Nat) : Int) + m*s), 0⟩

end AsIf.Quot
