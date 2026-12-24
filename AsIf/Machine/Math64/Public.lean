import AsIf.Machine.Fuel
import AsIf.Machine.Lift

/-!
The contracts of the public functions, in the form that `real/AsIfReal/Machine` takes. Their
precondition is only that some number of steps is enough, and that holds for all words.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- A callee with these registers only. `lift_program` needs no more, and it has to be compiled, which
a contract with `limit` cannot be: it takes the list of these, and the theorem takes the list of the
contracts, `X64.fn_of (l := callees)`. Both give the same program by definition. -/
def regs (c : Call) : Callee where
  call := c
  f _ _ := 0#64

/-- A function of one double whose definition has a number of steps. -/
noncomputable def unary (f : Nat → W64 → Option W64) (c : Call) : Callee where
  call := c
  pre
    | [x] => Ends (f · x)
    | _ => False
  f
    | 0, [x] => limit (f · x)
    | _, _ => 0#64

/-- A function of two doubles whose definition has a number of steps. -/
noncomputable def binary (f : Nat → W64 → W64 → Option W64) (c : Call) : Callee where
  call := c
  pre
    | [x, y] => Ends (f · x y)
    | _ => False
  f
    | 0, [x, y] => limit (f · x y)
    | _, _ => 0#64

/-- A function of one double without a number of steps. -/
def unary' (f : W64 → W64) (c : Call) : Callee where
  call := c
  f
    | 0, [x] => f x
    | _, _ => 0#64

/-- A function of two doubles without a number of steps. -/
def binary' (f : W64 → W64 → W64) (c : Call) : Callee where
  call := c
  f
    | 0, [x, y] => f x y
    | _, _ => 0#64

end AsIf.Machine.Math64
