import AsIf.MathCore.TanfCover

/-!
The tangent of one angle in fixed point, and the test that it is away from the midpoints of its binade. Angles have units of `2^-331`,
the sine and the cosine of `2^-120`, the tangent of `2^-110`.
-/

namespace AsIf.Tanf
open AsIf.EFT.Lane AsIf.Trig AsIf.Sweep

/-- `1 - z/c1*(1 - z/c2*(...))`. The list holds `c*2^120`. -/
noncomputable def horn (z : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (Nat.pow 2 120) (fun c _ ih => Nat.sub (Nat.pow 2 120) (Nat.div (Nat.mul z ih) c)) l

/-- `(2k+1)*(2k+2)` and `(2k+2)*(2k+3)`, times `2^120`. -/
def cosL : List Nat := [
  0x2000000000000000000000000000000, 0xc000000000000000000000000000000, 0x1e000000000000000000000000000000,
  0x38000000000000000000000000000000, 0x5a000000000000000000000000000000, 0x84000000000000000000000000000000,
  0xb6000000000000000000000000000000, 0xf0000000000000000000000000000000, 0x132000000000000000000000000000000,
  0x17c000000000000000000000000000000]
def sinL : List Nat := [
  0x6000000000000000000000000000000, 0x14000000000000000000000000000000, 0x2a000000000000000000000000000000,
  0x48000000000000000000000000000000, 0x6e000000000000000000000000000000, 0x9c000000000000000000000000000000,
  0xd2000000000000000000000000000000, 0x110000000000000000000000000000000, 0x156000000000000000000000000000000,
  0x1a4000000000000000000000000000000]

/-- The tangent of `φ`. With `flip` it is the inverse of the tangent of `π/2 - φ`. -/
noncomputable def tanF (cs sn : List Nat) (flip : Bool) (φ : Nat) (f : Nat → Bool) : Bool :=
  forceNat (cond flip (Nat.sub P φ) φ) fun t => forceNat (Nat.shiftRight t 211) fun p => forceNat (Nat.shiftRight (Nat.mul p p) 120) fun z =>
  forceNat (horn z cs) fun c => forceNat (Nat.shiftRight (Nat.mul p (horn z sn)) 120) fun s =>
  forceNat (cond flip (Nat.div (Nat.shiftLeft c 110) s) (Nat.div (Nat.shiftLeft s 110) c)) f

/-- The exponent of `v`, from `n-1` downwards. -/
noncomputable def topE (v : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n ih => cond (Nat.ble (Nat.pow 2 n) v) n ih) n

/-- An arc: the angles from `A` to `B`, the error `c*2^-48*T + ext*(1+T^2)` of the C code (`ext` in units of `2^-110`), and a bound for the
exponent of `T`. -/
structure Arc where
  flip : Bool
  A : Nat
  B : Nat
  c : Nat
  ext : Nat
  top : Nat

/-- `tanF` can be used at the angle, and it gives a number below `2^top`. -/
noncomputable def tanG (r : Arc) (φ : Nat) (f : Nat → Bool) : Bool :=
  forceNat (cond r.flip (Nat.sub P φ) φ) fun t => and (and (Nat.ble (Nat.pow 2 300) t) (Nat.ble t (Nat.div (Nat.pow 2 333) 5)))
    (tanF cosL sinL r.flip φ fun T => and (and (Nat.ble 1 T) (Nat.blt T (Nat.pow 2 r.top))) (f T))

/-- The error that is allowed at the tangent `T`. -/
def room (r : Arc) (T : Nat) : Nat := Nat.add (Nat.add (Nat.shiftRight (Nat.mul r.c T) 48) (Nat.shiftRight (Nat.mul r.ext (Nat.add (Nat.pow 2 220) (Nat.mul T T))) 220)) (Nat.pow 2 48)

/-- `tan φ` is farther than `room` from the midpoints of its binade. -/
noncomputable def deep (r : Arc) (φ : Nat) : Bool :=
  tanG r φ fun T => forceNat (Nat.sub (topE T r.top) 24) fun h => and (Nat.ble 1 h)
  (forceNat (Nat.pow 2 h) fun g => forceNat (Nat.mod T (Nat.mul 2 g)) fun d => forceNat (room r T) fun t =>
  and (Nat.blt (Nat.mul 4 t) g) (or (Nat.blt (Nat.add d t) g) (Nat.blt (Nat.add g t) d)))

/-- Nothing has to be shown for the pair, or its value is far from the midpoints, or it is one of the inputs `skip`. -/
noncomputable def leaf (skip : List Nat) (r : Arc) (g : Lat) (i j : Int) : Bool :=
  forceInt (g.z i j) fun z => forceInt (g.φ i j) fun φ =>
  or (or (decide (z < g.Zlo)) (decide (g.Zhi < z))) (or (or (decide (φ < r.A)) (decide ((r.B:Int) < φ)))
    (or (deep r φ.toNat) (skip.any fun s => Nat.beq s z.natAbs)))

end AsIf.Tanf
