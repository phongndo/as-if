import AsIf.MathCore.TanfPack

/-!
The packed sweep for the sine and the cosine, on the boxes of `TanfCover.lean`. A box holds the angles `φ + h`, where `φ` is
its centre and the `h` are the same for all boxes of an arc. With `sin (φ+h) = sin φ + cos φ*sin h - sin φ*(1 - cos h)` and
`cos (φ+h) = cos φ - sin φ*sin h - cos φ*(1 - cos h)` a box needs two factors, and the vectors of `sin h` and `cos h - 1` serve
both functions.
-/

namespace AsIf.Sinf
open AsIf.BesselJ (Level levelF)
open AsIf.EFT.Lane AsIf.Trig AsIf.Sweep
open AsIf.Tanf (P horn cosL sinL topE Lat boxes stepF roundF Vecs lanesF)

/-! ### One angle -/

/-- `sin t` and `cos t` in units of `2^-120`, for `t ≤ 4/5` in units of `2^-331`. -/
noncomputable def wave (t : Nat) (f : Nat → Nat → Bool) : Bool :=
  forceNat (Nat.shiftRight t 211) fun p => forceNat (Nat.shiftRight (Nat.mul p p) 120) fun z =>
  forceNat (Nat.shiftRight (Nat.mul p (horn z sinL)) 120) fun s => forceNat (horn z cosL) fun c => f s c

/-- `sin φ` and `cos φ` for `2^-31 ≤ φ ≤ π/2 - 2^-31`. -/
noncomputable def both (φ : Nat) (f : Nat → Nat → Bool) : Bool :=
  and (and (Nat.ble (Nat.pow 2 300) φ) (Nat.ble (Nat.add φ (Nat.pow 2 300)) P))
    (cond (Nat.ble (Nat.add φ φ) P) (wave φ f) (forceNat (Nat.sub P φ) fun t => wave t fun s c => f c s))

/-! ### The vectors

A lane holds a number of size at most `2^54`, plus `2^55`. The numbers are `2^eta*sin h` and `2^eta*(cos h - 1)` in units of
`2^-54`. -/

/-- The doublings, by the angles `E`, `2*E`, ... `s` and `c` hold the two vectors of `n` lanes. -/
noncomputable def turnsF (eta cnt : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun _ n one s c f => f n one s c)
    (fun _ ih E n one s c f => wave E fun sE cE =>
      forceNat (Nat.shiftRight sE 64) fun S => forceNat (Nat.shiftRight cE 64) fun C =>
      forceNat (Nat.shiftRight sE (Nat.sub 66 eta)) fun x =>
      forceNat (Nat.shiftRight (Nat.sub (Nat.pow 2 120) cE) (Nat.sub 66 eta)) fun y =>
      forceNat (Nat.pow 2 (Nat.mul 118 n)) fun top => forceNat (Nat.mul (2^57-1) one) fun mask =>
      forceNat (Nat.sub (Nat.mul (2^56) one) s) fun ns =>
      forceNat (Nat.add (Nat.add C S) (2^56)) fun bias =>
      roundF one mask (Nat.add (Nat.add (Nat.mul C s) (Nat.mul S c)) (Nat.mul (Nat.mul (2^56) (Nat.add (2^55) x)) one))
        bias fun s' =>
      roundF one mask (Nat.add (Nat.add (Nat.mul C c) (Nat.mul S ns)) (Nat.mul (Nat.mul (2^56) (Nat.sub (2^55) y)) one))
        bias fun c' =>
      forceNat (Nat.add s (Nat.mul s' top)) fun s => forceNat (Nat.add c (Nat.mul c' top)) fun c =>
      forceNat (Nat.add one (Nat.mul one top)) fun one =>
      ih (Nat.add E E) (Nat.add n n) one s c f) cnt

/-- The vectors of an arc: `sin h`, `cos h - 1` and `-sin h`, and a bound for the size of a lane. -/
structure Waves where
  v : Vecs
  sn : Nat
  cs : Nat
  ns : Nat

/-- The distance from the midpoints that the lanes must have, when `2^111` is the end of the binade. -/
def thr : Nat := 5*2^68

noncomputable def wavesF (E1 E2 a b eta : Nat) (f : Waves → Bool) : Bool :=
  forceNat (Nat.add (Nat.mul (Nat.div (Nat.pow 2 a) 2) E1) (Nat.mul (Nat.div (Nat.pow 2 b) 2) E2)) fun R =>
  forceNat (Nat.shiftRight R (Nat.sub 277 eta)) fun w =>
  and (and (and (Nat.blt w (2^52)) (Nat.ble (Nat.add a b) 14)) (and (Nat.ble 3 eta) (Nat.ble eta 40)))
  (wave R fun sR cR => forceNat (Nat.sub (2^55) (Nat.shiftRight sR (Nat.sub 66 eta))) fun s =>
  forceNat (Nat.sub (2^55) (Nat.shiftRight (Nat.sub (Nat.pow 2 120) cR) (Nat.sub 66 eta))) fun c =>
  turnsF eta a E1 1 1 s c fun n one s c => turnsF eta b E2 n one s c fun _ one s c =>
  forceNat (Nat.sub (Nat.mul (2^56) one) s) fun ns => forceNat (Nat.add w 128) fun w1 => forceNat (Nat.mul (2^113) one) fun tp =>
  levelF one thr 87 fun l1 => levelF one (2*thr) 85 fun l2 => f ⟨⟨a, b, eta, one, [], w1, 0, 0, l1, l2, tp⟩, s, c, ns⟩)

/-! ### A box -/

/-- All values `Y + X*u + Y*c` of the box from `(i, j)` on are far from the midpoints, or `body` accepts them. If the box reaches over
a power of two, the test uses the finer grid with twice the distance. -/
noncomputable def test (body : Int → Int → Bool) (w : Waves) (Y X u : Nat) (i j : Int) : Bool :=
  forceNat (topE Y 121) fun m => forceNat (Nat.sub (Nat.add m w.v.eta) 56) fun s =>
  forceNat (Nat.shiftRight X s) fun a => forceNat (Nat.shiftRight Y s) fun b => forceNat (Nat.add a b) fun bias =>
  forceNat (Nat.div (Nat.shiftLeft Y 110) (Nat.pow 2 m)) fun t => forceNat (Nat.add (Nat.mul bias w.v.w1) (Nat.pow 2 67)) fun R =>
  and (and (Nat.ble 105 m) (and (Nat.ble R (Nat.pow 2 109)) (Nat.ble bias (Nat.pow 2 58))))
  (forceNat (Nat.add (Nat.mul a u) (Nat.mul b w.cs)) fun acc =>
  cond (and (Nat.ble (Nat.add (Nat.pow 2 110) R) t) (Nat.ble (Nat.add t R) (Nat.pow 2 111)))
    (forceNat (Nat.sub (Nat.add t (Nat.add (Nat.pow 2 113) (Nat.pow 2 86))) (Nat.mul (Nat.pow 2 55) bias)) fun k =>
      lanesF body w.v w.v.l1 acc k i j)
    (forceNat (Nat.sub (Nat.add t (Nat.pow 2 113)) (Nat.mul (Nat.pow 2 55) bias)) fun k => lanesF body w.v w.v.l2 acc k i j))

/-- Both functions on a box. -/
noncomputable def tile (bs bc : Int → Int → Bool) (g : Lat) (w : Waves) (i j : Int) : Bool :=
  forceInt (g.φ (i + ((Nat.div (Nat.pow 2 w.v.a) 2 : Nat):Int)) (j + ((Nat.div (Nat.pow 2 w.v.b) 2 : Nat):Int))) fun φ =>
  both φ.toNat fun s c => and (test bs w s c w.sn i j) (test bc w c s w.ns i j)

/-! ### One input -/

/-- The error bound of the C code: `c0*y` below `1/42`, `c1*y + d` up to `0.7`, then `e`, in units of `2^-48/10^4`, and `ext` in units
of `2^-120`. -/
structure Bound where
  c0 : Nat
  c1 : Nat
  d : Nat
  e : Nat
  ext : Nat

/-- The bound in the binade `t`. The two cases are the two reductions of the argument. -/
def boundOf (t : Nat) : Bound :=
  cond (Nat.blt t 27) ⟨821821, 322000, 34000, 302013, 2^(t+37)⟩ ⟨904904, 405000, 34000, 348700, 2^57⟩

/-- The error that is allowed at the value `Y`. -/
noncomputable def room (r : Bound) (Y : Nat) : Nat :=
  Nat.add (Nat.add (Nat.div (cond (Nat.ble (Nat.add (Nat.mul 42 Y) (2^70)) (2^120)) (Nat.mul r.c0 Y)
    (cond (Nat.ble (Nat.add (Nat.mul 10 Y) (2^70)) (7*2^120)) (Nat.add (Nat.mul r.c1 Y) (Nat.mul r.d (2^120)))
    (Nat.mul r.e (2^120)))) (10000*2^48)) (Nat.shiftRight Y 59)) (Nat.add r.ext 2)

/-- The value is farther than `room` from the midpoints of its binade. -/
noncomputable def clear (r : Bound) (Y : Nat) : Bool :=
  forceNat (Nat.sub (topE Y 121) 24) fun h => and (Nat.ble 1 h) (forceNat (Nat.pow 2 h) fun g =>
  forceNat (Nat.mod Y (Nat.mul 2 g)) fun d =>
  forceNat (room r Y) fun t => and (Nat.blt (Nat.mul 4 t) g) (or (Nat.blt (Nat.add d t) g) (Nat.blt (Nat.add g t) d)))

/-- Nothing has to be shown for the pair, or its value is far from the midpoints, or it is one of the inputs `skip`. -/
noncomputable def leaf (cos : Bool) (skip : List Nat) (r : Bound) (A B : Nat) (g : Lat) (i j : Int) : Bool :=
  forceInt (g.z i j) fun z => forceInt (g.φ i j) fun φ =>
  or (or (decide (z < g.Zlo)) (decide (g.Zhi < z))) (or (or (decide (φ < A)) (decide ((B:Int) < φ)))
    (or (both φ.toNat fun s c => clear r (cond cos c s)) (skip.any fun s => Nat.beq s z.natAbs)))

/-! ### An arc -/

/-- Both signs of the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with an angle between `A` and `B`. -/
noncomputable def signs (body : Lat → Int → Int → Bool) (A B : Nat) (d1 d2 : Int) (E1 E2 a b : Nat) : Bool :=
  and (boxes (body ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩) A B ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩ a b)
    (boxes (body ⟨d1, d2, E1, E2, -(2^24-1), -2^23⟩) A B ⟨d1, d2, E1, E2, -(2^24-1), -2^23⟩ a b)

/-- The angles between `A/2^18` and `B/2^18` quadrants. -/
noncomputable def arcF (t A B d1 d2 a b eta : Nat) (sS sC : List Nat) : Bool :=
  forceNat (Nat.pow 2 (Nat.add 296 t)) fun U => forceNat (Nat.shiftRight (Nat.mul P A) 18) fun A =>
  forceNat (Nat.shiftRight (Nat.mul P B) 18) fun B =>
  stepF U d1 fun d1 E1 => stepF U d2 fun d2 E2 => wavesF E1 E2 a b eta fun w =>
  signs (fun g => tile (leaf false sS (boundOf t) A B g) (leaf true sC (boundOf t) A B g) g w) A B d1 d2 E1 E2 a b

/-- The angles below `N/2^18` quadrants, input by input, or those above `1 - N/2^18` quadrants. -/
noncomputable def tailF (t : Nat) (flip : Bool) (N d1 d2 : Nat) (sS sC : List Nat) : Bool :=
  forceNat (Nat.pow 2 (Nat.add 296 t)) fun U =>
  forceNat (cond flip (Nat.shiftRight (Nat.mul P (Nat.sub (2^18) N)) 18) (Nat.pow 2 300)) fun A =>
  forceNat (cond flip (Nat.sub P (Nat.pow 2 300)) (Nat.shiftRight (Nat.mul P N) 18)) fun B =>
  stepF U d1 fun d1 E1 => stepF U d2 fun d2 E2 =>
  signs (fun g i j => and (leaf false sS (boundOf t) A B g i j) (leaf true sC (boundOf t) A B g i j)) A B d1 d2 E1 E2 0 0

end AsIf.Sinf
