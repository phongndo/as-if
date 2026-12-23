import AsIf.MathCore.AtanGrid
import AsIf.MathCore.AlgTools

/-!
The sweeps of `arctan(x)/x`. The significand `m` of `x` divides the arctangent, so every block divides the
Taylor cubic of the arctangent by `m`, one coefficient after the other. For large `x` the arctangent is
`π/2`, and one sweep serves all exponents.
-/

namespace AsIf.AtOver
open Packed Sweep Alg
open EFT.Lane (forceInt forceInt_eq)
open Atan (U halfPi value terms terms6 terms6_eq valueF valueF_eq Cubic top bot div_eq residue_sub)

set_option exponentiation.threshold 1100

/-! ### The cubic of a quotient -/

/-- `c` is the cubic `R*a` divided by `X+i`, with floors. -/
structure Divided (R X : Nat) (a0 a1 a2 a3 c0 c1 c2 c3 : Int) : Prop where
  e0 : c0 = a0*R/X
  e1 : c1 = (a1*R - c0)/X
  e2 : c2 = (a2*R - c1)/X
  e3 : c3 = (a3*R - c2)/X

/-- `F` bounds the last coefficient. It measures the remainder of the division. -/
noncomputable def divide (R F M X : Nat) (a0 a1 a2 a3 : Int) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceInt (Int.ediv (a0*R) X) fun c0 => forceInt (Int.ediv (a1*R - c0) X) fun c1 =>
  forceInt (Int.ediv (a2*R - c1) X) fun c2 => forceInt (Int.ediv (a3*R - c2) X) fun c3 =>
  cond (Nat.ble c3.natAbs F) (forceNat (residue M c0) fun r0 => forceNat (residue M c1) fun r1 =>
    forceNat (residue M c2) fun r2 => forceNat (residue M c3) fun r3 => f r0 r1 r2 r3 0) false

theorem divide_spec {R F M X : Nat} {a0 a1 a2 a3 : Int} {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : divide R F M X a0 a1 a2 a3 f = true) : ∃ c0 c1 c2 c3, Divided R X a0 a1 a2 a3 c0 c1 c2 c3 ∧ c3.natAbs ≤ F ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) 0 = true := by
  simp only [divide, forceInt_eq, forceNat_eq] at h
  refine ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  cases e : Nat.ble (Int.ediv (a3*R - Int.ediv (a2*R - Int.ediv (a1*R - Int.ediv (a0*R) X) X) X) X).natAbs F with
  | false => rw [e, Bool.cond_false] at h; cases h
  | true => rw [e, Bool.cond_true] at h; exact ⟨Nat.le_of_ble_eq_true e, h⟩

/-- `Atan.coef` before the residues. `c`, `s` and `r` are `C*p*q`, `q^2` and `p^2*q^2`. -/
noncomputable def coef (C p q c s r R F M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.mul p X) fun a => forceNat (Nat.add s (Nat.mul a a)) fun S =>
  forceNat (Nat.mul p a) fun Y =>
  valueF terms6 a q fun v => forceNat (Nat.div (Nat.mul C v) U) fun c0 =>
  forceNat (Nat.div c S) fun c1 => forceNat (Nat.div (Nat.mul c1 Y) S) fun a2 =>
  forceNat (Nat.div (Nat.mul a2 Y) S) fun a3 =>
  forceNat (Nat.div (Nat.mul c1 r) (Nat.mul 3 (Nat.mul S S))) fun b3 =>
  divide R F M X c0 c1 (-(a2:Int)) ((a3:Int) - b3) f

/-- The arctangent of a large number is `π/2`. `A` is `C*π/2`. -/
noncomputable def coefTop (A R F M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  divide R F M X A 0 0 0 f

/-- The cubics that the sweep evaluates. -/
def Good (inf : Bool) (C p q R F X : Nat) (c0 c1 c2 c3 : Int) : Prop :=
  ∃ a0 a1 a2 a3, Divided R X a0 a1 a2 a3 c0 c1 c2 c3 ∧ c3.natAbs ≤ F ∧
    if inf then a0 = (C*halfPi/U : Nat) ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 else Cubic C p q X a0 a1 a2 a3

theorem coef_spec {C p q R F M X g : Nat} {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coef C p q (C*p*q) (q*q) (p*p*(q*q)) R F M X g f = true) :
    ∃ c0 c1 c2 c3 g', Good false C p q R F X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  simp only [coef, forceNat_eq, valueF_eq, terms6_eq, Nat.mul_eq, div_eq, Nat.add_eq] at h
  obtain ⟨c0, c1, c2, c3, q, b, h⟩ := divide_spec h
  exact ⟨c0, c1, c2, c3, 0, ⟨_, _, _, _, q, b, ⟨rfl, rfl, rfl, rfl⟩⟩, h⟩

theorem coefTop_spec {C p q R F M X g : Nat} {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coefTop (C*halfPi/U) R F M X g f = true) :
    ∃ c0 c1 c2 c3 g', Good true C p q R F X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  obtain ⟨c0, c1, c2, c3, q, b, h⟩ := divide_spec h
  exact ⟨c0, c1, c2, c3, 0, ⟨_, _, _, _, q, b, ⟨rfl, rfl, rfl, rfl⟩⟩, h⟩

/-! ### The runs -/

/-- The sweeps work on `arctan(x)*2^shift/m`: `arctan(x)/x` up to 1, and with the exponent of `x`
removed above. -/
def shift (b : Nat) : Nat := cond (Nat.ble b 126) (150-b) 23

/-- The significands from `lo` up to `hi` in blocks of `2^k` from `X`, for the exponent field `b`, or for
`x = ∞` if `inf`. The midpoints are the odd multiples of `2^-h`. In units of `2^-(26+3*k+h)`, the required
distance is `D`, the rest of the Taylor series is at most `E`, and `F` bounds the last coefficients. -/
structure Run where
  inf : Bool
  b : Nat
  h : Nat
  k : Nat
  X : Nat
  n : Nat
  lo : Nat
  hi : Nat
  D : Nat
  E : Nat
  F : Nat
  skip : List Nat

/-- The scale of the arctangent is `2^e`, and the quotient gets another factor `2^r`. -/
def Run.full (u : Run) : Nat := 26 + 3*u.k + u.h + shift u.b
def Run.e (u : Run) : Nat := min 118 u.full
def Run.r (u : Run) : Nat := u.full - u.e

noncomputable def Run.clear (s : Moments) (u : Run) : Bool :=
  forceNat (2^u.e) fun C => forceNat (2^u.r) fun R =>
  cond u.inf (forceNat (Nat.div (Nat.mul C halfPi) U) fun A =>
    sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coefTop A R u.F) u.n u.X 0 u.skip)
  (forceNat (top u.b) fun p => forceNat (bot u.b) fun q =>
  forceNat (C*p*q) fun c => forceNat (q*q) fun qq => forceNat (p*p*qq) fun r =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef C p q c qq r R u.F) u.n u.X 0 u.skip)

/-- What the sweep says about one significand. -/
theorem run_cubic {u : Run} (clear : u.clear (moments (28+6*u.k) u.k) = true) {m : Nat}
    (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.X ≤ Z ∧ Z ≤ m ∧ m < Z + 2^u.k ∧
      Good u.inf (2^u.e) (top u.b) (bot u.b) (2^u.r) u.F Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  cases i : u.inf with
  | true =>
    rw [i, Bool.cond_true] at clear
    exact sweep_sound (moments_of _ _) (fun X g f h => coefTop_spec (X := X) (g := g) (f := f) h) clear lo hi hl
  | false =>
    rw [i, Bool.cond_false] at clear
    exact sweep_sound (moments_of _ _) (fun X g f h => coef_spec (X := X) (g := g) (f := f) h) clear lo hi hl

/-- The distance from the midpoints that a run gives, in units of `2^-200`. -/
def Run.unit (u : Run) : Nat := 2^(200-(26+3*u.k+u.h))
/-- What the series of the arctangent leaves out in the constant term. -/
def Run.rest (u : Run) : Nat := 2^u.e/(13*2^52) + 1
def Run.slack (u : Run) : Nat :=
  powers (2^u.k) + u.F*(2^u.k)^4/u.lo + 2^u.r*(3*powers (2^u.k) + u.E + u.rest + 8)/u.lo + 2
def Run.margin (u : Run) : Nat := (u.D - u.slack)*u.unit

/-- `arctan(x)*2^shift/m` in units of `2^-200`. -/
def exact (b m : Nat) : Nat := 2^200*value (terms 12) (top b*m) (bot b)/U*2^shift b/m
def exactTop (m : Nat) : Nat := 2^200*halfPi/U*2^23/m
def Run.exact (u : Run) (m : Nat) : Nat := cond u.inf (exactTop m) (AtOver.exact u.b m)

/-- The sizes of a run: the rest of the Taylor series, the rest of the arctangent series, the
binade of the results. -/
def Run.ok (u : Run) : Bool :=
  let B := 2^u.k; let C := 2^u.e; let p := top u.b; let q := bot u.b
  let S := q*q + p*u.X*(p*u.X); let Z := u.X + u.n*B
  Nat.ble (26+3*u.k+u.h) 200 && Nat.ble (2^23) u.X && Nat.ble u.X u.lo && Nat.ble u.hi Z && Nat.ble u.hi (2^24) &&
  Nat.ble (4*u.margin) (2^(200-u.h)) && Nat.ble u.slack u.D && Nat.ble 20 u.h && Nat.ble u.h 25 &&
  Nat.ble (powers B) (2^43) &&
  (cond u.inf (Nat.beq u.b 127) (Nat.ble u.b 200 &&
    Nat.ble (C*(p*B)^4*(p*Z)*q*(5*S^2) + C*(p*B)^5*q^5) (u.E*(5*S^5)) &&
    Nat.ble u.E C && Nat.ble u.E (2^90)))

end AsIf.AtOver
