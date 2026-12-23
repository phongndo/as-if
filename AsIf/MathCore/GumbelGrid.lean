import AsIf.MathCore.AtanGrid
import AsIf.MathCore.Exp2Grid

/-!
The sweeps of `exp (-exp (-x))`. Both exponentials are computed with integers in units of `2^-100`: a table of the 64
powers `2^(j/64)` and twelve terms of the series. For every block of inputs, a Taylor cubic around its start stays away
from the midpoints, except at listed inputs.
-/

namespace AsIf.Gumbel
open Packed Sweep Alg
open Atan (residue_sub)
open Exp2 (entry)

set_option exponentiation.threshold 1100

/-! ### The exponential -/

/-- `2^100`. -/
def U : Nat := 1267650600228229401496703205376
/-- `log 2`. -/
def ln2 : Nat := 878668439483319573618263538048

/-- The coefficients `1/i!`. -/
def facts : List Nat := [
  1267650600228229401496703205376, 1267650600228229401496703205376,
  633825300114114700748351602688, 211275100038038233582783867562, 52818775009509558395695966890,
  10563755001901911679139193378, 1760625833650318613189865563, 251517976235759801884266509,
  31439747029469975235533313, 3493305225496663915059257, 349330522549666391505925,
  31757320231787853773265]

theorem units_ok : U = 2^100 ∧ facts = (List.range 12).map (fun i => U/((List.range i).foldl (fun a j => a*(j+1)) 1)) := by
  decide +kernel

/-- `l_0 + v*(l_1 + v*(l_2 + ...))`. -/
def rise : List Nat → Nat → Nat
  | [], _ => 0
  | c::l, v => c + v*rise l v/U

/-- `e^z` for `z = Z/2^100` is `growM Z/2^100 * 2^(growN Z/64)`. -/
def growN (Z : Nat) : Nat := 64*Z/ln2
def growM (Z : Nat) : Nat := entry (growN Z%64)*rise facts ((64*Z - growN Z*ln2)/64)/U

/-- `e^-z` for `z = Z/2^100` is `fallM Z/2^100 / 2^fallQ Z`. -/
def fallN (Z : Nat) : Nat := 64*Z/ln2 + 1
def fallQ (Z : Nat) : Nat := (fallN Z + 63)/64
def fallM (Z : Nat) : Nat := entry (64*fallQ Z - fallN Z)*rise facts ((fallN Z*ln2 - 64*Z)/64)/U

/-- `e^-x` in units of `2^-100` for `x = Z/2^100`, or `x = -Z/2^100` if `neg`. -/
def expo (neg : Bool) (Z : Nat) : Nat := cond neg (growM Z*2^(growN Z/64)) (fallM Z/2^fallQ Z)

/-! The same for the kernel. -/

attribute [local irreducible] U ln2 facts entry

noncomputable def riseF (l : List Nat) (v : Nat) : Nat :=
  List.rec 0 (fun c _ ih => Nat.add c (Nat.div (Nat.mul v ih) U)) l

theorem riseF_eq (l : List Nat) (v : Nat) : riseF l v = rise l v := by
  induction l with
  | nil => rfl
  | cons c l ih => unfold rise; rw [← ih]; unfold riseF; generalize U = D; rfl

noncomputable def growF (Z : Nat) (f : Nat → Bool) : Bool :=
  forceNat (Nat.mul 64 Z) fun Y => forceNat (Nat.div Y ln2) fun n =>
  forceNat (Nat.div (Nat.sub Y (Nat.mul n ln2)) 64) fun r => forceNat (entry (Nat.mod n 64)) fun t =>
  forceNat (Nat.div (Nat.mul t (riseF facts r)) U) fun M => forceNat (Nat.mul M (2^(Nat.div n 64))) f

theorem growF_eq (Z : Nat) (f : Nat → Bool) : growF Z f = f (growM Z*2^(growN Z/64)) := by
  simp only [growF, forceNat_eq, riseF_eq, Nat.mul_eq, Atan.div_eq, Atan.mod_eq, Nat.sub_eq]
  rfl

noncomputable def fallF (Z : Nat) (f : Nat → Nat → Bool) : Bool :=
  forceNat (Nat.mul 64 Z) fun Y => forceNat (Nat.add (Nat.div Y ln2) 1) fun n =>
  forceNat (Nat.div (Nat.add n 63) 64) fun q => forceNat (Nat.div (Nat.sub (Nat.mul n ln2) Y) 64) fun r =>
  forceNat (entry (Nat.sub (Nat.mul 64 q) n)) fun t =>
  forceNat (Nat.div (Nat.mul t (riseF facts r)) U) fun M => f M q

theorem fallF_eq (Z : Nat) (f : Nat → Nat → Bool) : fallF Z f = f (fallM Z) (fallQ Z) := by
  simp only [fallF, forceNat_eq, riseF_eq, Nat.mul_eq, Atan.div_eq, Nat.sub_eq, Nat.add_eq]
  rfl

noncomputable def expoF (neg : Bool) (Z : Nat) (f : Nat → Bool) : Bool :=
  cond neg (growF Z f) (fallF Z fun M q => forceNat (Nat.div M (2^q)) f)

theorem expoF_eq (neg : Bool) (Z : Nat) (f : Nat → Bool) : expoF neg Z f = f (expo neg Z) := by
  cases neg
  · simp only [expoF, expo, Bool.cond_false, fallF_eq, forceNat_eq, Atan.div_eq]
  · simp only [expoF, expo, Bool.cond_true, growF_eq]

/-! ### The exact result and the Taylor cubic -/

/-- The distance of neighbouring inputs with the exponent field `b`, and the input with the significand `m`. -/
def step (b : Nat) : Nat := 2^(b-50)
def rate (neg : Bool) (b m : Nat) : Nat := expo neg (m*step b)

/-- `C*exp (-E/2^100)`. -/
def value (E C : Nat) : Nat := fallM E*C/2^(100+fallQ E)

/-- The slope of the exponent for a step of the significand. -/
def slope (d E : Nat) : Nat := E*d/U

/-- The terms of the cubic of `C*exp (-exp (-x))`. The input is `m*d` in units of `2^-100`, and `e` is `slope d E`. -/
def term1 (c e : Nat) : Nat := c*e/U
def term2 (c e : Nat) : Nat := c*(e*e)/2^201
def term2' (c d e : Nat) : Nat := c*(e*d)/2^201
def term3 (c d e : Nat) : Nat := c*(e*(e*e + d*d))/(6*2^300)
def term3' (c d e : Nat) : Nat := c*(e*e*d)/2^301

/-- The cubic in the number of the input, from the significand `X` on. -/
structure Cubic (neg : Bool) (b C X : Nat) (c0 c1 c2 c3 : Int) : Prop where
  c0 : c0 = (value (rate neg b X) C : Nat)
  c1 : c1 = cond neg (-1) 1*(term1 (value (rate neg b X) C) (slope (step b) (rate neg b X)) : Nat)
  c2 : c2 = (term2 (value (rate neg b X) C) (slope (step b) (rate neg b X)) : Nat) -
    (term2' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) : Nat)
  c3 : c3 = cond neg (-1) 1*((term3 (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) : Nat) -
    (term3' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) : Nat))

/-- `d` is `step b`. -/
noncomputable def coef (neg : Bool) (d C M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.mul X d) fun Z => expoF neg Z fun E => fallF E fun m q =>
  forceNat (Nat.div (Nat.mul m C) (2^(Nat.add 100 q))) fun c =>
  forceNat (Nat.div (Nat.mul E d) U) fun e => forceNat (Nat.mul e e) fun s =>
  forceNat (Nat.div (Nat.mul c e) U) fun c1 => forceNat (Nat.div (Nat.mul c s) (2^201)) fun a2 =>
  forceNat (Nat.div (Nat.mul c (Nat.mul e d)) (2^201)) fun b2 =>
  forceNat (Nat.div (Nat.mul c (Nat.mul e (Nat.add s (Nat.mul d d)))) (6*2^300)) fun a3 =>
  forceNat (Nat.div (Nat.mul c (Nat.mul s d)) (2^301)) fun b3 =>
  cond neg
    (f (Nat.mod c M) (Nat.mod (Nat.add 0 (Nat.sub M (Nat.mod c1 M))) M)
      (Nat.mod (Nat.add a2 (Nat.sub M (Nat.mod b2 M))) M) (Nat.mod (Nat.add b3 (Nat.sub M (Nat.mod a3 M))) M) 0)
    (f (Nat.mod c M) (Nat.mod c1 M)
      (Nat.mod (Nat.add a2 (Nat.sub M (Nat.mod b2 M))) M) (Nat.mod (Nat.add a3 (Nat.sub M (Nat.mod b3 M))) M) 0)

theorem coef_spec {neg : Bool} {b C M X g : Nat} (hM : 0 < M) {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coef neg (step b) C M X g f = true) :
    ∃ c0 c1 c2 c3 g', Cubic neg b C X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  have nat (n : Nat) : residue M n = n % M := by unfold residue; omega
  have h : cond neg
      (f (value (rate neg b X) C % M) ((0 + (M - term1 (value (rate neg b X) C) (slope (step b) (rate neg b X)) % M)) % M)
        ((term2 (value (rate neg b X) C) (slope (step b) (rate neg b X)) +
          (M - term2' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) % M)) % M)
        ((term3' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) +
          (M - term3 (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) % M)) % M) 0)
      (f (value (rate neg b X) C % M) (term1 (value (rate neg b X) C) (slope (step b) (rate neg b X)) % M)
        ((term2 (value (rate neg b X) C) (slope (step b) (rate neg b X)) +
          (M - term2' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) % M)) % M)
        ((term3 (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) +
          (M - term3' (value (rate neg b X) C) (step b) (slope (step b) (rate neg b X)) % M)) % M) 0) = true := by
    simp only [coef, expoF_eq, fallF_eq, forceNat_eq, Nat.mul_eq, Atan.div_eq, Nat.add_eq, Nat.sub_eq, Atan.mod_eq] at h
    exact h
  refine ⟨_, _, _, _, 0, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  generalize value (rate neg b X) C = c at *
  generalize slope (step b) (rate neg b X) = e at *
  generalize term1 c e = t1 at *
  generalize term2 c e = t2 at *
  generalize term2' c (step b) e = u2 at *
  generalize term3 c (step b) e = t3 at *
  generalize term3' c (step b) e = u3 at *
  cases neg with
  | false =>
    rw [Bool.cond_false] at h
    rw [Bool.cond_false, Int.one_mul, Int.one_mul, nat, nat, residue_sub hM, residue_sub hM]
    exact h
  | true =>
    rw [Bool.cond_true] at h
    rw [Bool.cond_true, show (-1 : Int)*(t1 : Nat) = ((0 : Nat) : Int) - (t1 : Nat) by omega,
      show (-1 : Int)*((t3 : Nat) - (u3 : Nat)) = ((u3 : Nat) : Int) - (t3 : Nat) by omega,
      nat, residue_sub hM, residue_sub hM, residue_sub hM]
    exact h

/-! ### The runs -/

/-- The significands from `lo` up to `hi` of the exponent field `b` in blocks of `2^k` from `X`. The midpoints are the
odd multiples of `2^-h`. In units of `2^-(26+3*k+h)`, the required distance is `D` and the rest of the Taylor series is
at most `R`. The rate `exp (-x)` is at most `2^e`. -/
structure Run where
  neg : Bool
  b : Nat
  h : Nat
  k : Nat
  e : Nat
  X : Nat
  n : Nat
  lo : Nat
  hi : Nat
  D : Nat
  R : Nat
  skip : List Nat

def Run.full (u : Run) : Nat := 26+3*u.k+u.h

noncomputable def Run.clear (s : Moments) (u : Run) : Bool :=
  forceNat (step u.b) fun d => forceNat (2^u.full) fun C =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef u.neg d C) u.n u.X 0 u.skip

/-- What the sweep says about one significand. -/
theorem run_cubic {u : Run} (clear : u.clear (moments (28+6*u.k) u.k) = true) {m : Nat}
    (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.X ≤ Z ∧ Z ≤ m ∧ m < Z + 2^u.k ∧ Cubic u.neg u.b (2^u.full) Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  exact sweep_sound (moments_of _ _) (fun X g f h => coef_spec (X := X) (g := g) (f := f) (Nat.two_pow_pos _) h)
    clear lo hi hl

/-- The least and the largest rate of a run. -/
def Run.low (u : Run) : Nat := rate u.neg u.b (cond u.neg u.lo (u.hi-1))
def Run.high (u : Run) : Nat := rate u.neg u.b (cond u.neg (u.hi-1) u.lo)

/-- The largest result of a run, in units of `2^-(26+3*k+h)`. -/
def Run.top (u : Run) : Nat := value u.low (2^u.full) + 1

/-- The relative error of the arithmetic for the rate `E`, in units of `2^-100`. -/
def errAt (b e E : Nat) : Nat := (E*(21 + 5*2^(b-126)) + (18 + 5*2^e)*U)/2^48 + 1

/-- The distance of the exact result from the midpoints, and the largest error of the arithmetic. -/
def Run.slack (u : Run) : Nat := 3*powers (2^u.k) + u.R + u.top*(u.high + U)/(U*2^92) + 8
def Run.need (u : Run) : Nat := u.top*errAt u.b u.e u.high/U + 1

/-- The rest of the Taylor series: `R` is at least `top*t^4*(E^4 + 7*E^3 + 8*E^2 + 2*E)/22` for `t = 2^(k+b-150)`. -/
def restOk (u : Run) (E : Nat) : Bool :=
  Nat.ble (u.top*(2^u.k)^4*(E^4 + 7*E^3*U + 8*E^2*U^2 + 2*E*U^3)) (u.R*(22*U^4*2^(4*(150-u.b))))

/-- The sizes of a run. -/
def Run.ok (u : Run) : Bool :=
  Nat.ble 99 u.b && Nat.ble u.b 131 && Nat.ble u.k 13 && Nat.ble u.h 150 && Nat.ble 25 u.h && Nat.ble u.e 7 &&
  Nat.ble (2^23) u.X && Nat.beq u.X u.lo && Nat.blt u.lo u.hi && Nat.ble u.hi (u.X + u.n*2^u.k) && Nat.ble u.hi (2^24) &&
  Nat.ble (u.high*(2^20+1)) (2^(u.e+120)) && Nat.ble (u.high*2^u.k*32) (U*2^(150-u.b)) && Nat.ble (u.k+u.b) 144 &&
  restOk u u.high && Nat.ble (u.slack + u.need + 1) u.D && Nat.ble (2*u.D) (2^(26+3*u.k)) &&
  (Nat.beq u.h 150 || Nat.ble (2^84 + 2^10) (value u.high (2^(u.h+60)))) &&
  Nat.ble (value u.low (2^(u.h+60)) + 2^10) (2^85) && Nat.ble u.top (2^91) && Nat.ble ((u.hi-1)*step u.b) (20*U)

end AsIf.Gumbel
