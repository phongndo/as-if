import AsIf.MathCore.ErfcxMain
import AsIf.MathCore.ErfcfPatch
import AsIf.MathCore.ErfcxFast

/-!
Polynomials for `erfcx`. Up to 10 they solve the differential equation `y' = 2xy - 1` of `M(x) = √π/2*erfcx x` around the
points `±i/32`. From 10 on they are Taylor polynomials of the asymptotic series, and the kernel checks them against the
series itself.
-/

namespace AsIf.Erfcx
open MathCore EFT EFT.Lane Alg Packed Sweep Poly Erf Mills
open Cell (forceInts forceInts_eq)
open Arc (lineFrom)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### Up to 10 -/

/-- `M(-i/32) = √π*exp((i/32)^2) - M(i/32)` in units of `2^-110`. -/
def leftAt (i : Nat) : Int := ((2^(319+(gaussAt 2 i).2)/(kappa*(gaussAt 2 i).1) : Nat) : Int) - ratioAt 2 i
/-- `M(±i/32)`. -/
def pointAt (neg : Bool) (i : Nat) : Int := cond neg (leftAt i) (ratioAt 2 i)
/-- The values for negative inputs are taken in units of this power of two, so that they are at most 1. -/
def shiftAt (neg : Bool) (i : Nat) : Nat := cond neg ((gaussAt 2 i).2+1) 0
/-- The constant of the equation of `M(±x)`. -/
def slopeOf (neg : Bool) : Int := cond neg (2^120) (-2^120)

/-- `M(±(i+t)/32)` as a polynomial in `t`. -/
def xCell (neg : Bool) (i : Nat) : List Int := grow 2 i 5 5 24 0 0 (pointAt neg i) (slopeOf neg)
noncomputable def xCellI (neg : Bool) (i : Nat) (f : List Int → α) : α :=
  forceInt (pointAt neg i) fun p => forceInt (slopeOf neg) fun b => growI 2 i 5 5 24 0 0 p b f
theorem xCellI_eq (neg : Bool) (i : Nat) (f : List Int → α) : xCellI neg i f = f (xCell neg i) := by
  simp only [xCellI, forceInt_eq, growI_eq, xCell]

/-- Its residual. -/
noncomputable def xOk (neg : Bool) (i : Nat) : Bool :=
  xCellI neg i fun C => forceInt (slopeOf neg) fun b => residN 2 i 5 5 0 0 b C 0 fun t => Nat.ble t (2^(31+shiftAt neg i))
theorem xOk_spec {neg : Bool} {i : Nat} (h : xOk neg i = true) :
    total (resid 2 i 5 5 0 0 (slopeOf neg) (xCell neg i)) ≤ 2^(31+shiftAt neg i) := by
  simp only [xOk, xCellI_eq, forceInt_eq, residN_eq, Nat.ble_eq, Nat.add_zero] at h
  exact h

/-- `erfcx(±m/2^g)` as a polynomial in `m - i*2^(g-5)`, in units of `2^-xScale`, and divided by `2^shiftAt`. -/
def xLine (neg : Bool) (i g : Nat) : List Int := lineFrom (g-5) 24 (scaled kappa (xCell neg i))
def xScale (g : Nat) : Nat := 208 + 24*(g-5)
noncomputable def xLineI (neg : Bool) (i g : Nat) (f : List Int → α) : α :=
  xCellI neg i fun C => scaledI kappa C fun C => forceInts (lineFrom (g-5) 24 C) f
theorem xLineI_eq (neg : Bool) (i g : Nat) (f : List Int → α) : xLineI neg i g f = f (xLine neg i g) := by
  simp only [xLineI, xCellI_eq, scaledI_eq, forceInts_eq, xLine]

/-- The relative error in units of `2^-48`. The exponential of `x^2 ≤ 2^e` adds `24+5*2^e`. -/
def epsOf (neg : Bool) : Nat → Nat → Nat
  | 1, e => cond neg 7 11 + (24+5*2^e)
  | 2, e => cond neg 10 53 + (24+5*2^e)
  | 3, e => cond neg 10 170 + (24+5*2^e)
  | _, e => cond neg (24+5*2^e) 27
/-- The error near 0, relative to the argument and in units of `2^-60` and of the values. -/
def sideErr (neg : Bool) (g : Nat) : Nat := cond neg (cond (Nat.beq g 28) 120000 40000) (cond (Nat.beq g 28) 240000 80000)

/-- The branches: 0 up to 1/16, 1 up to 1/2, 2 up to 1, 3 up to 3/2, and 4 up to 10. -/
noncomputable def needAt (neg : Bool) (b g e U : Nat) (L : List Int) (o : Int) (u : Band) : Nat :=
  cond (Nat.beq b 0) (sideErr neg g*(u.lo+u.n)) (needOf (epsOf neg b e) U g (eval L ((cond neg u.last u.lo : Nat) - o)))
noncomputable def needBy (neg : Bool) (b g e U : Nat) (u : Piece) (first last : Int) : Nat :=
  cond (Nat.beq b 0) (sideErr neg g*(u.band.lo+u.band.n)) (needOf (epsOf neg b e) U g (cond neg last first))
theorem needBy_eq (neg : Bool) (b g e U : Nat) (L : List Int) (o : Int) (u : Piece) :
    needBy neg b g e U u (eval L ((u.band.lo:Int)-o)) (eval L ((u.band.last:Int)-o)) = needAt neg b g e U L o u.band := by
  cases neg <;> rfl

noncomputable def xClear (ok : Many) (neg : Bool) (b g : Nat) (p : Patch) : Bool :=
  Nat.ble p.e 7 && Nat.ble ((p.last+1)^2) (2^(p.e+2*g)) && Nat.ble (p.i*2^(g-5)) (p.first+2^(g-5)) &&
  Nat.ble p.last ((p.i+1)*2^(g-5)) && chain p.last p.pieces p.first && xOk neg p.i && p.pieces.all (fun u => Nat.beq u.g g) &&
  xLineI neg p.i g fun L => forceNat (xScale g + shiftAt neg p.i) fun U =>
    ok L U ((p.i*2^(g-5) : Nat) : Int) ((shiftAt neg p.i : Nat) : Int) (2^(g-5)) (needBy neg b g p.e U) p.pieces

theorem xClear_spec {ok : Many} (sound : ok.Sound) {neg : Bool} {b g : Nat} {p : Patch} (h : xClear ok neg b g p = true) :
    p.e ≤ 7 ∧ (p.last+1)^2 ≤ 2^(p.e+2*g) ∧ p.i*2^(g-5) ≤ p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧
    chain p.last p.pieces p.first = true ∧ xOk neg p.i = true ∧ ∀ u ∈ p.pieces, u.g = g ∧
      u.Fine (xLine neg p.i g) (xScale g + shiftAt neg p.i) ((p.i*2^(g-5) : Nat) : Int) ((shiftAt neg p.i : Nat) : Int)
        (needAt neg b g p.e (xScale g + shiftAt neg p.i) (xLine neg p.i g) ((p.i*2^(g-5) : Nat) : Int) u.band) := by
  simp only [xClear, xLineI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, s⟩, k⟩ := h
  refine ⟨a, b, c, d, e, f, fun u hu => ⟨s u hu, ?_⟩⟩
  have := sound k u hu
  rwa [needBy_eq] at this

/-- The value at `±m/2^g` is between the midpoints next to `y`. -/
noncomputable def xAt (neg : Bool) (i g m : Nat) (y : W) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) && xOk neg i &&
  xLineI neg i g fun L => forceNat (xScale g) fun T => forceNat (2^(xScale g+shiftAt neg i-78)) fun R =>
    Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S => inside T S R y.toNat
theorem xAt_spec {neg : Bool} {i g m : Nat} {y : W} (h : xAt neg i g m y = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧ xOk neg i = true ∧
    inside (xScale g) (eval (xLine neg i g) ((m:Int)-(i*2^(g-5) : Nat))) (2^(xScale g+shiftAt neg i-78) : Nat) y.toNat = true := by
  simp only [xAt, xLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The value at `-m/2^g`, less `eps*2^-48` of it, is above the last midpoint `2^128 - 2^103`. -/
noncomputable def xOver (eps i g m : Nat) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) && xOk true i &&
  xLineI true i g fun L => forceNat (2^(xScale g+shiftAt true i-78)) fun R =>
    Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S =>
      decide (((2^25-1)*2^(xScale g+103+48) : Nat) < (S - (R:Int))*((2^48-eps : Nat) : Int))
theorem xOver_spec {eps i g m : Nat} (h : xOver eps i g m = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧ xOk true i = true ∧
    (((2^25-1)*2^(xScale g+103+48) : Nat) : Int) <
      (eval (xLine true i g) ((m:Int)-(i*2^(g-5) : Nat)) - (2^(xScale g+shiftAt true i-78) : Nat))*((2^48-eps : Nat) : Int) := by
  simp only [xOver, xLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

noncomputable def xRuns (neg : Bool) (g : Nat) (hard : List W) (code : W → (W → Bool) → Bool) (p : Patch) : Bool :=
  xLineI neg p.i g fun L => forceNat (xScale g) fun T => forceNat (2^(xScale g+shiftAt neg p.i-78)) fun R =>
  p.pieces.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (wordOf g m) fun a => hard.contains a || code a fun y =>
      Arc.evalI L ((m:Int)-(p.i*2^(g-5) : Nat)) fun S => inside T S R y.toNat
theorem xRuns_spec {neg : Bool} {g : Nat} {hard : List W} {code : W → (W → Bool) → Bool} {p : Patch}
    (h : xRuns neg g hard code p = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) (soft : wordOf g m ∉ hard) :
    code (wordOf g m) (fun y => inside (xScale g) (eval (xLine neg p.i g) ((m:Int)-(p.i*2^(g-5) : Nat)))
      (2^(xScale g+shiftAt neg p.i-78) : Nat) y.toNat) = true := by
  simp only [xRuns, xLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h | h
  · omega
  · exact absurd h soft
  · exact h

/-! ### From 10 on -/

/-- `(2n-1)!!` -/
def oddFact : Nat → Nat
  | 0 => 1
  | n+1 => oddFact n*(2*n+1)
/-- The coefficients of `x*(1+t/v)^-s` from `t^j` on, where `x` is the first one. -/
def recip (v s : Nat) : Nat → Nat → Int → List Int
  | 0, _, x => [x]
  | k+1, j, x => x :: recip v s k (j+1) (-x*((s+j : Nat) : Int)/(((j+1)*v : Nat) : Int))
noncomputable def recipI (v s : Nat) : Nat → Nat → Int → (List Int → α) → α
  | 0, _, x, f => f [x]
  | k+1, j, x, f => forceInt (-x*((s+j : Nat) : Int)/(((j+1)*v : Nat) : Int)) fun y => recipI v s k (j+1) y fun l => f (x::l)
theorem recipI_eq (v s k j : Nat) (x : Int) (f : List Int → α) : recipI v s k j x f = f (recip v s k j x) := by
  induction k generalizing j x f with
  | zero => rfl
  | succ k ih => simp only [recipI, forceInt_eq, ih, recip]

/-- The first coefficient of the term `n` of the series, in units of `2^-130`. -/
def leadOf (k v n : Nat) : Int :=
  ((cond (Nat.beq (n%2) 0) 1 (-1) : Int)*(oddFact n*2^(130+13*n) : Nat))/((2^(2*k*n)*v^(2*n+1) : Nat) : Int)
/-- The sum of the terms below `n`. -/
def farSum (k v : Nat) : Nat → List Int
  | 0 => []
  | n+1 => plus (farSum k v n) (recip v (2*n+1) 9 0 (leadOf k v n))
noncomputable def farSumI (k v : Nat) : Nat → (List Int → α) → α
  | 0, f => f []
  | n+1, f => farSumI k v n fun l => forceInt (leadOf k v n) fun x => recipI v (2*n+1) 9 0 x fun r => plusI l r f
theorem farSumI_eq (k v n : Nat) (f : List Int → α) : farSumI k v n f = f (farSum k v n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [farSumI, ih, forceInt_eq, recipI_eq, plusI_eq, farSum]

/-- The number of terms for `2^k ≤ x < 2^(k+1)`. -/
def termsOf (k : Nat) : Nat :=
  [0, 0, 0, 16, 11, 8, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD k 1

/-- `Σ (-1)^n*(2n-1)!!*2^((13-2k)*n)*(v+t)^-(2n+1)` in units of `2^-90`, for `|t| ≤ 1`. -/
def farCell (k v : Nat) : List Int := Erf.floorAll (2^40) (farSum k v (termsOf k))
noncomputable def farCellI (k v : Nat) (f : List Int → α) : α :=
  farSumI k v (termsOf k) fun l => Erf.floorI (2^40) l f


/-! ### The continued fraction of the code -/

/-- One level: `1 + (k-1/2)/(z + k/r)` for `r = A/B`, as a fraction of polynomials in `z`. -/
def levelStep (k : Nat) (p : List Int × List Int) : List Int × List Int :=
  let d := plus (0 :: scaled 2 p.1) (scaled (2*k : Nat) p.2)
  (plus d (scaled (2*k-1 : Nat) p.1), d)
/-- The eight levels of the code. -/
def levelPolys : List Int × List Int := levelStep 1 (levelStep 2 (levelStep 3 (levelStep 4 (levelStep 5 (levelStep 6
  (levelStep 7 (levelStep 8 ([1], [1]))))))))
/-- `(2z)^n` times the first `n+1` terms of `Σ (-1)^n*(2n-1)!!/(2z)^n`. -/
def seriesPoly : Nat → List Int
  | 0 => [1]
  | n+1 => plus (0 :: scaled 2 (seriesPoly n)) [(cond (Nat.beq ((n+1)%2) 0) 1 (-1) : Int)*(oddFact (n+1) : Nat)]
/-- The sum of the magnitudes of the terms at `c`. -/
def weigh (c : Nat) : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + c*weigh c l
/-- `(2z)^15*(B - A*S)`. -/
def levelDiff : List Int := plus (List.replicate 15 0 ++ scaled (2^15) levelPolys.2) (scaled (-1) (times levelPolys.1 (seriesPoly 15)))
theorem level_ok : weigh 100 levelDiff*2^63 ≤ 2^15*256*100^23 ∧ levelDiff.length = 24 ∧ levelPolys.2.length = 9 ∧
    levelPolys.2.getD 8 0 = 256 ∧ levelPolys.2.all (0 ≤ ·) = true := by decide +kernel
/-- The first omitted term at `z = 100`. -/
theorem level_term : oddFact 16*2^64 ≤ 200^16 := by decide +kernel
/-- The powers of `v+t`. -/
def powers (v : Nat) : Nat → List Int
  | 0 => [1]
  | n+1 => times [(v:Int), 1] (powers v n)
noncomputable def powersI (v : Nat) : Nat → (List Int → α) → α
  | 0, f => f [1]
  | n+1, f => powersI v n fun l => timesI [(v:Int), 1] l f

/-- The series times `2^(2k(N-1))*(v+t)^(2N-1)`, for `N = n+1` terms. -/
def farSeries (k v : Nat) : Nat → List Int
  | 0 => [1]
  | n+1 => plus (scaled (2^(2*k)) (times [((v*v : Nat) : Int), ((2*v : Nat) : Int), 1] (farSeries k v n)))
      [(cond (Nat.beq ((n+1)%2) 0) 1 (-1) : Int)*(oddFact (n+1)*2^(13*(n+1)) : Nat)]
noncomputable def farSeriesI (k v : Nat) : Nat → (List Int → α) → α
  | 0, f => f [1]
  | n+1, f => farSeriesI k v n fun l => timesI [((v*v : Nat) : Int), ((2*v : Nat) : Int), 1] l fun l =>
    forceInt (2^(2*k)) fun c => scaledI c l fun l =>
    forceInt ((cond (Nat.beq ((n+1)%2) 0) 1 (-1) : Int)*(oddFact (n+1)*2^(13*(n+1)) : Nat)) fun c => plusI l [c] f

/-- The difference of both sides. -/
def farDiff (k v : Nat) : List Int :=
  plus (scaled (2^(2*k*(termsOf k-1))) (times (farCell k v) (powers v (2*termsOf k-1))))
    (scaled (-2^90) (farSeries k v (termsOf k-1)))
noncomputable def farOk (k v : Nat) : Bool :=
  farCellI k v fun C => powersI v (2*termsOf k-1) fun P => timesI C P fun A => forceInt (2^(2*k*(termsOf k-1))) fun c =>
  scaledI c A fun A => farSeriesI k v (termsOf k-1) fun B => scaledI (-2^90) B fun B => plusI A B fun D =>
  totalN D 0 fun t => Nat.ble (t*2^76) (2^(2*k*(termsOf k-1)+90)*(v-1)^(2*termsOf k-1)) && Nat.ble 2 v

/-- `2^k*erfcx(m*2^(k-23))` as a polynomial in `m - v*2^16`, in units of `2^-326`. -/
def farLine (k v : Nat) : List Int := lineFrom 16 9 (scaled kappa (farCell k v))
noncomputable def farLineI (k v : Nat) (f : List Int → α) : α :=
  farCellI k v fun C => scaledI kappa C fun C => forceInts (lineFrom 16 9 C) f

/-- The first omitted term is small. For `k ≥ 25` this is not needed. -/
def farTerm (k : Nat) : Bool :=
  Nat.ble (oddFact (termsOf k)*2^(13*termsOf k+64)) (2^(2*k*termsOf k)*(cond (Nat.beq k 3) 160 128)^(2*termsOf k))

/-- The word `m*2^(k-23)`. -/
def bigWord (k m : Nat) : W := BitVec.ofNat 32 ((k+126)*2^23+m)

/-- The error of the polynomial in units of `2^-326`. From `2^25` on it contains the second term of the series. -/
def farErr (k : Nat) : Nat := cond (Nat.blt k 25) (2^264) (2^275)
/-- Its part of the distance, in units of `2^-80`. -/
def farSlack (k : Nat) : Nat := cond (Nat.blt k 25) (2^21) (2^30)

/-- The other error is `eps*2^-48` relative. `E` is the exponent of the values. -/
noncomputable def farClear (ok : Many) (k eps : Nat) (E : Int) (p : Patch) : Bool :=
  Nat.ble (p.i*2^16) (p.first+2^16) && Nat.ble p.last ((p.i+1)*2^16) && chain p.last p.pieces p.first && farOk k p.i &&
  p.pieces.all (fun u => Nat.beq u.g 20 && Nat.ble u.j 2) &&
  farLineI k p.i fun L => forceNat eps fun eps => forceNat (farSlack k) fun slack =>
    ok L 326 ((p.i*2^16 : Nat) : Int) E (2^16) (fun _ A _ => needOf eps 326 20 A + slack) p.pieces
noncomputable def farAt (k v m : Nat) (y : W) : Bool :=
  Nat.ble (v*2^16) (m+2^16) && Nat.ble m ((v+1)*2^16) && farOk k v &&
  farLineI k v fun L => Arc.evalI L ((m:Int)-(v*2^16 : Nat)) fun S => forceNat (326+k) fun T => inside T S (farErr k) y.toNat
/-- The code at the listed inputs, with the exponents `ks`. -/
noncomputable def farRuns (k : Nat) (ks : List Nat) (hard : List W) (code : Nat → W → (W → Bool) → Bool) (p : Patch) : Bool :=
  farLineI k p.i fun L => p.pieces.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    Arc.evalI L ((m:Int)-(p.i*2^16 : Nat)) fun S => ks.all fun j => forceNat (326+j) fun T => forceWord (bigWord j m) fun a =>
      hard.contains a || code j a fun y => inside T S (farErr k) y.toNat

theorem farCellI_eq (k v : Nat) (f : List Int → α) : farCellI k v f = f (farCell k v) := by
  simp only [farCellI, farSumI_eq, floorI_eq, farCell]
theorem powersI_eq (v n : Nat) (f : List Int → α) : powersI v n f = f (powers v n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [powersI, ih, timesI_eq, powers]
theorem farSeriesI_eq (k v n : Nat) (f : List Int → α) : farSeriesI k v n f = f (farSeries k v n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [farSeriesI, ih, timesI_eq, forceInt_eq, scaledI_eq, plusI_eq, farSeries]
theorem farLineI_eq (k v : Nat) (f : List Int → α) : farLineI k v f = f (farLine k v) := by
  simp only [farLineI, farCellI_eq, scaledI_eq, forceInts_eq, farLine]

theorem farOk_spec {k v : Nat} (h : farOk k v = true) :
    total (farDiff k v)*2^76 ≤ 2^(2*k*(termsOf k-1)+90)*(v-1)^(2*termsOf k-1) ∧ 2 ≤ v := by
  simp only [farOk, farCellI_eq, powersI_eq, timesI_eq, forceInt_eq, scaledI_eq, farSeriesI_eq, plusI_eq, totalN_eq,
    Nat.add_zero, Bool.and_eq_true, Nat.ble_eq] at h
  exact h

theorem farClear_spec {ok : Many} (sound : ok.Sound) {k eps : Nat} {E : Int} {p : Patch} (h : farClear ok k eps E p = true) :
    p.i*2^16 ≤ p.first+2^16 ∧ p.last ≤ (p.i+1)*2^16 ∧ chain p.last p.pieces p.first = true ∧ farOk k p.i = true ∧
    ∀ u ∈ p.pieces, u.g = 20 ∧ u.j ≤ 2 ∧ u.Fine (farLine k p.i) 326 ((p.i*2^16 : Nat) : Int) E
      (needOf eps 326 20 (eval (farLine k p.i) ((u.band.lo:Int)-(p.i*2^16 : Nat))) + farSlack k) := by
  simp only [farClear, farLineI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, fun u hu => ⟨(h.1.2 u hu).1, (h.1.2 u hu).2, sound h.2 u hu⟩⟩

theorem farAt_spec {k v m : Nat} {y : W} (h : farAt k v m y = true) :
    v*2^16 ≤ m+2^16 ∧ m ≤ (v+1)*2^16 ∧ farOk k v = true ∧
    inside (326+k) (eval (farLine k v) ((m:Int)-(v*2^16 : Nat))) (farErr k) y.toNat = true := by
  simp only [farAt, farLineI_eq, Arc.evalI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem farRuns_spec {k : Nat} {ks : List Nat} {hard : List W} {code : Nat → W → (W → Bool) → Bool} {p : Patch}
    (h : farRuns k ks hard code p = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) {j : Nat} (hj : j ∈ ks) (soft : bigWord j m ∉ hard) :
    code j (bigWord j m) (fun y => inside (326+j) (eval (farLine k p.i) ((m:Int)-(p.i*2^16 : Nat))) (farErr k) y.toNat) = true := by
  simp only [farRuns, farLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h
  · omega
  · rcases h j hj with h | h
    · exact absurd h soft
    · exact h

/-- Normal results have the same midpoints for all exponents. -/
theorem ok_shift {L : List Int} {U : Nat} {o : Int} {need : Nat} {u : Piece} {k l : Nat} (j2 : u.j ≤ 2) (hk : k ≤ 124)
    (hl : l ≤ 124) (h : u.Fine L U o (-(k:Int)) need) : u.Fine L U o (-(l:Int)) need := by
  have e : (-126-(-(k:Int)-u.j)).toNat = (-126-(-(l:Int)-u.j)).toNat := by omega
  exact { h with grid := e ▸ h.grid }

end AsIf.Erfcx
