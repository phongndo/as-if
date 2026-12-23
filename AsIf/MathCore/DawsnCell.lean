import AsIf.MathCore.DawsnTail
import AsIf.MathCore.DawsnTable
import AsIf.MathCore.ErfcxCell

/-!
Polynomials for Dawson's function `D`. Up to 10 they solve `y' = 1 - 2xy` around the points `i/32`, and the kernel checks
the polynomials of the code against them. From 10 on they are Taylor polynomials of the asymptotic series.
-/

namespace AsIf.Dawsn
open MathCore EFT EFT.Lane Alg Packed Sweep Poly Erf Mills
open Cell (forceInts forceInts_eq)
open Arc (lineFrom)
open Erfcx (oddFact recip recipI recipI_eq termsOf powers powersI powersI_eq bigWord)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### Up to 10 -/

/-- `D(i/32)` in units of `2^-110`. -/
def pointAt (i : Nat) : Nat := dawsnT.getD i 0
/-- `D((i+t)/32)` as a polynomial in `t`. -/
def dCell (i : Nat) : List Int := grow (-2) i 5 5 24 0 0 (pointAt i) (2^120)
noncomputable def dCellI (i : Nat) (f : List Int → α) : α :=
  forceInt (pointAt i) fun p => forceInt (2^120) fun b => growI (-2) i 5 5 24 0 0 p b f
theorem dCellI_eq (i : Nat) (f : List Int → α) : dCellI i f = f (dCell i) := by
  simp only [dCellI, forceInt_eq, growI_eq, dCell]

/-- The residual is small, and the polynomial ends at the next value of the table. -/
noncomputable def stepOk (i : Nat) : Bool :=
  dCellI i fun C => forceInt (2^120) fun b => (residN (-2) i 5 5 0 0 b C 0 fun t => Nat.ble t (2^23)) &&
    Arc.evalI C 1 fun y => decide ((y - pointAt (i+1)).natAbs ≤ 2^4)
theorem stepOk_spec {i : Nat} (h : stepOk i = true) :
    total (resid (-2) i 5 5 0 0 (2^120) (dCell i)) ≤ 2^23 ∧ (eval (dCell i) 1 - pointAt (i+1)).natAbs ≤ 2^4 := by
  simp only [stepOk, dCellI_eq, forceInt_eq, residN_eq, Arc.evalI_eq, Nat.ble_eq, Nat.add_zero, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h
theorem steps_ok : ((List.range 321).all stepOk) = true := by decide +kernel
theorem table_start : pointAt 0 = 0 := by decide +kernel
/-- The maximum is between 7/8 and 1. -/
theorem table_peak : 2*28*pointAt 28 + 2^80 ≤ 32*2^110 ∧ 32*2^110 + 2^80 ≤ 2*32*pointAt 32 := by decide +kernel

/-- `D(m/2^g)` as a polynomial in `m - i*2^(g-5)`, in units of `2^-dScale`. -/
def dLine (i g : Nat) : List Int := lineFrom (g-5) 24 (dCell i)
def dScale (g : Nat) : Nat := 110 + 24*(g-5)
noncomputable def dLineI (i g : Nat) (f : List Int → α) : α := dCellI i fun C => forceInts (lineFrom (g-5) 24 C) f
theorem dLineI_eq (i g : Nat) (f : List Int → α) : dLineI i g f = f (dLine i g) := by
  simp only [dLineI, dCellI_eq, forceInts_eq, dLine]

/-- The branches: 0 up to 1/2, 1 up to 1, 2 up to 5/4, 3 to 6 the segments, and 7 from 8 on. The errors are in units of
`2^-48`, up to 5/4 relative to the argument. -/
def epsOf (b : Nat) : Nat := [10, 28, 285, 64, 30, 8, 3, 4].getD b 0
/-- The part of the approximation in the cell `i`, in units of `2^-60`. In the cell 0 it is relative to `t`. -/
def fitOf (b i : Nat) : Nat := cond (Nat.beq b 0) (8*i+1) ([0, 2000, 270000, 91000, 28500, 9500, 1800].getD b 0)
def nearNeed (b g e : Nat) : Nat := epsOf b*(cond (Nat.ble b 2) e (2^g))*2^12 + 2^16

/-- The coefficients that the code uses. -/
def codeT (b : Nat) : List DF :=
  cond (Nat.ble b 2) (lowT ASIF_DAWSN_M0 ++ (topT ASIF_DAWSN_M0 20).map fun w => ⟨w, 0#32⟩)
    (lowT (segC (b-3)) ++ (topT (segC (b-3)) 18).map fun w => ⟨w, 0#32⟩)
def codeInts (b : Nat) : List Int := cond (Nat.ble b 2) (odd (ints (codeT b))) (ints (codeT b))
def codeDeg (b : Nat) : Nat := cond (Nat.ble b 2) 41 18
/-- The centers in units of 1/32. -/
def codeMid (b : Nat) : Int := [0, 0, 0, 56, 92, 140, 212].getD b 0
/-- The polynomial of the code less `D` at `(i+t)/32`, as a polynomial in `t`, in units of `2^-(149+5*deg)`. -/
def fitDiff (b i : Nat) : List Int :=
  Erf.sub (move ((i:Int) - codeMid b) (lineFrom 5 (codeDeg b) (codeInts b))) (scaled (2^(39+5*codeDeg b)) (dCell i))
noncomputable def fitOk (b i : Nat) : Bool :=
  forceInts (lineFrom 5 (codeDeg b) (codeInts b)) fun L => forceInt ((i:Int) - codeMid b) fun s => Cell.moveI s L fun P =>
  forceInt (2^(39+5*codeDeg b)) fun c => dCellI i fun C => scaledI c C fun C => forceInts (Erf.sub P C) fun d =>
  totalN d 0 fun t => Nat.ble t (fitOf b i*2^(89+5*codeDeg b))
theorem fitOk_spec {b i : Nat} (h : fitOk b i = true) : total (fitDiff b i) ≤ fitOf b i*2^(89+5*codeDeg b) := by
  simp only [fitOk, forceInts_eq, forceInt_eq, Cell.moveI_eq, dCellI_eq, scaledI_eq, totalN_eq, Nat.ble_eq, Nat.add_zero] at h
  exact h

/-- Where the ends of a piece do not bound the values, they are between 1/2 and 1. -/
def shapeOk (g : Nat) (u : Piece) : Bool :=
  Nat.beq u.j 1 || Nat.ble (8*u.band.last) (7*2^g) || Nat.ble (2^g) u.band.lo

noncomputable def dClear (ok : Many) (b g : Nat) (p : Patch) : Bool :=
  Nat.ble (p.i*2^(g-4)) (2*p.first+2^(g-5)) && Nat.ble p.last ((p.i+1)*2^(g-5)) && Nat.ble p.i 320 &&
  chain p.last p.pieces p.first && (Nat.beq b 7 || fitOk b p.i) && p.pieces.all (fun u => Nat.beq u.g g && shapeOk g u) &&
  dLineI p.i g fun L => forceNat (dScale g) fun U =>
    ok L U ((p.i*2^(g-5) : Nat) : Int) 0 (2^(g-5)) (fun u _ _ => nearNeed b g (u.band.lo+u.band.n)) p.pieces
theorem dClear_spec {ok : Many} (sound : ok.Sound) {b g : Nat} {p : Patch} (h : dClear ok b g p = true) :
    p.i*2^(g-4) ≤ 2*p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧ p.i ≤ 320 ∧ chain p.last p.pieces p.first = true ∧
    (b = 7 ∨ fitOk b p.i = true) ∧ ∀ u ∈ p.pieces, u.g = g ∧ shapeOk g u = true ∧
      u.Fine (dLine p.i g) (dScale g) ((p.i*2^(g-5) : Nat) : Int) 0 (nearNeed b g (u.band.lo+u.band.n)) := by
  simp only [dClear, dLineI_eq, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, s⟩, k⟩ := h
  exact ⟨a, b, c, d, e, fun u hu => ⟨(s u hu).1, (s u hu).2, sound k u hu⟩⟩

/-- The value at `m/2^g` is between the midpoints next to `y`. -/
noncomputable def dAt (i g m : Nat) (y : W) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) && Nat.ble i 320 &&
  dLineI i g fun L => forceNat (dScale g) fun T => forceNat (2^(dScale g-86)) fun R =>
    Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S => inside T S R y.toNat
theorem dAt_spec {i g m : Nat} {y : W} (h : dAt i g m y = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧ i ≤ 320 ∧
    inside (dScale g) (eval (dLine i g) ((m:Int)-(i*2^(g-5) : Nat))) (2^(dScale g-86) : Nat) y.toNat = true := by
  simp only [dAt, dLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

noncomputable def dRuns (g : Nat) (hard : List W) (code : W → (W → Bool) → Bool) (p : Patch) : Bool :=
  dLineI p.i g fun L => forceNat (dScale g) fun T => forceNat (2^(dScale g-86)) fun R =>
  p.pieces.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (wordOf g m) fun a => hard.contains a || code a fun y =>
      Arc.evalI L ((m:Int)-(p.i*2^(g-5) : Nat)) fun S => inside T S R y.toNat
theorem dRuns_spec {g : Nat} {hard : List W} {code : W → (W → Bool) → Bool} {p : Patch}
    (h : dRuns g hard code p = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) (soft : wordOf g m ∉ hard) :
    code (wordOf g m) (fun y => inside (dScale g) (eval (dLine p.i g) ((m:Int)-(p.i*2^(g-5) : Nat)))
      (2^(dScale g-86) : Nat) y.toNat) = true := by
  simp only [dRuns, dLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h | h
  · omega
  · exact absurd h soft
  · exact h

/-! ### From 10 on -/

/-- The first coefficient of the term `n` of the series, in units of `2^-130`. -/
def leadOf (k v n : Nat) : Int := ((oddFact n*2^(130+13*n) : Nat) : Int)/((2^(2*k*n)*v^(2*n+1) : Nat) : Int)
/-- The sum of the terms below `n`. -/
def seriesSum (k v : Nat) : Nat → List Int
  | 0 => []
  | n+1 => plus (seriesSum k v n) (recip v (2*n+1) 9 0 (leadOf k v n))
noncomputable def seriesSumI (k v : Nat) : Nat → (List Int → α) → α
  | 0, f => f []
  | n+1, f => seriesSumI k v n fun l => forceInt (leadOf k v n) fun x => recipI v (2*n+1) 9 0 x fun r => plusI l r f
theorem seriesSumI_eq (k v n : Nat) (f : List Int → α) : seriesSumI k v n f = f (seriesSum k v n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [seriesSumI, ih, forceInt_eq, recipI_eq, plusI_eq, seriesSum]

/-- `Σ (2n-1)!!*2^((13-2k)*n)*(v+t)^-(2n+1)` in units of `2^-90`, for `|t| ≤ 1`. -/
def farCell (k v : Nat) : List Int := Erf.floorAll (2^40) (seriesSum k v (termsOf k))
noncomputable def farCellI (k v : Nat) (f : List Int → α) : α :=
  seriesSumI k v (termsOf k) fun l => Erf.floorI (2^40) l f
theorem farCellI_eq (k v : Nat) (f : List Int → α) : farCellI k v f = f (farCell k v) := by
  simp only [farCellI, seriesSumI_eq, floorI_eq, farCell]

/-- The series times `2^(2k(N-1))*(v+t)^(2N-1)`, for `N = n+1` terms. -/
def farSeries (k v : Nat) : Nat → List Int
  | 0 => [1]
  | n+1 => plus (scaled (2^(2*k)) (times [((v*v : Nat) : Int), ((2*v : Nat) : Int), 1] (farSeries k v n)))
      [((oddFact (n+1)*2^(13*(n+1)) : Nat) : Int)]
noncomputable def farSeriesI (k v : Nat) : Nat → (List Int → α) → α
  | 0, f => f [1]
  | n+1, f => farSeriesI k v n fun l => timesI [((v*v : Nat) : Int), ((2*v : Nat) : Int), 1] l fun l =>
    forceInt (2^(2*k)) fun c => scaledI c l fun l => forceInt ((oddFact (n+1)*2^(13*(n+1)) : Nat) : Int) fun c => plusI l [c] f
theorem farSeriesI_eq (k v n : Nat) (f : List Int → α) : farSeriesI k v n f = f (farSeries k v n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [farSeriesI, ih, timesI_eq, forceInt_eq, scaledI_eq, plusI_eq, farSeries]

/-- The difference of both sides. -/
def farDiff (k v : Nat) : List Int :=
  plus (scaled (2^(2*k*(termsOf k-1))) (times (farCell k v) (powers v (2*termsOf k-1))))
    (scaled (-2^90) (farSeries k v (termsOf k-1)))
noncomputable def farOk (k v : Nat) : Bool :=
  farCellI k v fun C => powersI v (2*termsOf k-1) fun P => timesI C P fun A => forceInt (2^(2*k*(termsOf k-1))) fun c =>
  scaledI c A fun A => farSeriesI k v (termsOf k-1) fun B => scaledI (-2^90) B fun B => plusI A B fun D =>
  totalN D 0 fun t => Nat.ble (t*2^76) (2^(2*k*(termsOf k-1)+90)*(v-1)^(2*termsOf k-1)) && Nat.ble 2 v
theorem farOk_spec {k v : Nat} (h : farOk k v = true) :
    total (farDiff k v)*2^76 ≤ 2^(2*k*(termsOf k-1)+90)*(v-1)^(2*termsOf k-1) ∧ 2 ≤ v := by
  simp only [farOk, farCellI_eq, powersI_eq, timesI_eq, forceInt_eq, scaledI_eq, farSeriesI_eq, plusI_eq, totalN_eq,
    Nat.add_zero, Bool.and_eq_true, Nat.ble_eq] at h
  exact h

/-- `2^k*D(m*2^(k-23))` as a polynomial in `m - v*2^16`, in units of `2^-228`. -/
def farLine (k v : Nat) : List Int := lineFrom 16 9 (farCell k v)
noncomputable def farLineI (k v : Nat) (f : List Int → α) : α := farCellI k v fun C => forceInts (lineFrom 16 9 C) f
theorem farLineI_eq (k v : Nat) (f : List Int → α) : farLineI k v f = f (farLine k v) := by
  simp only [farLineI, farCellI_eq, forceInts_eq, farLine]

/-- The error of the polynomial in units of `2^-228`. From `2^25` on it contains the second term of the series. -/
def farErr (k : Nat) : Nat := cond (Nat.blt k 25) (2^166) (2^177+2^160)
/-- Its part of the distance, in units of `2^-80`. -/
def farSlack (k : Nat) : Nat := cond (Nat.blt k 25) (2^21) (2^30)

/-- The other error is `eps*2^-48` relative. `E` is the exponent of the values. -/
noncomputable def farClear (ok : Many) (k eps : Nat) (E : Int) (p : Patch) : Bool :=
  Nat.ble (p.i*2^16) (p.first+2^16) && Nat.ble p.last ((p.i+1)*2^16) && chain p.last p.pieces p.first && farOk k p.i &&
  p.pieces.all (fun u => Nat.beq u.g 20 && Nat.ble u.j 2) &&
  farLineI k p.i fun L => forceNat eps fun eps => forceNat (farSlack k) fun slack =>
    ok L 228 ((p.i*2^16 : Nat) : Int) E (2^16) (fun _ A _ => needOf eps 228 20 A + slack) p.pieces
theorem farClear_spec {ok : Many} (sound : ok.Sound) {k eps : Nat} {E : Int} {p : Patch} (h : farClear ok k eps E p = true) :
    p.i*2^16 ≤ p.first+2^16 ∧ p.last ≤ (p.i+1)*2^16 ∧ chain p.last p.pieces p.first = true ∧ farOk k p.i = true ∧
    ∀ u ∈ p.pieces, u.g = 20 ∧ u.j ≤ 2 ∧ u.Fine (farLine k p.i) 228 ((p.i*2^16 : Nat) : Int) E
      (needOf eps 228 20 (eval (farLine k p.i) ((u.band.lo:Int)-(p.i*2^16 : Nat))) + farSlack k) := by
  simp only [farClear, farLineI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, fun u hu => ⟨(h.1.2 u hu).1, (h.1.2 u hu).2, sound h.2 u hu⟩⟩

noncomputable def farAt (k v m : Nat) (y : W) : Bool :=
  Nat.ble (v*2^16) (m+2^16) && Nat.ble m ((v+1)*2^16) && farOk k v &&
  farLineI k v fun L => Arc.evalI L ((m:Int)-(v*2^16 : Nat)) fun S => forceNat (228+k) fun T => inside T S (farErr k) y.toNat
theorem farAt_spec {k v m : Nat} {y : W} (h : farAt k v m y = true) :
    v*2^16 ≤ m+2^16 ∧ m ≤ (v+1)*2^16 ∧ farOk k v = true ∧
    inside (228+k) (eval (farLine k v) ((m:Int)-(v*2^16 : Nat))) (farErr k) y.toNat = true := by
  simp only [farAt, farLineI_eq, Arc.evalI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The code at the listed inputs, with the exponents `ks`. -/
noncomputable def farRuns (k : Nat) (ks : List Nat) (hard : List W) (code : Nat → W → (W → Bool) → Bool) (p : Patch) : Bool :=
  farLineI k p.i fun L => p.pieces.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    Arc.evalI L ((m:Int)-(p.i*2^16 : Nat)) fun S => ks.all fun j => forceNat (228+j) fun T => forceWord (bigWord j m) fun a =>
      hard.contains a || code j a fun y => inside T S (farErr k) y.toNat
theorem farRuns_spec {k : Nat} {ks : List Nat} {hard : List W} {code : Nat → W → (W → Bool) → Bool} {p : Patch}
    (h : farRuns k ks hard code p = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) {j : Nat} (hj : j ∈ ks) (soft : bigWord j m ∉ hard) :
    code j (bigWord j m) (fun y => inside (228+j) (eval (farLine k p.i) ((m:Int)-(p.i*2^16 : Nat))) (farErr k) y.toNat) = true := by
  simp only [farRuns, farLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h
  · omega
  · rcases h j hj with h | h
    · exact absurd h soft
    · exact h

end AsIf.Dawsn
