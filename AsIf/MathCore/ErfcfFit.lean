import AsIf.MathCore.ErfcfMills

/-!
The table `ASIF_ZERFCX` holds a polynomial `G` with `G(1/(x+2) - 3/16)` near `x*erfcx x`. Around `x = i/32` the
kernel multiplies the difference by a power of the denominator and compares it with the Taylor polynomial of `M`.
-/

namespace AsIf.Mills
open Packed Poly Sweep Erf MathCore EFT.Lane
open Cell (forceInts forceInts_eq)
set_option exponentiation.threshold 6000
set_option Elab.async false

variable {α : Type}

/-! ### Products of polynomials -/

def plus : List Int → List Int → List Int
  | [], r => r
  | a::l, [] => a::l
  | a::l, b::r => (a+b)::plus l r

noncomputable def plusI : List Int → List Int → (List Int → α) → α
  | [], r, f => f r
  | a::l, [], f => f (a::l)
  | a::l, b::r, f => forceInt (a+b) fun c => plusI l r fun t => f (c::t)

theorem plusI_eq (l r : List Int) (f : List Int → α) : plusI l r f = f (plus l r) := by
  induction l generalizing r f with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r => simp only [plusI, forceInt_eq, ih, plus]

def scaled (c : Int) : List Int → List Int
  | [] => []
  | a::l => c*a :: scaled c l

noncomputable def scaledI (c : Int) : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt (c*a) fun a => scaledI c l fun l => f (a::l)

theorem scaledI_eq (c : Int) (l : List Int) (f : List Int → α) : scaledI c l f = f (scaled c l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [scaledI, forceInt_eq, ih, scaled]

def times : List Int → List Int → List Int
  | [], _ => []
  | a::l, q => plus (scaled a q) (0::times l q)

noncomputable def timesI : List Int → List Int → (List Int → α) → α
  | [], _, f => f []
  | a::l, q, f => timesI l q fun r => scaledI a q fun s => plusI s (0::r) f

theorem timesI_eq (l q : List Int) (f : List Int → α) : timesI l q f = f (times l q) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [timesI, ih, scaledI_eq, plusI_eq, times]

/-- `(Σ c_k*A^k*B^(n-k), B^n)` for the `n` coefficients `c`. -/
def hom (A B : List Int) : List Int → List Int × List Int
  | [] => ([], [1])
  | c::l => (plus (scaled c (times B (hom A B l).2)) (times A (hom A B l).1), times B (hom A B l).2)

noncomputable def homI (A B : List Int) : List Int → (List Int → List Int → α) → α
  | [], f => f [] [1]
  | c::l, f => homI A B l fun p q => timesI B q fun q => scaledI c q fun s => timesI A p fun t => plusI s t fun p => f p q

theorem homI_eq (A B l : List Int) (f : List Int → List Int → α) : homI A B l f = f (hom A B l).1 (hom A B l).2 := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => simp only [homI, ih, timesI_eq, scaledI_eq, plusI_eq, hom]

/-! ### The fit -/

/-- The table of the C code. -/
def tailT : List DF := pairs ASIF_ZERFCX_HI ASIF_ZERFCX_LO

/-- At `x = (i+2t)/32` the argument of the polynomial is `(320-3i-6t)/(16*(i+64+2t))`. -/
def fitG (T : List DF) (i : Nat) : List Int × List Int := hom [320-3*(i:Int), -6] [16*((i:Int)+64), 32] (ints T)
/-- `x*2/√π*M(x)` with the same denominator, in units of `2^-213`. -/
def fitR (T : List DF) (i : Nat) : List Int := scaled kappa (times (times [(i:Int), 2] (ratioCell 2 i 4)) (fitG T i).2)

/-- The relative difference is at most `2^-ε`. -/
noncomputable def fitOk (T : List DF) (ε i : Nat) : Bool :=
  growI 2 i 5 4 30 0 0 (ratioAt 2 i) (-2^(115+4)) fun M => residN 2 i 5 4 0 0 (-2^(115+4)) M 0 fun t =>
  Nat.ble t (2^28) && forceInts (ints T) fun T => homI [320-3*(i:Int), -6] [16*((i:Int)+64), 32] T fun p q =>
  timesI [(i:Int), 2] M fun M => timesI M q fun r => scaledI kappa r fun r => scaledI (2^(64+ε)) p fun s =>
  scaledI (-2^ε) r fun t => plusI s t fun d => below 8 r d

theorem fitOk_spec {T : List DF} {ε i : Nat} (h : fitOk T ε i = true) :
    total (resid 2 i 5 4 0 0 (-2^(115+4)) (ratioCell 2 i 4)) ≤ 2^28 ∧
      below 8 (fitR T i) (plus (scaled (2^(64+ε)) (fitG T i).1) (scaled (-2^ε) (fitR T i))) = true := by
  simp only [fitOk, growI_eq, residN_eq, homI_eq, timesI_eq, scaledI_eq, plusI_eq, forceInts_eq, Bool.and_eq_true,
    Nat.ble_eq, Nat.add_zero] at h
  exact h

/-- Four of the 71 cells from `x = 3/2` up to `83/8`. -/
noncomputable def fitPart (j : Nat) : Bool := (List.range 4).all fun k => Nat.ble 71 (4*j+k) || fitOk tailT 45 (50+4*(4*j+k))
theorem fit_part0 : fitPart 0 = true := by decide +kernel
theorem fit_part1 : fitPart 1 = true := by decide +kernel
theorem fit_part2 : fitPart 2 = true := by decide +kernel
theorem fit_part3 : fitPart 3 = true := by decide +kernel
theorem fit_part4 : fitPart 4 = true := by decide +kernel
theorem fit_part5 : fitPart 5 = true := by decide +kernel
theorem fit_part6 : fitPart 6 = true := by decide +kernel
theorem fit_part7 : fitPart 7 = true := by decide +kernel
theorem fit_part8 : fitPart 8 = true := by decide +kernel
theorem fit_part9 : fitPart 9 = true := by decide +kernel
theorem fit_part10 : fitPart 10 = true := by decide +kernel
theorem fit_part11 : fitPart 11 = true := by decide +kernel
theorem fit_part12 : fitPart 12 = true := by decide +kernel
theorem fit_part13 : fitPart 13 = true := by decide +kernel
theorem fit_part14 : fitPart 14 = true := by decide +kernel
theorem fit_part15 : fitPart 15 = true := by decide +kernel
theorem fit_part16 : fitPart 16 = true := by decide +kernel
theorem fit_part17 : fitPart 17 = true := by decide +kernel
theorem fit_parts : ∀ j < 18, fitPart j = true
  | 0, _ => fit_part0
  | 1, _ => fit_part1
  | 2, _ => fit_part2
  | 3, _ => fit_part3
  | 4, _ => fit_part4
  | 5, _ => fit_part5
  | 6, _ => fit_part6
  | 7, _ => fit_part7
  | 8, _ => fit_part8
  | 9, _ => fit_part9
  | 10, _ => fit_part10
  | 11, _ => fit_part11
  | 12, _ => fit_part12
  | 13, _ => fit_part13
  | 14, _ => fit_part14
  | 15, _ => fit_part15
  | 16, _ => fit_part16
  | 17, _ => fit_part17
  | j+18, h => absurd h (by omega)

theorem fit_ok {k : Nat} (h : k < 71) : fitOk tailT 45 (50+4*k) = true := by
  have p := List.all_eq_true.mp (fit_parts (k/4) (by omega)) (k%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod] at p
  rw [Bool.or_eq_true, Nat.ble_eq] at p
  rcases p with p | p
  · exact absurd p (by omega)
  · exact p

/-- The error of Horner's scheme in the tail, for arguments up to 0.107. -/
theorem tail_reach : tailT ≠ [] ∧ (reach (107/1000) 26 tailT).1 = true ∧ (reach (107/1000) 26 tailT).2.1 ≤ 1 ∧
    (reach (107/1000) 26 tailT).2.2 ≤ 5/2^48 := by decide +kernel

end AsIf.Mills
