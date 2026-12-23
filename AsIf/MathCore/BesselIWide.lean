import AsIf.MathCore.BesselIScaledMain
import AsIf.MathCore.BesselIScaled
import AsIf.MathCore.BesselICenters
import AsIf.MathCore.BesselICells
import AsIf.MathCore.BesselITight
import AsIf.MathCore.BesselIOnce

/-!
The checks for `e^(-x)*I_n x` that `i0ef` and `i1ef` share: sweeps by binades below 8, by eight cells in each binade
from 8 to `2^52`, and the listed inputs. From `2^52` on, a factor of 4 in the input halves the result.
-/

namespace AsIf.BesselI
open MathCore EFT.Lane Alg Packed Sweep Poly
open Erf (Band Piece Test chain inside zoom total totalN totalN_eq)
open Cell (forceInts forceInts_eq)
open Arc (lineFrom evalI evalI_eq)
set_option exponentiation.threshold 20000

variable {α : Type}

/-- The first `a` pieces and the next `b`. The kernel frees its memory after each theorem, so long lists are cut. -/
theorem join {P : Piece → Prop} {l : List Piece} {a b : Nat} (h : ∀ u ∈ l.take a, P u) (s : ∀ u ∈ (l.drop a).take b, P u) :
    ∀ u ∈ l.take (a+b), P u := by
  intro u hu
  rw [List.take_add, List.mem_append] at hu
  exact hu.elim (h u) (s u)

/-! ### Below 8 -/

/-- The binade `k < 129` has the numbers `m/2^(150-k)`. The binade 129 is cut at 6, and `[6, 8)` has the number 130. -/
def binG (k : Nat) : Nat := cond (Nat.ble k 129) (150-k) 21
def binLo (k : Nat) : Nat := cond (Nat.beq k 130) (3*2^22) (2^23)
def binHi (k : Nat) : Nat := cond (Nat.beq k 129) (3*2^22) (2^24)
def binS (k : Nat) : Nat := k-128

/-- `e^(-x)*I_n x` at `x = m/2^g` as a polynomial in `m`, in units of `2^-smallU n g`. -/
def smallLine (n g : Nat) : List Int := lineFrom (g+3) 106 (cond (Nat.beq n 0) nearW0 nearW1)
def smallU (n g : Nat) : Nat := 130 + 3*n + 106*(g+3)

noncomputable def smallLineI (n g : Nat) (f : List Int → Bool) : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p =>
  cond (Nat.beq n 0) (forceInts (lineFrom (g+3) 106 p) f) (forceInts (lineFrom (g+3) 106 (add (scale 8 p) (der p))) f)

theorem smallLineI_eq (n g : Nat) (f : List Int → Bool) : smallLineI n g f = f (smallLine n g) := by
  simp only [smallLineI, serI_eq, forceInts_eq, smallLine]
  cases Nat.beq n 0 <;> rfl

/-- The errors of the code in units of `2^-(60+g)`, with one unit of `errOf` to spare. -/
def smallNeed (n k g : Nat) : Nat := cond (Nat.beq n 0 || Nat.ble 129 k) ((errOf n k+1)*2^(12+g)) ((errOf n k+1)*2^36)

/-- What a sweep proves about a piece. For `n = 1` the values are between 1/8 and 1/4 from 1 on, where the maximum is. -/
def SmallGood (n k : Nat) (u : Piece) : Prop := u.g = binG k ∧ u.band.lo+u.band.n ≤ 2^24 ∧ (n = 0 ∨ k < 127 ∨ u.j = 3) ∧
  u.Fine (smallLine n (binG k)) (smallU n (binG k)) 0 0 (smallNeed n k (binG k))

noncomputable def smallSlice (n k : Nat) (l : List Piece) (ok : Test) : Bool :=
  forceNat (binG k) fun g => smallLineI n g fun L =>
  forceNat (smallU n g) fun U => forceNat (smallNeed n k g) fun need => l.all fun u => Nat.beq u.g g &&
  Nat.ble (u.band.lo+u.band.n) (2^24) && (Nat.beq n 0 || Nat.blt k 127 || Nat.beq u.j 3) && ok L U 0 0 need u

theorem smallGood_of {n k w d c t : Nat} {l : List Piece} (h : cellLanes w d c t (smallSlice n k l) = true) :
    ∀ u ∈ l, SmallGood n k u := by
  obtain ⟨ok, sound, h⟩ := cellLanes_spec h
  simp only [smallSlice, forceNat_eq, smallLineI_eq, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq] at h
  intro u hu
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h u hu
  exact ⟨a, b, or_assoc.mp c, sound d⟩

def SmallClear (n k : Nat) (l : List Piece) : Prop := chain (binHi k) l (binLo k) = true ∧ ∀ u ∈ l, SmallGood n k u

theorem smallClear_of {n k a : Nat} {l : List Piece} (h : ∀ u ∈ l.take a, SmallGood n k u)
    (c : (chain (binHi k) l (binLo k) && Nat.ble l.length a) = true) : SmallClear n k l := by
  rw [Bool.and_eq_true, Nat.ble_eq] at c
  rw [List.take_of_length_le c.2] at h
  exact ⟨c.1, h⟩

/-- `e^(-x)*I_n x` at `m/2^g` is between the midpoints next to `y`. -/
noncomputable def smallOk (n : Nat) (L : List Int) (g m : Nat) (y : W) : Bool :=
  forceNat (smallU n g) fun T => evalI L (m:Nat) fun S => inside T S ((2^(T-111) : Nat) : Int) y.toNat

/-- The code on the listed inputs. -/
noncomputable def smallRuns (n k : Nat) (l : List Piece) (tab : List W) (run : W → (W → Bool) → Bool) : Bool :=
  forceNat (binG k) fun g => smallLineI n g fun L =>
  l.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (wordOf g m) fun a => tab.contains a || run a fun y => smallOk n L g m y

theorem smallRuns_add {n k a b : Nat} {l : List Piece} {tab : List W} {run : W → (W → Bool) → Bool}
    (h : smallRuns n k (l.take a) tab run = true) (s : smallRuns n k ((l.drop a).take b) tab run = true) :
    smallRuns n k (l.take (a+b)) tab run = true := by
  simp only [smallRuns, forceNat_eq, smallLineI_eq] at *
  rw [List.take_add, List.all_append, h, s]; rfl

theorem smallRuns_of {n k a : Nat} {l : List Piece} {tab : List W} {run : W → (W → Bool) → Bool}
    (h : smallRuns n k (l.take a) tab run = true) (c : Nat.ble l.length a = true) : smallRuns n k l tab run = true := by
  rw [Nat.ble_eq] at c
  rwa [List.take_of_length_le c] at h

/-! ### From 8 to `2^52` -/

/-- `e^(-x)*I_n x` at `x = m*2^(i/8)/2^20` in the cell `i`, in units of `2^-wideU n i`, is `wideLine n i` at `m - wideO i`. -/
def wideLine (n i : Nat) : List Int := lineFrom 19 24
  (cond (Nat.beq n 0) (wide (wideA i) (wideZ i) (wideCenters.getD i 0)) (wide1 (wideA i) (wideZ i) (wideCenters.getD i 0)))
def wideU (n i : Nat) : Nat := 576 + n*(i/8)
def wideO (i : Nat) : Nat := wideA i*2^19

noncomputable def wideLineI (n i : Nat) (f : List Int → Bool) : Bool :=
  forceNat (wideA i) fun a => forceNat (wideZ i) fun z => forceInt (wideCenters.getD i 0) fun c => wideI a z c fun p =>
  forceInts p fun p => cond (Nat.beq n 0) (forceInts (lineFrom 19 24 p) f)
    (forceInts (lineFrom 19 24 (add (scale z p) (scale 2 (der p)))) f)

theorem wideLineI_eq (n i : Nat) (f : List Int → Bool) : wideLineI n i f = f (wideLine n i) := by
  simp only [wideLineI, forceNat_eq, forceInt_eq, forceInts_eq, wideI_eq, wideLine, wide1]
  cases Nat.beq n 0 <;> rfl

/-- The chain of the cells, from the values at 8. -/
noncomputable def widesOk : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p => forceInts (add (scale 8 p) (der p)) fun q =>
  evalI p 1 fun u => evalI q 1 fun v => wides 0 wideCenters (u/2^10) (v/2^13) (2^10)

/-- `wides` on some of the cells, up to the given values and errors. The whole chain needs too much memory for one theorem. -/
noncomputable def widesTo : Nat → List Int → Int → Int → Nat → Int → Int → Nat → Bool
  | _, [], P, Q, E, P', Q', E' => decide (P = P') && decide (Q = Q') && Nat.beq E E'
  | i, c::l, P, Q, E, P', Q', E' => forceNat (wideA i) fun a => forceNat (wideZ i) fun z => wideI a z c fun p =>
    forceInts (der p) fun q => forceInts (der q) fun r => forceInts (wideRes a z p q r) fun s => totalN s 0 fun R =>
    evalI p (-1) fun u => evalI q (-1) fun v =>
    forceNat (E + (P-u).natAbs + (Q-(u+2*v/z)).natAbs + R/(8*z) + 3) fun E => Nat.ble E (2^26) &&
    evalI p 1 fun P => evalI q 1 fun v => forceInt (P+2*v/z) fun Q => widesTo (i+1) l P Q E P' Q' E'

theorem wides_split {a b : List Int} {i : Nat} {P Q P' Q' : Int} {E E' : Nat} (h : widesTo i a P Q E P' Q' E' = true)
    (k : wides (i+a.length) b P' Q' E' = true) : wides i (a++b) P Q E = true := by
  induction a generalizing i P Q E with
  | nil =>
    simp only [widesTo, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact k
  | cons c a ih =>
    simp only [List.cons_append, widesTo, wides, forceNat_eq, forceInt_eq, forceInts_eq, wideI_eq, totalN_eq, evalI_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2 (by rwa [List.length_cons, show i+(a.length+1) = i+1+a.length by omega] at k)⟩

theorem wides_step {l : List Int} {i n : Nat} {P Q P' Q' : Int} {E E' : Nat} (h : widesTo i (l.take n) P Q E P' Q' E' = true)
    (len : n ≤ l.length) (k : wides (i+n) (l.drop n) P' Q' E' = true) : wides i l P Q E = true := by
  rw [← List.take_append_drop n l]
  exact wides_split h (by rwa [List.length_take, Nat.min_eq_left len])

/-- The inputs that the code recognizes by their pattern. -/
def isSpecial (n : Nat) (a : W) : Bool := BitVec.ule (cond (Nat.beq n 0) 0x56800000#32 0x58800000#32) a && isClosest a

/-- `u.band.lo` is in the cell `i`. The sweep takes `2^(i/16)` times the function, which is between 1/16 and 1/4. -/
def WideGood (n i : Nat) (u : Piece) : Prop := u.g = 0 ∧ u.j ≤ 8 ∧ (8+i%8)*2^20 ≤ u.band.lo ∧ u.band.lo+u.band.n ≤ (9+i%8)*2^20 ∧
  ((2^(wideU n i - i/16-5) : Nat):Int) ≤ eval (wideLine n i) ((u.band.lo:Int)-(wideO i:Int)) ∧
  u.Fine (wideLine n i) (wideU n i - i/16) (wideO i) (-((i/16 : Nat):Int))
    (30*(eval (wideLine n i) ((u.band.lo:Int)-(wideO i:Int))).toNat/2^(wideU n i - i/16-12)+1)

noncomputable def wideSlice (n i : Nat) (l : List Piece) (ok : Test) : Bool :=
  wideLineI n i fun L => forceNat (wideU n i - i/16) fun U =>
  forceNat (wideO i) fun o => l.all fun u => Nat.beq u.g 0 && Nat.ble u.j 8 && Nat.ble ((8+i%8)*2^20) u.band.lo &&
  Nat.ble (u.band.lo+u.band.n) ((9+i%8)*2^20) && evalI L ((u.band.lo:Int)-(o:Int)) fun v => decide (((2^(U-5) : Nat):Int) ≤ v) &&
  forceNat (30*v.toNat/2^(U-12)+1) fun need => ok L U o (-((i/16 : Nat):Int)) need u

theorem wideGood_of {n i w d c t : Nat} {l : List Piece} (h : cellLanes w d c t (wideSlice n i l) = true) :
    ∀ u ∈ l, WideGood n i u := by
  obtain ⟨ok, sound, h⟩ := cellLanes_spec h
  simp only [wideSlice, forceNat_eq, wideLineI_eq, evalI_eq, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    decide_eq_true_eq] at h
  intro u hu
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e, f⟩ := h u hu
  exact ⟨a, b, c, d, e, sound f⟩

def WideClear (n i : Nat) (l : List Piece) : Prop :=
  chain ((9+i%8)*2^20) l ((8+i%8)*2^20) = true ∧ ∀ u ∈ l, WideGood n i u

theorem wideClear_of {n i a : Nat} {l : List Piece} (h : ∀ u ∈ l.take a, WideGood n i u)
    (c : (chain ((9+i%8)*2^20) l ((8+i%8)*2^20) && Nat.ble l.length a) = true) : WideClear n i l := by
  rw [Bool.and_eq_true, Nat.ble_eq] at c
  rw [List.take_of_length_le c.2] at h
  exact ⟨c.1, h⟩

/-- The cells of a binade from eight single checks. -/
theorem all_eight {p : Nat → Prop} {b : Nat} (h0 : p (8*b)) (h1 : p (8*b+1)) (h2 : p (8*b+2)) (h3 : p (8*b+3))
    (h4 : p (8*b+4)) (h5 : p (8*b+5)) (h6 : p (8*b+6)) (h7 : p (8*b+7)) : ∀ i, i/8 = b → p i := by
  intro i h
  have : i = 8*b ∨ i = 8*b+1 ∨ i = 8*b+2 ∨ i = 8*b+3 ∨ i = 8*b+4 ∨ i = 8*b+5 ∨ i = 8*b+6 ∨ i = 8*b+7 := by omega
  rcases this with e | e | e | e | e | e | e | e <;> rw [e] <;> assumption

/-- The word `m*2^(i/8)/2^20`. -/
def wideWord (i m : Nat) : W := BitVec.ofNat 32 ((129+i/8)*2^23 + m)

/-- `e^(-x)*I_n x` is between the midpoints next to `y`. -/
noncomputable def wideOk (n i : Nat) (L : List Int) (m : Nat) (y : W) : Bool :=
  forceNat (wideU n i) fun T => evalI L ((m:Int)-(wideO i:Int)) fun S => inside T S ((2^(T-94) : Nat) : Int) y.toNat

/-- The code on the listed inputs. -/
noncomputable def wideRuns (n i : Nat) (l : List Piece) (tab : List W) : Bool :=
  wideLineI n i fun L => l.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (wideWord i m) fun a => tab.contains a || isSpecial n a || wideF n a fun y => wideOk n i L m y

/-! ### From `2^52` on -/

/-- The word `a*4^j`. -/
def shifted (a : W) (j : Nat) : W := a + BitVec.ofNat 32 (j*2^24)

/-- The same inputs times `4^j`. The result times `2^j` moves by less than `97/2^58` of itself. -/
noncomputable def tailRuns (n i : Nat) (l : List Piece) : Bool :=
  wideLineI n i fun L => forceNat (wideU n i) fun T => l.all fun u => u.band.skip.all fun m =>
  Nat.ble (u.band.lo+u.band.n) m || forceWord (wideWord i m) fun a => isClosest a ||
  farBaseF (DF.mk 0x3f800000#32 0x00000000#32) a fun b =>
  evalI L ((m:Int)-(wideO i:Int)) fun S => forceInt (S*97/2^58+1) fun R => (List.range' 1 38).all fun j =>
    forceWord ((-halfExpo (shifted a j)) - 1#32) fun w => forceInt w.toInt fun e =>
    Hyp.scaleF b.hi b.lo e fun y => inside (T+j) S R y.toNat

/-! ### The inputs that the code recognizes by their pattern -/

/-- The word with the exponent `e` and the pattern. Its cell is `(e-130)*8+5`. -/
def patternWord (e : Nat) : W := BitVec.ofNat 32 (e*2^23+0x536d77)

noncomputable def specialsOk (n : Nat) : Bool :=
  ((cond (Nat.beq n 0) [173, 175, 177] [177]).all fun e => forceNat ((e-130)*8+5) fun i =>
    wideLineI n i fun L => wideOk n i L 0xd36d77 (closest (patternWord e))) &&
  wideLineI n 381 fun L => forceNat (wideU n 381) fun T => evalI L ((0xd36d77:Nat)-(wideO 381:Int)) fun S =>
  forceInt (S*97/2^58+1) fun R => (List.range' 1 38).all fun j => inside (T+j) S R (closest (patternWord (177+2*j))).toNat

/-! ### The table -/

noncomputable def scaledEntry (n : Nat) (a y : W) : Bool :=
  forceNat (a.toNat/2^23) fun e => forceNat (2^23+a.toNat%2^23) fun m =>
  cond (Nat.ble e 129) (Nat.ble 20 e && forceNat (150-e) fun g => smallLineI n g fun L => smallOk n L g m y)
    (Nat.ble e 178 && forceNat ((e-130)*8 + (m/2^20-8)) fun i => wideLineI n i fun L => wideOk n i L m y)

/-! ### Facts for the real numbers -/

theorem near_ok : nearResOk = true := by decide +kernel
theorem specials_ok : specialsOk 0 = true ∧ specialsOk 1 = true := by decide +kernel
/-! The chain in four parts. The numbers are the values and the errors after 98, 196 and 294 cells. -/
def chainP (k : Nat) : Int := [0, 2620178609786419623031171684283506, 37373087251166295499768464438010, 540636802284446404941575081240].getD k 0
def chainQ (k : Nat) : Int := [0, 2620146624989026093286564999122796, 37373087158349229144284662153223, 540636802284165429908854344140].getD k 0
def chainE (k : Nat) : Nat := [0, 13858105, 13955794, 14032537].getD k 0
noncomputable def widesStart : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p => forceInts (add (scale 8 p) (der p)) fun q =>
  evalI p 1 fun u => evalI q 1 fun v => widesTo 0 (wideCenters.take 98) (u/2^10) (v/2^13) (2^10) (chainP 1) (chainQ 1) (chainE 1)
theorem chain_first : widesStart = true := by decide +kernel
theorem chain_second : widesTo 98 ((wideCenters.drop 98).take 98) (chainP 1) (chainQ 1) (chainE 1) (chainP 2) (chainQ 2) (chainE 2) = true := by
  decide +kernel
theorem chain_third : widesTo 196 (((wideCenters.drop 98).drop 98).take 98) (chainP 2) (chainQ 2) (chainE 2) (chainP 3) (chainQ 3) (chainE 3) = true := by
  decide +kernel
theorem chain_last : wides 294 (((wideCenters.drop 98).drop 98).drop 98) (chainP 3) (chainQ 3) (chainE 3) = true := by decide +kernel
theorem chain_lengths : 98 ≤ wideCenters.length ∧ 98 ≤ (wideCenters.drop 98).length ∧ 98 ≤ ((wideCenters.drop 98).drop 98).length := by
  decide +kernel
theorem widesOk_ok : widesOk = true := by
  have h := chain_first
  simp only [widesStart, widesOk, serI_eq, forceInts_eq, evalI_eq] at h ⊢
  exact wides_step h chain_lengths.1 (wides_step chain_second chain_lengths.2.1 (wides_step chain_third chain_lengths.2.2 chain_last))
theorem wideCenters_length : wideCenters.length = 392 := by decide +kernel

/-- `e^(-x)*I_1 x ≤ 15/64` up to 8. -/
noncomputable def quarterOk : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p => forceInts (add (scale 8 p) (der p)) fun q =>
  forceInts (zoom 1 1 q) fun q => Erf.below 10 [15*2^127-2^30] q
theorem quarter_ok : quarterOk = true := by decide +kernel

/-- `e^(-4)*I_n 4` and `e^(-6)*I_n 6`, rounded up to a hundredth. -/
theorem corner_ok : ((smallLineI 0 21 fun L => evalI L (2^23) fun a => evalI L (3*2^22) fun b =>
    decide (100*a ≤ 21*((2^smallU 0 21 : Nat):Int)) && decide (100*b ≤ 17*((2^smallU 0 21 : Nat):Int))) = true) ∧
    ((smallLineI 1 21 fun L => evalI L (2^23) fun a => evalI L (3*2^22) fun b =>
    decide (17*((2^smallU 1 21 : Nat):Int) ≤ 100*a) && decide (100*a ≤ 18*((2^smallU 1 21 : Nat):Int)) && decide (100*b ≤ 16*((2^smallU 1 21 : Nat):Int))) = true) := by
  decide +kernel

/-- The polynomial for `√(2πx)*e^(-x)*I_n x` in `32/x` begins with `1 + (1-4n²)/8*(1/x)`. -/
def startsWell (c : Int) (l : List Int) : Bool :=
  match l with
  | p::q::l => decide ((p-2^100).natAbs ≤ 2^20) && decide ((32*q-c*2^97).natAbs ≤ 2^30) && Nat.ble (total l) (2^90)
  | _ => false
theorem star_low : startsWell 1 (move (-1) (star 0 1)) = true ∧ startsWell (-3) (move (-1) (star 1 1)) = true := by decide +kernel

end AsIf.BesselI
