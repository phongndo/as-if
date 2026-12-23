import AsIf.MathCore.BesselKMain
import AsIf.MathCore.BesselKTable

/-!
The checks for `K_n x` and `e^x*K_n x` that the four functions share: sweeps by the cells of `BesselKCells.lean`, and the listed
inputs. For `e^x*K_n x` from `2^52` on, a factor of 4 in the input halves the result.
-/

namespace AsIf.BesselK
open MathCore EFT.Lane Alg Packed Sweep Poly
open Erf (Band Piece chain inside total)
open Cell (forceInts forceInts_eq)
open Arc (lineFrom evalI evalI_eq)
open BesselI (der halfExpo)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The polynomial of a cell on the grid of the inputs -/

/-- The value and the slope at the center of the cell. -/
def center (v : Bool) (i : Nat) : Int × Int :=
  cond v (cond (Nat.blt i 408) (vLow.getD (407-i) (0, 0)) (cond (Nat.blt i 453) (vMid.getD (452-i) (0, 0)) (vFar.getD (815-i) (0, 0))))
    (cond (Nat.blt i 408) (kLow.getD (407-i) (0, 0)) (kTop.getD (519-i) (0, 0)))

def cellU (v : Bool) (i : Nat) : Nat := cond (v || Nat.blt i 408) 160 288

/-- The inputs of a cell of width `z = 2^s/2^53` are `z*m/2^g` with 24-bit numbers `m`. -/
def cellG (v : Bool) (i : Nat) : Nat := cond (v || Nat.blt i 432) 20 (cond (Nat.blt i 448) 19 (cond (Nat.blt i 480) 18 17))
def cellLo (v : Bool) (i : Nat) : Nat := (cellA v i-1)*2^(cellG v i-1)
def cellHi (v : Bool) (i : Nat) : Nat := (cellA v i+1)*2^(cellG v i-1)
def cellO (v : Bool) (i : Nat) : Nat := cellA v i*2^(cellG v i-1)
def cellWord (v : Bool) (i m : Nat) : W := BitVec.ofNat 32 ((cellS v i+96-cellG v i)*2^23 + m)

/-- `K_n x` or `e^x*K_n x` at the input `m` is `cellLine v n i` at `m - cellO v i`, in units of `2^-lineU v n i`. -/
def cellLine (v : Bool) (n i : Nat) : List Int := lineFrom (cellG v i-1) 30
  (cond (Nat.beq n 0) (poly v (cellA v i) (cellS v i) (center v i).1 (center v i).2)
    (poly1 v (cellA v i) (cellS v i) (center v i).1 (center v i).2))
def lineU (v : Bool) (n i : Nat) : Nat := cellU v i + 30*(cellG v i-1) + n*(cellS v i-53)

noncomputable def cellLineI (v : Bool) (n i : Nat) (f : List Int → Bool) : Bool :=
  forceNat (cellA v i) fun a => forceNat (cellS v i) fun s => forceNat (cellG v i-1) fun g =>
  forceInt (center v i).1 fun c => forceInt (center v i).2 fun d => polyI v a s c d fun p => forceInts p fun p =>
  cond (Nat.beq n 0) (forceInts (lineFrom g 30 p) f)
    (forceInts (lineFrom g 30 (add (cond v (scale (zA s) p) []) (scale (-((2*zC s : Nat) : Int)) (der p)))) f)

theorem cellLineI_eq (v : Bool) (n i : Nat) (f : List Int → Bool) : cellLineI v n i f = f (cellLine v n i) := by
  simp only [cellLineI, forceNat_eq, forceInt_eq, forceInts_eq, polyI_eq, cellLine, poly1]
  cases Nat.beq n 0 <;> rfl

/-! ### The sweeps -/

/-- The checks of some of the pieces between the numbers `lo` and `hi`. `L` at `m-o` is the function in units of `2^-W`, and the
code has the relative error `κ/2^48`. The sweep takes the multiple `2^(W-U)` of the function, whose value at the left end is
between 1/2 and 1. -/
noncomputable def sliceL (L : List Int) (W o lo hi κ : Nat) (l : List Piece) : Bool :=
  forceNat W fun W => forceNat o fun o => forceNat lo fun lo => forceNat hi fun hi =>
  evalI L ((lo:Int)-(o:Int)) fun S => forceNat (S.toNat.log2+1) fun U => forceInt ((U:Int)-(W:Int)) fun E =>
  Nat.ble 12 U && l.all fun u => Nat.beq u.g 0 && Nat.ble lo u.band.lo && Nat.ble (u.band.lo+u.band.n) hi &&
  evalI L ((u.band.lo:Int)-(o:Int)) fun S => forceNat (κ*S.toNat/2^(U-12)+1) fun need => u.ok L U o E need

theorem sliceL_add {L : List Int} {W o lo hi κ a b : Nat} {l : List Piece} (h : sliceL L W o lo hi κ (l.take a) = true)
    (s : sliceL L W o lo hi κ ((l.drop a).take b) = true) : sliceL L W o lo hi κ (l.take (a+b)) = true := by
  simp only [sliceL, forceNat_eq, forceInt_eq, evalI_eq, Bool.and_eq_true] at *
  rw [List.take_add, List.all_append, h.2, s.2]; exact ⟨h.1, rfl⟩

/-- The value at `m-o` is between the midpoints next to `y`. -/
noncomputable def lineOk (L : List Int) (T o m : Nat) (y : W) : Bool :=
  forceNat T fun T => evalI L ((m:Int)-(o:Int)) fun S => forceInt (S/2^71+1) fun R => inside T S R y.toNat

noncomputable def slice (v : Bool) (κ n i : Nat) (l : List Piece) : Bool :=
  cellLineI v n i fun L => sliceL L (lineU v n i) (cellO v i) (cellLo v i) (cellHi v i) κ l

noncomputable def clear (v : Bool) (κ n i : Nat) (l : List Piece) : Bool := chain (cellHi v i) l (cellLo v i) && slice v κ n i l

theorem slice_add {v : Bool} {κ n i a b : Nat} {l : List Piece} (h : slice v κ n i (l.take a) = true)
    (s : slice v κ n i ((l.drop a).take b) = true) : slice v κ n i (l.take (a+b)) = true := by
  simp only [slice, cellLineI_eq] at *
  exact sliceL_add h s

theorem clear_of {v : Bool} {κ n i a : Nat} {l : List Piece} (h : slice v κ n i (l.take a) = true)
    (c : (chain (cellHi v i) l (cellLo v i) && Nat.ble l.length a) = true) : clear v κ n i l = true := by
  rw [Bool.and_eq_true, Nat.ble_eq] at c
  rw [List.take_of_length_le c.2] at h
  rw [clear, c.1, h]; rfl

/-! ### The listed inputs -/

/-- The value of the cell at `m` is between the midpoints next to `y`. -/
noncomputable def cellOk (v : Bool) (n i : Nat) (L : List Int) (m : Nat) (y : W) : Bool := lineOk L (lineU v n i) (cellO v i) m y

/-- The code on the listed inputs, without those that `other` excludes. -/
noncomputable def runs (v : Bool) (n i : Nat) (other : W → Bool) (run : W → (W → Bool) → Bool) (l : List Piece) : Bool :=
  cellLineI v n i fun L => l.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m ||
    forceWord (cellWord v i m) fun a => other a || run a fun y => cellOk v n i L m y

theorem runs_add {v : Bool} {n i a b : Nat} {other : W → Bool} {run : W → (W → Bool) → Bool} {l : List Piece}
    (h : runs v n i other run (l.take a) = true) (s : runs v n i other run ((l.drop a).take b) = true) :
    runs v n i other run (l.take (a+b)) = true := by
  simp only [runs, cellLineI_eq] at *
  rw [List.take_add, List.all_append, h, s]; rfl

theorem runs_of {v : Bool} {n i a : Nat} {other : W → Bool} {run : W → (W → Bool) → Bool} {l : List Piece}
    (h : runs v n i other run (l.take a) = true) (c : Nat.ble l.length a = true) : runs v n i other run l = true := by
  rw [Nat.ble_eq] at c
  rwa [List.take_of_length_le c] at h

/-! Groups of eight checks. -/

theorem all_eight {p : Nat → Bool} {b : Nat} (h0 : p (8*b) = true) (h1 : p (8*b+1) = true) (h2 : p (8*b+2) = true)
    (h3 : p (8*b+3) = true) (h4 : p (8*b+4) = true) (h5 : p (8*b+5) = true) (h6 : p (8*b+6) = true) (h7 : p (8*b+7) = true) :
    (List.range' (8*b) 8).all p = true := by
  simp only [List.range', List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

theorem group {p : Nat → Bool} {i : Nat} (h : (List.range' (8*(i/8)) 8).all p = true) : p i = true :=
  List.all_eq_true.mp h i (by rw [List.mem_range'_1]; omega)

/-! ### `K_0` below `2^-50` -/

/-- `2^100*log 2`, rounded. -/
def ln2N : Nat := 878668439483319573618263538048

/-- `K_0 (x/2^k)` is close to `K_0 x + k*log 2`. The cells are those from `2^-50` to `2^-49`. -/
def tinyLine (k i : Nat) : List Int := Arc.raise ((k*ln2N*2^(lineU false 0 i-100) : Nat) : Int) (cellLine false 0 i)

noncomputable def tinyLineI (k i : Nat) (f : List Int → Bool) : Bool :=
  forceNat (k*ln2N*2^(lineU false 0 i-100)) fun c => cellLineI false 0 i fun L => forceInts (Arc.raise c L) f

theorem tinyLineI_eq (k i : Nat) (f : List Int → Bool) : tinyLineI k i f = f (tinyLine k i) := by
  simp only [tinyLineI, forceNat_eq, cellLineI_eq, forceInts_eq, tinyLine]

noncomputable def tinySlice (κ k i : Nat) (l : List Piece) : Bool :=
  tinyLineI k i fun L => sliceL L (lineU false 0 i) (cellO false i) (cellLo false i) (cellHi false i) κ l

noncomputable def tinyClear (κ k i : Nat) (l : List Piece) : Bool :=
  chain (cellHi false i) l (cellLo false i) && tinySlice κ k i l

theorem tinySlice_add {κ k i a b : Nat} {l : List Piece} (h : tinySlice κ k i (l.take a) = true)
    (s : tinySlice κ k i ((l.drop a).take b) = true) : tinySlice κ k i (l.take (a+b)) = true := by
  simp only [tinySlice, tinyLineI_eq] at *
  exact sliceL_add h s

theorem tinyClear_of {κ k i a : Nat} {l : List Piece} (h : tinySlice κ k i (l.take a) = true)
    (c : (chain (cellHi false i) l (cellLo false i) && Nat.ble l.length a) = true) : tinyClear κ k i l = true := by
  rw [Bool.and_eq_true, Nat.ble_eq] at c
  rw [List.take_of_length_le c.2] at h
  rw [tinyClear, c.1, h]; rfl

/-- The word `m*2^-(73+k)`. From `k = 77` on it is subnormal, and only multiples of `2^(k-76)` are words. -/
def tinyCode (k m : Nat) : Nat := cond (Nat.ble k 76) ((76-k)*2^23+m) (m/2^(k-76))
def noWord (k m : Nat) : Bool := Nat.blt 0 (m%2^(k-76))

/-- The value at `m-o` is between the midpoints next to `y`, also when `2^-(49+k)` of it is added. This covers the factor `e^x`. -/
noncomputable def lineNear (k : Nat) (L : List Int) (T o m : Nat) (y : W) : Bool :=
  forceNat T fun T => evalI L ((m:Int)-(o:Int)) fun S => forceInt (S/2^71+S/2^(49+k)+1) fun R => inside T S R y.toNat

noncomputable def tinyRuns (k i : Nat) (other : W → Bool) (run : W → (W → Bool) → Bool) (l : List Piece) : Bool :=
  tinyLineI k i fun L => l.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m || noWord k m ||
    forceWord (BitVec.ofNat 32 (tinyCode k m)) fun a => other a || run a fun y => lineNear k L (lineU false 0 i) (cellO false i) m y

theorem tinyRuns_add {k i a b : Nat} {other : W → Bool} {run : W → (W → Bool) → Bool} {l : List Piece}
    (h : tinyRuns k i other run (l.take a) = true) (s : tinyRuns k i other run ((l.drop a).take b) = true) :
    tinyRuns k i other run (l.take (a+b)) = true := by
  simp only [tinyRuns, tinyLineI_eq] at *
  rw [List.take_add, List.all_append, h, s]; rfl

theorem tinyRuns_of {k i a : Nat} {other : W → Bool} {run : W → (W → Bool) → Bool} {l : List Piece}
    (h : tinyRuns k i other run (l.take a) = true) (c : Nat.ble l.length a = true) : tinyRuns k i other run l = true := by
  rw [Nat.ble_eq] at c
  rwa [List.take_of_length_le c] at h

/-- The result of the code below `2^-50`. -/
noncomputable def deepF (a : W) (k : W → Bool) : Bool := tiny0F a fun v => forceWord (fadd v.hi v.lo) k

theorem deepF_sound {a : W} {k : W → Bool} (h : deepF a k = true) : k (fadd (tiny0 a).hi (tiny0 a).lo) = true := by
  rwa [deepF, tiny0F_eq, forceWord_eq] at h

/-- An entry of a table of hard inputs below `2^-50`. -/
noncomputable def tinyEntry (k i m : Nat) (a y : W) : Bool :=
  Nat.ble (cellLo false i) m && Nat.blt m (cellHi false i) && !noWord k m && Nat.beq (tinyCode k m) a.toNat &&
  tinyLineI k i fun L => lineNear k L (lineU false 0 i) (cellO false i) m y

/-- An entry of a table of hard inputs from `2^-50` on. -/
noncomputable def entry (v : Bool) (n i : Nat) (a y : W) : Bool :=
  forceNat (cellO v i) fun o => forceNat (a.toNat-(cellS v i+96-cellG v i)*2^23) fun m => Nat.ble (cellLo v i) m && Nat.blt m (cellHi v i) &&
  Nat.beq (cellWord v i m).toNat a.toNat && Nat.ble 0 o && cellLineI v n i fun L => cellOk v n i L m y

/-! ### From `2^52` on -/

/-- The word `a*4^j`. -/
def shifted (a : W) (j : Nat) : W := a + BitVec.ofNat 32 (j*2^24)

/-- The inputs from `2^48` on that the code recognizes by their pattern, and their values. -/
def isPattern (a : W) : Bool := BitVec.ule 0x57800000#32 a && ((a &&& 0xffffff#32) == 0x98825d#32 || (a &&& 0xffffff#32) == 0x1bffa4#32)
def patternOut (a : W) : W := cond ((a &&& 0xffffff#32) == 0x98825d#32) (0x3392f829#32 - ((a - 0x5798825d#32) >>> 1))
  (0x334d8225#32 - ((a - 0x581bffa4#32) >>> 1))

/-- The listed inputs of the cells from 800 on, times `4^j`. The result times `2^j` moves by less than `97/2^58` of itself. -/
noncomputable def tails (n i : Nat) (l : List Piece) : Bool :=
  cellLineI true n i fun L => forceNat (lineU true n i) fun T => l.all fun u => u.band.skip.all fun m =>
  Nat.ble (u.band.lo+u.band.n) m || forceWord (cellWord true i m) fun a => isPattern a ||
  farBaseF (DF.mk 0x3f800000#32 0x00000000#32) a fun b =>
  evalI L ((m:Int)-(cellO true i:Int)) fun S => forceInt (S*97/2^58+1) fun R => (List.range' 1 38).all fun j =>
    forceWord (-halfExpo (shifted a j)) fun w => forceInt w.toInt fun e =>
    Hyp.scaleF b.hi b.lo e fun y => inside (T+j) S R y.toNat

/-- From `x` to `4^j*x` the result times `2^j` moves by a part of it that is close to a number between `0` and `2*moveC n/2^55`. -/
def moveC (n : Nat) : Int := cond (Nat.beq n 0) 2 (-6)
def moveR (n : Nat) : Int := cond (Nat.beq n 0) 257 769

/-- The patterns up to `2^52`, and from there on. The table of `k1ef` has `0x581bffa4`. -/
noncomputable def patternsOk (n : Nat) : Bool :=
  ((([(785, 0x98825d), (801, 0x98825d), (809, 0x9bffa4)] : List (Nat × Nat)) ++ cond (Nat.beq n 0) [(793, 0x9bffa4)] []).all fun c =>
    cellLineI true n c.1 fun L => cellOk true n c.1 L c.2 (patternOut (cellWord true c.1 c.2))) &&
  ([(801, 0x98825d), (809, 0x9bffa4)] : List (Nat × Nat)).all fun c => cellLineI true n c.1 fun L => forceNat (lineU true n c.1 + 55) fun T =>
    evalI L ((c.2:Int)-(cellO true c.1:Int)) fun S => forceInt (S*moveR n/2^7+1) fun R => forceInt (S*(2^55+moveC n)) fun S =>
    (List.range' 1 38).all fun j => forceNat (patternOut (shifted (cellWord true c.1 c.2) j)).toNat fun y => inside (T+j) S R y

/-- The polynomial for `√(2x/π)*e^x*K_n x` in `16/x` begins with `1 + (4n²-1)/8*(1/x)`. -/
def startsWell (c : Int) (l : List Int) : Bool :=
  match l with
  | p::q::l => decide ((p-2^100).natAbs ≤ 2^20) && decide ((128*q-c*2^100).natAbs ≤ 2^30) && Nat.ble (total l) (2^90)
  | _ => false

/-! ### Facts for the real numbers -/

/-- The bound of the errors of the code from 2 on, in units of `2^-48`. -/
def kapFar (v : Bool) (i : Nat) : Nat :=
  cond v 29 (54 + 5*2^cond (Nat.blt i 416) 2 (cond (Nat.blt i 424) 3 (24-cellG v i)))

/-- `K_n x` is below half of the least number from 102 on. -/
noncomputable def smallOk (n : Nat) : Bool := cellLineI false n 518 fun L =>
  evalI L ((cellLo false 518:Int)-(cellO false 518:Int)) fun S => decide (S*2^150*(2^20+1) ≤ 2^20*2^lineU false n 518)

end AsIf.BesselK
