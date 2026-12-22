import AsIf.MathCore.SincosBounds

/-!
The stage checks for each table index `n`, and for arguments in each binade `[2^-k, 2^(1-k)]`
near zero, where the error of the sine is relative.
-/

set_option Elab.async false

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane

/-! The last normalization adds registers 29 and 32 of `combineOps`. -/

/-- The large and the small addend of a combination with a table entry `w` that is not zero. -/
def large (w : W) : Range := (val w * 2^11, 2^155)
def rest : Range := (0, 2^137)

noncomputable def sumPair (n : Int) : Bool :=
  analyze T combineOps [exactly (sinHi n), exactly (sinLo n), exactly (cosHi n), exactly (cosLo n),
    sHi, sLo, cHi, cLo] [(v 29, large (sinHi n)), (v 32, rest)]

noncomputable def difPair (n : Int) : Bool :=
  analyze T combineOps [exactly (cosHi n), exactly (cosLo n), exactly (fneg (sinHi n)),
    exactly (fneg (sinLo n)), sHi, sLo, cHi, cLo] [(v 29, large (cosHi n)), (v 32, rest)]

/-- The entry is larger than both radii. -/
def dominant (w : W) : Bool := Nat.blt (2^155 + 2^137) (val w * 2^11).natAbs

/-! Near zero, with `|h|` in `[2^-k, 2^(1-k)]`. `s` is the sign of `h`. -/

/-- Smaller terms are not worth their time. The square needs more precision. -/
def tiny (k : Nat) : Nat := 2^(100-k)
def tiny2 (k : Nat) : Nat := 2^(100-2*k)
/-- `a*2^-k` and `a*4^-k`. -/
def lin (k a b : Nat) : Range := (0, a*2^(b-k))
def quad (k a b : Nat) : Range := (0, a*2^(b-2*k))
def near (s : Int) (k r e : Nat) : Range := (s*(3*2^(159-k) : Nat), r*2^(e-k))

def nHi (s : Int) (k : Nat) : Range := near s k 1 159
def nLo (k : Nat) : Range := lin k 1 137
def ndHi (s : Int) (k : Nat) : Range := near s k 2049 148
def ndLo (k : Nat) : Range := lin k 2049 126
def nqHi (k : Nat) : Range := quad k 2049 151
def nqLo (k : Nat) : Range := quad k 2049 127
def nsHi (s : Int) (k : Nat) : Range := near s k 2051 148
def nsLo (k : Nat) : Range := lin k 2049 126
def ncHi : Range := (2^160, 2^150)
def ncLo : Range := (0, 2^137)
def zero : Range := (0, 0)
def one' : Range := (2^160, 0)

noncomputable def nearAdd (s : Int) (k : Nat) : Bool :=
  analyze (tiny k) addOps [nHi s k, nLo k, zero, zero]
    [(v 13, ndHi s k), (v 15, ndLo k), (.sub (pair 13 15) (pair 0 1), lin k 2592 105)]

noncomputable def nearSquare (s : Int) (k : Nat) : Bool :=
  analyze (tiny2 k) squareOps [ndHi s k, ndLo k]
    [(v 7, nqHi k), (v 9, nqLo k),
      (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), quad k 1552 107)]

noncomputable def nearSin (s : Int) (k : Nat) : Bool :=
  analyze (tiny k) sinOps [ndHi s k, ndLo k, nqHi k, nqLo k]
    [(v 61, nsHi s k), (v 63, nsLo k),
      (.sub (pair 61 63) (.mul (pair 0 1) (.poly sinHalf (pair 2 3))), lin k 2592 105)]

noncomputable def nearSum (s : Int) (k : Nat) : Bool :=
  analyze (tiny k) combineOps [zero, zero, one', zero, nsHi s k, nsLo k, ncHi, ncLo]
    [(.sub (pair 33 35) (pair 4 5), lin k 2336 106), (v 29, near s k 129 152), (v 32, lin k 1 138)]

/-- Variables: the argument, then the errors of the four stages. -/
noncomputable def nearTotal (s : Int) (k : Nat) : Bool :=
  relate (tiny k) [near s k (2^22+1) 137, lin k 2592 105, quad k 1552 107, lin k 2592 105,
      lin k 2336 106]
    [(.sub (.add (.add (.mul (.add (v 0) (v 1)) (.poly sinHalf
      (.add (.mul (.add (v 0) (v 1)) (.add (v 0) (v 1))) (v 2)))) (v 3)) (v 4))
      (.poly sinCoeffs (v 0)), lin k 5 116)]

noncomputable def nearCheck (k : Nat) : Bool :=
  [1, -1].all fun s => nearAdd s k && nearSquare s k && nearSin s k && nearSum s k && nearTotal s k

/-- For each table index. -/
noncomputable def cellCheck (i : Nat) : Bool :=
  let n : Int := i - 16
  addCheck n && sumCheck n && difCheck n && cosTotal n && difPair n && dominant (cosHi n) &&
    (decide (n = 0) || (sinTotal n && sumPair n && dominant (sinHi n)))

theorem square_check : squareCheck = true := by decide +kernel
theorem sin_check : sinCheck = true := by decide +kernel
theorem cos_check : cosCheck = true := by decide +kernel

theorem cells_0 : ((List.range' 0 7).all cellCheck) = true := by decide +kernel
theorem cells_1 : ((List.range' 7 7).all cellCheck) = true := by decide +kernel
theorem cells_2 : ((List.range' 14 7).all cellCheck) = true := by decide +kernel
theorem cells_3 : ((List.range' 21 6).all cellCheck) = true := by decide +kernel
theorem cells_4 : ((List.range' 27 6).all cellCheck) = true := by decide +kernel

theorem near_0 : ((List.range' 6 5).all nearCheck) = true := by decide +kernel
theorem near_1 : ((List.range' 11 5).all nearCheck) = true := by decide +kernel
theorem near_2 : ((List.range' 16 5).all nearCheck) = true := by decide +kernel
theorem near_3 : ((List.range' 21 5).all nearCheck) = true := by decide +kernel
theorem near_4 : ((List.range' 26 5).all nearCheck) = true := by decide +kernel
theorem near_5 : ((List.range' 31 5).all nearCheck) = true := by decide +kernel
theorem near_6 : ((List.range' 36 5).all nearCheck) = true := by decide +kernel

theorem cell_check {n : Int} (h : n.natAbs ≤ 16) : cellCheck (n+16).toNat = true := by
  have a0 := List.all_eq_true.mp cells_0 (n+16).toNat
  have a1 := List.all_eq_true.mp cells_1 (n+16).toNat
  have a2 := List.all_eq_true.mp cells_2 (n+16).toNat
  have a3 := List.all_eq_true.mp cells_3 (n+16).toNat
  have a4 := List.all_eq_true.mp cells_4 (n+16).toNat
  simp only [List.mem_range'_1] at a0 a1 a2 a3 a4
  by_cases h0 : (n+16).toNat < 7
  · exact a0 (by omega)
  by_cases h1 : (n+16).toNat < 14
  · exact a1 (by omega)
  by_cases h2 : (n+16).toNat < 21
  · exact a2 (by omega)
  by_cases h3 : (n+16).toNat < 27
  · exact a3 (by omega)
  · exact a4 (by omega)

theorem near_check {k : Nat} (h : 6 ≤ k) (h' : k ≤ 40) : nearCheck k = true := by
  have a0 := List.all_eq_true.mp near_0 k
  have a1 := List.all_eq_true.mp near_1 k
  have a2 := List.all_eq_true.mp near_2 k
  have a3 := List.all_eq_true.mp near_3 k
  have a4 := List.all_eq_true.mp near_4 k
  have a5 := List.all_eq_true.mp near_5 k
  have a6 := List.all_eq_true.mp near_6 k
  simp only [List.mem_range'_1] at a0 a1 a2 a3 a4 a5 a6
  by_cases h0 : k < 11
  · exact a0 (by omega)
  by_cases h1 : k < 16
  · exact a1 (by omega)
  by_cases h2 : k < 21
  · exact a2 (by omega)
  by_cases h3 : k < 26
  · exact a3 (by omega)
  by_cases h4 : k < 31
  · exact a4 (by omega)
  by_cases h5 : k < 36
  · exact a5 (by omega)
  · exact a6 (by omega)

end AsIf.Sincos
