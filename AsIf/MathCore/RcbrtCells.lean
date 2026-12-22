import AsIf.MathCore.RcbrtGrid

/-!
The kernel sweeps all significands, for each residue of the exponent modulo 3. It frees the
packed numbers after each theorem, so every group of cells is its own theorem.
-/

namespace AsIf.Rcbrt

/-- Skipped inputs for the residue 0, one list for each cell (`.local/verify/rcbrt/sweep.py`). -/
def near0 : List (List Nat) :=
  [[], [9318, 38533], [], [], [], [], [], [], [73052], [], [], [], [], [], [19659], [], [], [],
  [], [], [115778], [], [], [], [], [], [94065], [], [], [], [], [], [], [64741], [], [], [96739],
  [], [], [], [128251], [8313], [], [], [], [], [], [], [], [34700, 102556], [], [], [], [],
  [39987], [], [], [], [], [105161], [], [], [], []]

/-- Skipped inputs for the residue 1, one list for each cell. -/
def near1 : List (List Nat) :=
  [[], [], [], [], [], [], [44342], [], [54864], [], [], [102111, 111648], [], [], [], [], [], [],
  [], [], [68644], [], [], [66599], [], [], [1770, 99701], [], [], [], [], [], [16455, 44733], [],
  [], [], [], [], [], [126838], [], [], [100246], [98076], [], [], [], [], [], [86951], [], [],
  [71779], [35656], [], [92297], [], [], [], [], [], [], [], []]

/-- Skipped inputs for the residue 2, one list for each cell. -/
def near2 : List (List Nat) :=
  [[], [], [107319], [], [], [], [], [], [71526], [], [], [], [], [], [10727], [57845], [], [],
  [115425], [], [], [], [], [], [], [], [], [14339, 91521], [], [], [], [86715], [],
  [1072, 35961], [], [75072, 128420], [79209], [], [], [], [], [], [], [72207], [], [], [], [],
  [], [38897], [], [60987], [], [], [], [123694], [110935], [], [], [], [], [108296], [],
  [68107, 131063, 131069]]

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem clear0_0 : clear 1 near0 0 = true := by decide +kernel
theorem clear0_1 : clear 1 near0 1 = true := by decide +kernel
theorem clear0_2 : clear 1 near0 2 = true := by decide +kernel
theorem clear0_3 : clear 1 near0 3 = true := by decide +kernel
theorem clear0_4 : clear 1 near0 4 = true := by decide +kernel
theorem clear0_5 : clear 1 near0 5 = true := by decide +kernel
theorem clear0_6 : clear 1 near0 6 = true := by decide +kernel
theorem clear0_7 : clear 1 near0 7 = true := by decide +kernel

theorem clear0 : ∀ g < 8, clear 1 near0 g = true
  | 0, _ => clear0_0
  | 1, _ => clear0_1
  | 2, _ => clear0_2
  | 3, _ => clear0_3
  | 4, _ => clear0_4
  | 5, _ => clear0_5
  | 6, _ => clear0_6
  | 7, _ => clear0_7

theorem clear1_0 : clear 2 near1 0 = true := by decide +kernel
theorem clear1_1 : clear 2 near1 1 = true := by decide +kernel
theorem clear1_2 : clear 2 near1 2 = true := by decide +kernel
theorem clear1_3 : clear 2 near1 3 = true := by decide +kernel
theorem clear1_4 : clear 2 near1 4 = true := by decide +kernel
theorem clear1_5 : clear 2 near1 5 = true := by decide +kernel
theorem clear1_6 : clear 2 near1 6 = true := by decide +kernel
theorem clear1_7 : clear 2 near1 7 = true := by decide +kernel

theorem clear1 : ∀ g < 8, clear 2 near1 g = true
  | 0, _ => clear1_0
  | 1, _ => clear1_1
  | 2, _ => clear1_2
  | 3, _ => clear1_3
  | 4, _ => clear1_4
  | 5, _ => clear1_5
  | 6, _ => clear1_6
  | 7, _ => clear1_7

theorem clear2_0 : clear 4 near2 0 = true := by decide +kernel
theorem clear2_1 : clear 4 near2 1 = true := by decide +kernel
theorem clear2_2 : clear 4 near2 2 = true := by decide +kernel
theorem clear2_3 : clear 4 near2 3 = true := by decide +kernel
theorem clear2_4 : clear 4 near2 4 = true := by decide +kernel
theorem clear2_5 : clear 4 near2 5 = true := by decide +kernel
theorem clear2_6 : clear 4 near2 6 = true := by decide +kernel
theorem clear2_7 : clear 4 near2 7 = true := by decide +kernel

theorem clear2 : ∀ g < 8, clear 4 near2 g = true
  | 0, _ => clear2_0
  | 1, _ => clear2_1
  | 2, _ => clear2_2
  | 3, _ => clear2_3
  | 4, _ => clear2_4
  | 5, _ => clear2_5
  | 6, _ => clear2_6
  | 7, _ => clear2_7

/-- Every unlisted significand is far from the midpoints, for each residue `r` and `K = 2^r`. -/
theorem far_all {r m : Nat} (hr : r < 3) (lo : 2^23 ≤ m) (hi : m < 2^24)
    (hl : m ∉ points (match r with | 0 => near0 | 1 => near1 | _ => near2)) :
    Far (((2^r*m : Nat) : Rat)/2^23) :=
  match r, hr with
  | 0, _ => clear_sound (K := 1) clear0 rfl lo hi hl
  | 1, _ => clear_sound (K := 2) clear1 rfl lo hi hl
  | 2, _ => clear_sound (K := 4) clear2 rfl lo hi hl

end AsIf.Rcbrt
