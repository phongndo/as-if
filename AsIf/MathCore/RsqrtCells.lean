import AsIf.MathCore.RsqrtGrid

/-!
The kernel sweeps all significands, for each parity of the exponent. It frees the packed
numbers after each theorem, so every group of cells is its own theorem.
-/

namespace AsIf.Rsqrt

/-- Skipped inputs for the residue 0, one list for each cell (`.local/verify/rsqrt/sweep.py`). -/
def near0 : List (List Nat) :=
  [[], [116663, 130456], [], [], [49363], [23686], [], [], [], [84394], [50486], [], [], [],
  [40984, 64836, 112336], [], [], [], [39956], [77568], [], [], [], [], [], [30880], [], [100155],
  [52465], [6334, 10809], [], [], [], [52095], [], [21466], [], [], [], [], [8494, 103173],
  [8335], [], [36323, 110240], [], [59714], [70322], [], [], [123566], [], [], [], [], [78384],
  [], [], [35589], [21141], [], [120162], [], [11094], []]

/-- Skipped inputs for the residue 1, one list for each cell. -/
def near1 : List (List Nat) :=
  [[76367], [], [], [], [127032], [130297], [], [30324], [22413, 76156, 130503], [], [122934],
  [26925, 130766], [], [], [119146, 130216], [], [29772, 48946, 110738], [94331], [], [], [24551],
  [], [], [], [], [], [3388, 13228, 55777, 87193], [], [], [6371], [121190], [], [],
  [42914, 60694], [], [], [], [], [58451], [], [], [], [], [], [], [], [], [], [], [], [53474],
  [], [], [12182, 16078, 65359], [63672], [], [], [], [], [], [], [], [27234, 113580, 123361],
  [54807, 131062, 131066, 131070]]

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

end AsIf.Rsqrt
