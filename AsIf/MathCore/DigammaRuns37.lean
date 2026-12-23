import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run10. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run10_36Hard : List Nat := []

def run10_36Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows (.rows (.rows (.rows .cell
  .cell) .cell) .cell) .cell) .cell) (.rows (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .gone)))) (.rows (.rows
  (.rows (.rows .cell .cell) .cell) .cell) (.rows .cell .cell))))) (.cols (.cols (.rows .cell (.rows .cell (.rows (.rows .cell .cell) (.rows (.rows
  .cell .cell) (.rows .cell .gone))))) .cell) .cell)) (.cols (.cols .cell (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.cols .cell .cell)))
  (.cols .cell .cell)) (.cols .cell .cell))], [(7937026, 3143446758, 0), (7969793, 1004628632, 0), (7994370, 956871907, 0), (8018946, 987071262, 0),
  (8100867, 3134794221, 0), (8125443, 3106934494, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows (.rows (.rows .cell .cell)
  .cell) .cell)))) (.cols (.cols (.rows (.rows (.rows (.rows (.rows .cell .cell) .cell) .cell) (.rows (.rows .cell .cell) .cell)) (.rows (.rows (.rows
  .cell .cell) .cell) .cell)) (.rows (.rows .cell (.rows .cell (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.rows (.rows (.rows .gone
  .cell) (.rows .cell .cell)) (.rows .cell .cell)) (.rows .cell .cell)))) (.cols (.rows .cell (.rows .cell (.rows .cell (.rows .cell (.rows .cell
  .cell))))) (.rows (.rows .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols .cell .cell) (.cols .cell .cell)))
  (.cols (.cols .cell .cell) .cell))], [(8133635, 967568365, 0), (8141844, 3188816568, 0), (8174609, 3186267208, 0), (8199173, 3158924763, 0),
  (8264708, 3093077624, 0), (8272900, 971387729, 0), (8371205, 3137434975, 0)])]

theorem run10_36Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 4 33 10 6 7 254207 0 10 5 1024 7167 7231 [(0, 0), (1, 0), (2, 0), (3,
  0), (4, 0), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)] [(6, 1)] run10_36Hard run10_36Cuts 30 32 = true := by decide +kernel

theorem run10_36Table : hardAll true 74 0 run10_36Hard = true := by decide +kernel

theorem run10_36Codes : codes true 74 0 run10_36Cuts = true := by decide +kernel

def run10_37Hard : List Nat := []

def run10_37Cuts : Marks := [([(5, .cols .cell (.cols .cell .cell)), (8, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell)], [(4218215, 3231106017, 4)]),
  ([(6, .cols .cell .cell), (7, .cols .cell .cell), (8, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))), (9, .cols .cell
  (.cols (.cols (.cols .cell .cell) .cell) .cell))], []),
  ([(7, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell)], [(4774984, 3210100822, 8)]),
  ([(6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell)], []),
  ([(7, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell)], [(5389437, 3215524980, 8)]),
  ([(9, .cols .cell .cell)], []),
  ([(1, .cols .cell .cell), (5, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell)], []),
  ([(6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols .cell .cell)], [(6053161, 3227515822, 5)]),
  ([(9, .cols (.cols .cell .cell) .cell)], [(6536644, 3235031652, 1)]),
  ([(5, .cols .cell (.cols .cell .cell)), (6, .cols .cell .cell), (8, .cols (.cols .cell .cell) .cell), (9, .cols .cell .cell)], [(6765656, 3210317349,
  8)]),
  ([(5, .cols .cell (.cols .cell .cell)), (9, .cols .cell .cell)], []),
  ([(9, .cols .cell .cell)], [(7175484, 3228502833, 5), (7200208, 3235594256, 1)]),
  ([(6, .cols .cell .cell), (9, .cols .cell .cell)], [(7371869, 3210482630, 8), (7568749, 3230852232, 4)]),
  ([(6, .cols .cell .cell), (8, .cols .cell .cell), (9, .cols (.cols .cell .cell) .cell)], []),
  ([(9, .cols (.cols .cell .cell) (.cols (.cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell)))) .cell))], [(7912537, 3209257672,
  8), (8027434, 3227045340, 5)]),
  ([(9, .cols (.cols .cell .cell) (.cols .cell .cell))], [(8354925, 3212159732, 8)])]

theorem run10_37Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 6 33 10 6 7 254207 0 10 5 1024 7231 7679 [(4, 0), (5, 0), (5, 1), (5,
  2), (5, 3), (5, 4), (5, 5), (5, 6)] [(6, 5), (5, 4)] run10_37Hard run10_37Cuts 16 32 = true := by decide +kernel

theorem run10_37Table : hardAll true 74 0 run10_37Hard = true := by decide +kernel

theorem run10_37Codes : codes true 74 0 run10_37Cuts = true := by decide +kernel

def run10_38Hard : List Nat := []

def run10_38Cuts : Marks := [([], []),
  ([], []),
  ([(8, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6291296, 3257832407, 4)]),
  ([(8, .cols .cell (.cols .cell .cell))], []),
  ([], []),
  ([], []),
  ([(16, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell) .cell)], [(7200637, 3260790942, 1)]),
  ([], [(7421643, 3247870629, 14)]),
  ([(21, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([], [(8077086, 3252971560, 9)]),
  ([], [(8265537, 3255617668, 6)])]

theorem run10_38Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 5 33 10 6 7 254207 0 10 5 1024 7679 8071 [(5, 0), (5, 1), (5, 2), (5,
  3), (5, 4), (5, 5)] [(5, 6), (4, 10), (3, 5)] run10_38Hard run10_38Cuts 16 32 = true := by decide +kernel

theorem run10_38Table : hardAll true 74 0 run10_38Hard = true := by decide +kernel

theorem run10_38Codes : codes true 74 0 run10_38Cuts = true := by decide +kernel

def run10_39Hard : List Nat := []

def run10_39Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6537106, 3263551319, 25)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(17, .cols (.cols .cell .cell) .cell)], []),
  ([], [])]

theorem run10_39Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 3 33 10 6 7 254207 0 10 5 1024 8071 8174 [(5, 0), (5, 1), (5, 2), (5,
  3)] [(3, 5), (2, 10), (1, 11), (0, 1)] run10_39Hard run10_39Cuts 16 32 = true := by decide +kernel

theorem run10_39Table : hardAll true 74 0 run10_39Hard = true := by decide +kernel

theorem run10_39Codes : codes true 74 0 run10_39Cuts = true := by decide +kernel

def run10_40Hard : List Nat := []

def run10_40Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run10_40Sweep : Plane.slim ⟨100, 408, 246, 134, 10, 13, 548, byParts⟩ 7 0 33 10 6 7 254207 0 10 5 1024 8174 8192 [(5, 0)] [(0, 18)]
  run10_40Hard run10_40Cuts 16 32 = true := by decide +kernel

theorem run10_40Table : hardAll true 74 0 run10_40Hard = true := by decide +kernel

theorem run10_40Codes : codes true 74 0 run10_40Cuts = true := by decide +kernel

end AsIf.Digamma
