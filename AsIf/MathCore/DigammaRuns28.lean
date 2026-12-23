import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run8. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run8_25Hard : List Nat := [3828769]

def run8_25Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.cols (.rows (.cols .cell (.rows .cell .cell))
  .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)) (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell
  .cell) .cell)) .cell) (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .gone .cell)
  (.cols .cell .cell)))))) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)))))
  (.cols (.cols (.rows (.cols (.rows .cell (.cols (.rows .cell (.cols .gone .cell)) (.rows .cell (.cols .cell .cell)))) (.rows .cell .cell)) (.cols
  (.rows (.cols (.rows .cell .cell) (.rows (.cols .gone .cell) .cell)) .cell) (.rows (.cols (.rows .cell (.cols .gone .cell)) .cell) (.cols (.rows
  .cell .cell) (.rows (.cols .cell .cell) .cell))))) (.rows .cell (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell
  (.cols .cell .cell))))) (.cols (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.rows .cell .cell)))) (.cols (.cols (.cols .cell
  (.rows .cell (.cols (.rows .cell .cell) .cell))) .cell) .cell)) (.cols .cell (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell)
  .cell))], [(3697993, 3202428955, 0), (3763229, 954827135, 0), (3795998, 985369205, 0), (3795999, 947768817, 0), (3828763, 1007071446, 0), (3828768,
  984862087, 0), (3828789, 3168896705, 0), (3861539, 3096449983, 0), (3894308, 983612177, 0), (3927076, 998161462, 0)])]

theorem run8_25Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7)] [(9, 1)] run8_25Hard run8_25Cuts 14 15 = true := by decide +kernel

theorem run8_25Table : hardAll true 72 0 run8_25Hard = true := by decide +kernel

theorem run8_25Codes : codes true 72 0 run8_25Cuts = true := by decide +kernel

def run8_26Hard : List Nat := []

def run8_26Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell) (.cols (.rows .cell .cell) (.rows
  .cell .cell))) (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols
  (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) (.rows
  .cell (.cols .cell .cell))) (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell
  .cell) (.rows .cell .cell)) .cell)))) (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell (.cols .cell .cell))) (.cols (.rows .cell (.cols .cell
  .cell)) .cell)) (.rows (.cols .cell .cell) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell .cell)
  (.cols .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell)
  .cell) (.rows (.cols .cell .cell) (.cols .cell .cell)))))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell)
  (.cols (.rows .cell (.cols .cell .cell)) .cell)) (.rows .cell .cell)))))) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell
  .cell) .cell)) (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell)) .cell)) (.cols .cell .cell))) (.cols (.cols .cell .cell) (.cols
  .cell .cell))) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell))], [(3959840, 1011160125, 0), (3992599, 1021125688, 0), (3992615,
  1000734456, 0), (4025389, 3121635558, 0), (4058191, 3174596749, 0), (4123700, 3138951272, 0), (4156470, 3139599961, 0), (4189238, 956554914, 0)])]

theorem run8_26Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 7 33 11 7 7 231423 0 8 3 256 27647 28159 [(0, 0), (0, 1), (1, 1), (1,
  2), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 7)] [(9, 1)] run8_26Hard run8_26Cuts 15 16 = true := by decide +kernel

theorem run8_26Table : hardAll true 72 0 run8_26Hard = true := by decide +kernel

theorem run8_26Codes : codes true 72 0 run8_26Cuts = true := by decide +kernel

def run8_27Hard : List Nat := [1634406]

def run8_27Cuts : Marks := [([(3, .cols .cell (.cols .cell .cell)), (4, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell)), (3, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(1044259, 3216928524, 3)]),
  ([(3, .cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) .cell), (4, .cols .cell .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], [(1404709, 3216645742, 3)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols (.cols .cell .cell) .cell)), (3, .cols .cell .cell), (4, .cols (.cols .cell .cell)
  .cell)], [(1635129, 3229455792, 0), (1830644, 3215531189, 3)]),
  ([(4, .cols (.cols .cell .cell) (.cols .cell .cell))], [(2059799, 3211395592, 3)]),
  ([(3, .cols (.cols (.cols .cell .cell) .cell) .cell), (4, .cols .cell (.cols .cell .cell))], [(2126460, 3226878955, 1), (2158298, 3214871131, 3)]),
  ([(3, .cols .cell (.cols .cell .cell)), (4, .cols (.cols .cell .cell) .cell)], []),
  ([(4, .cols .cell (.cols .cell .cell))], [(2650869, 3228166660, 1)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols (.cols .cell (.cols (.cols .cell (.cols .cell .cell)) .cell)) .cell), (4, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) (.cols
  (.cols .cell .cell) .cell))], [(3272861, 3221408270, 2)]),
  ([(3, .cols .cell .cell), (4, .cols .cell (.cols .cell .cell))], [(3599993, 3211882287, 3)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell))), (3, .cols .cell (.cols (.cols .cell .cell) .cell)), (4, .cols .cell .cell)], []),
  ([(3, .cols .cell (.cols (.cols .cell .cell) .cell)), (4, .cols (.cols .cell .cell) .cell)], [(4124858, 3221384264, 2)])]

theorem run8_27Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 28159 29695 [(3, 4), (3, 5), (3, 6), (3,
  7), (3, 8), (3, 9)] [(9, 2), (8, 2)] run8_27Hard run8_27Cuts 0 16 = true := by decide +kernel

theorem run8_27Table : hardAll true 72 0 run8_27Hard = true := by decide +kernel

theorem run8_27Codes : codes true 72 0 run8_27Cuts = true := by decide +kernel

def run8_28Hard : List Nat := [3536716]

def run8_28Cuts : Marks := [([], []),
  ([], [(391097, 3239741179, 11)]),
  ([(8, .cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell), (12, .cols .cell .cell)], [(652902, 3236873423, 12), (654618, 3256474685, 0),
  (784854, 3245311736, 8)]),
  ([], []),
  ([(7, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([], []),
  ([(2, .cols .cell .cell), (15, .cols .cell .cell)], []),
  ([], [(2096242, 3253808705, 3)]),
  ([], []),
  ([(15, .cols .cell .cell)], []),
  ([], [(2718807, 3253233081, 3), (2783058, 3238726374, 11), (2814988, 3230795824, 14)]),
  ([], [(2948001, 3250230694, 4)]),
  ([], []),
  ([], [(3667506, 3235680653, 12)]),
  ([], []),
  ([(15, .cols .cell .cell)], [(3994662, 3230784186, 14)])]

theorem run8_28Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 29695 32063 [(3, 3), (3, 4), (3, 5), (3,
  6), (3, 7), (3, 8)] [(8, 5), (7, 7), (6, 3)] run8_28Hard run8_28Cuts 0 16 = true := by decide +kernel

theorem run8_28Table : hardAll true 72 0 run8_28Hard = true := by decide +kernel

theorem run8_28Codes : codes true 72 0 run8_28Cuts = true := by decide +kernel

def run8_29Hard : List Nat := []

def run8_29Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(2030952, 3257799581, 22)]),
  ([], [(2129833, 3283709525, 1), (2293656, 3281691543, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([(20, .cols .cell (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_29Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 32063 32695 [(3, 2), (3, 3), (3, 4), (3,
  5), (3, 6)] [(6, 4), (5, 7), (4, 7), (3, 5)] run8_29Hard run8_29Cuts 0 16 = true := by decide +kernel

theorem run8_29Table : hardAll true 72 0 run8_29Hard = true := by decide +kernel

theorem run8_29Codes : codes true 72 0 run8_29Cuts = true := by decide +kernel

def run8_30Hard : List Nat := []

def run8_30Cuts : Marks := [([], []),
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

theorem run8_30Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 3 33 11 7 7 231423 0 8 3 256 32695 32764 [(3, 0), (3, 1), (3, 2), (3,
  3)] [(3, 2), (2, 7), (1, 8), (0, 9)] run8_30Hard run8_30Cuts 0 16 = true := by decide +kernel

theorem run8_30Table : hardAll true 72 0 run8_30Hard = true := by decide +kernel

theorem run8_30Codes : codes true 72 0 run8_30Cuts = true := by decide +kernel

def run8_31Hard : List Nat := []

def run8_31Cuts : Marks := [([], []),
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

theorem run8_31Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 0 33 11 7 7 231423 0 8 3 256 32764 32768 [(3, 0)] [(0, 4)] run8_31Hard
  run8_31Cuts 0 16 = true := by decide +kernel

theorem run8_31Table : hardAll true 72 0 run8_31Hard = true := by decide +kernel

theorem run8_31Codes : codes true 72 0 run8_31Cuts = true := by decide +kernel

def run8_32Hard : List Nat := []

def run8_32Cuts : Marks := [([], []),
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

theorem run8_32Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 2 33 11 7 7 231423 0 8 3 256 1 55 [(3, 0), (3, 1), (3, 2)] [(0, 12),
  (1, 7), (2, 7)] run8_32Hard run8_32Cuts 16 32 = true := by decide +kernel

theorem run8_32Table : hardAll true 72 0 run8_32Hard = true := by decide +kernel

theorem run8_32Codes : codes true 72 0 run8_32Cuts = true := by decide +kernel

def run8_33Hard : List Nat := []

def run8_33Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5079329, 1122942962, 7)]),
  ([], []),
  ([], [(5570632, 1139184746, 21), (5701765, 1132227956, 15)]),
  ([], []),
  ([], [(6095447, 1114829445, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_33Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 6 33 11 7 7 231423 0 8 3 256 55 639 [(3, 3), (3, 4), (3, 5), (3, 6)]
  [(3, 7), (4, 7), (5, 7), (6, 3)] run8_33Hard run8_33Cuts 16 32 = true := by decide +kernel

theorem run8_33Table : hardAll true 72 0 run8_33Hard = true := by decide +kernel

theorem run8_33Codes : codes true 72 0 run8_33Cuts = true := by decide +kernel

def run8_34Hard : List Nat := []

def run8_34Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([(9, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7538509, 1102856416, 4)]),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_34Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 8 33 11 7 7 231423 0 8 3 256 639 3071 [(3, 5), (3, 6), (3, 7), (3, 8)]
  [(6, 4), (7, 7), (8, 5)] run8_34Hard run8_34Cuts 16 32 = true := by decide +kernel

theorem run8_34Table : hardAll true 72 0 run8_34Hard = true := by decide +kernel

theorem run8_34Codes : codes true 72 0 run8_34Cuts = true := by decide +kernel

def run8_35Hard : List Nat := []

def run8_35Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], [(5116386, 1095462705, 5), (5117815, 1093518789, 2)]),
  ([], []),
  ([], []),
  ([], [(6000605, 1096540978, 6)]),
  ([], []),
  ([], [(6428249, 1093933835, 2)]),
  ([], []),
  ([], []),
  ([], [(7278918, 1095900106, 5)]),
  ([(5, .cols .cell .cell)], []),
  ([(7, .cols .cell .cell)], []),
  ([], []),
  ([], [])]

theorem run8_35Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 9 33 11 7 7 231423 0 8 3 256 3071 7167 [(3, 8), (3, 9)] [(8, 2), (9,
  7)] run8_35Hard run8_35Cuts 16 32 = true := by decide +kernel

theorem run8_35Table : hardAll true 72 0 run8_35Hard = true := by decide +kernel

theorem run8_35Codes : codes true 72 0 run8_35Cuts = true := by decide +kernel

def run8_36Hard : List Nat := []

def run8_36Cuts : Marks := [([(1, .cols .cell .cell)], []),
  ([], []),
  ([(2, .cols (.cols (.cols .cell .cell) .cell) .cell), (3, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(8298434, 1092000764, 4), (8364958, 1091427015, 3)])]

theorem run8_36Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 10 33 11 7 7 231423 0 8 3 256 7167 12287 [(3, 7), (3, 8), (3, 9), (3,
  10)] [(10, 5)] run8_36Hard run8_36Cuts 16 32 = true := by decide +kernel

theorem run8_36Table : hardAll true 72 0 run8_36Hard = true := by decide +kernel

theorem run8_36Codes : codes true 72 0 run8_36Cuts = true := by decide +kernel

def run8_37Hard : List Nat := []

def run8_37Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(6798721, 1087022140, 0)]),
  ([], []),
  ([], [(7287924, 1088603243, 1)]),
  ([], []),
  ([], []),
  ([], []),
  ([(1, .cols .cell (.cols .cell .cell))], [])]

theorem run8_37Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 11 33 11 7 7 231423 0 8 3 256 12287 16383 [(3, 9), (3, 10), (3, 11)]
  [(10, 2), (11, 1)] run8_37Hard run8_37Cuts 16 32 = true := by decide +kernel

theorem run8_37Table : hardAll true 72 0 run8_37Hard = true := by decide +kernel

theorem run8_37Codes : codes true 72 0 run8_37Cuts = true := by decide +kernel

def run8_38Hard : List Nat := [4472854, 6538296, 7521785]

def run8_38Cuts : Marks := [([], []),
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
  ([], [(7292067, 1085931950, 3)]),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run8_38Sweep : Plane.slim ⟨100, 476, 250, 136, 11, 15, 616, byParts⟩ 7 11 33 11 7 7 231423 0 8 3 256 16383 21503 [(3, 10), (3, 11)] [(11, 1),
  (10, 3)] run8_38Hard run8_38Cuts 16 32 = true := by decide +kernel

theorem run8_38Table : hardAll true 72 0 run8_38Hard = true := by decide +kernel

theorem run8_38Codes : codes true 72 0 run8_38Cuts = true := by decide +kernel

end AsIf.Digamma
