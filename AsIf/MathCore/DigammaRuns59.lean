import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run16. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run16_24Hard : List Nat := [5315441]

def run16_24Cuts : Marks := [([(2, .rows .cell .cell)], []),
  ([], [(4554740, 1066759350, 0)]),
  ([], [(4881396, 1066968427, 0)]),
  ([(4, .cols .cell .cell)], []),
  ([(3, .cols .cell .cell), (4, .cols .cell .cell)], [(5297262, 1084096532, 4), (5415654, 1089161166, 8)]),
  ([(3, .cols .cell .cell)], [(5531882, 1087070098, 6), (5736305, 1079895506, 2)]),
  ([(3, .cols .cell .cell)], []),
  ([], [(6111475, 1074278285, 1), (6178676, 1067750847, 0), (6213363, 1074307655, 1)])]

theorem run16_24Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 101 117 [(10, 0), (11, 0), (11, 1)]
  [(1, 7), (0, 2)] run16_24Hard run16_24Cuts 16 24 = true := by decide +kernel

theorem run16_24Table : hardAll true 80 0 run16_24Hard = true := by decide +kernel

theorem run16_24Codes : codes true 80 0 run16_24Cuts = true := by decide +kernel

def run16_25Hard : List Nat := []

def run16_25Cuts : Marks := [([], [(4229879, 3223286968, 8), (4249336, 3230229937, 7), (4260341, 1041784740, 10), (4280693, 1041892629, 10)]),
  ([], [(4480888, 3230191862, 7)]),
  ([], [(4954490, 3239706008, 5), (4963061, 1045413114, 10)]),
  ([(10, .rows .cell .cell)], [(5096949, 1046082715, 10), (5101557, 1046105641, 10), (5104125, 3254268145, 2), (5157115, 3244191179, 4)]),
  ([], [(5308789, 1047128705, 10), (5460341, 1047867137, 10)]),
  ([], [(5553910, 3211889169, 9), (5555061, 1048324563, 10), (5730421, 1048869639, 10)]),
  ([(11, .rows .cell .cell)], [(5774198, 3211626167, 9), (5820405, 1049082810, 10)]),
  ([], [(6055798, 3211295860, 9), (6080508, 3248625614, 3), (6270454, 3211048372, 9)])]

theorem run16_25Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 117 128 [(10, 0), (11, 0)] [(0, 11)]
  run16_25Hard run16_25Cuts 16 24 = true := by decide +kernel

theorem run16_25Table : hardAll true 80 0 run16_25Hard = true := by decide +kernel

theorem run16_25Codes : codes true 80 0 run16_25Cuts = true := by decide +kernel

def run16_26Hard : List Nat := []

def run16_26Cuts : Marks := [([], []),
  ([], [(6648461, 1101625421, 0)]),
  ([], []),
  ([], []),
  ([], [(7345156, 1110341431, 9)]),
  ([], []),
  ([], [(8002569, 1104019653, 4), (8048776, 1104966790, 5), (8073227, 1102638894, 2), (8092419, 1113156544, 10)]),
  ([], [])]

theorem run16_26Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 1 15 [(11, 0), (11, 1)] [(0, 12), (1,
  1)] run16_26Hard run16_26Cuts 24 32 = true := by decide +kernel

theorem run16_26Table : hardAll true 80 0 run16_26Hard = true := by decide +kernel

theorem run16_26Codes : codes true 80 0 run16_26Cuts = true := by decide +kernel

def run16_27Hard : List Nat := []

def run16_27Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_27Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 15 35 [(11, 1), (11, 2)] [(1, 6), (2,
  2)] run16_27Hard run16_27Cuts 24 32 = true := by decide +kernel

theorem run16_27Table : hardAll true 80 0 run16_27Hard = true := by decide +kernel

theorem run16_27Codes : codes true 80 0 run16_27Cuts = true := by decide +kernel

def run16_28Hard : List Nat := []

def run16_28Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7710638, 1096001121, 2)]),
  ([], []),
  ([], [])]

theorem run16_28Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 35 55 [(11, 2)] [(2, 5)] run16_28Hard
  run16_28Cuts 24 32 = true := by decide +kernel

theorem run16_28Table : hardAll true 80 0 run16_28Hard = true := by decide +kernel

theorem run16_28Codes : codes true 80 0 run16_28Cuts = true := by decide +kernel

def run16_29Hard : List Nat := []

def run16_29Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([], [])]

theorem run16_29Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 3 33 11 7 7 262023 0 16 11 65536 55 75 [(11, 1), (11, 2), (11, 3)] [(3,
  2), (2, 1)] run16_29Hard run16_29Cuts 24 32 = true := by decide +kernel

theorem run16_29Table : hardAll true 80 0 run16_29Hard = true := by decide +kernel

theorem run16_29Codes : codes true 80 0 run16_29Cuts = true := by decide +kernel

def run16_30Hard : List Nat := []

def run16_30Cuts : Marks := [([], []),
  ([], []),
  ([], []),
  ([(5, .cols .cell .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_30Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 75 95 [(11, 1), (11, 2)] [(2, 5)]
  run16_30Hard run16_30Cuts 24 32 = true := by decide +kernel

theorem run16_30Table : hardAll true 80 0 run16_30Hard = true := by decide +kernel

theorem run16_30Codes : codes true 80 0 run16_30Cuts = true := by decide +kernel

def run16_31Hard : List Nat := []

def run16_31Cuts : Marks := [([], [(6449131, 1086565850, 2)]),
  ([], [(6759662, 1084309438, 1)]),
  ([], []),
  ([], []),
  ([], [(7351150, 1084389766, 1)]),
  ([], [(7737197, 1085281681, 1)]),
  ([], [(8103519, 1091332024, 7)]),
  ([], [(8336619, 1086816971, 2)])]

theorem run16_31Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 2 33 11 7 7 262023 0 16 11 65536 95 113 [(11, 1), (11, 2)] [(2, 1), (1,
  7)] run16_31Hard run16_31Cuts 24 32 = true := by decide +kernel

theorem run16_31Table : hardAll true 80 0 run16_31Hard = true := by decide +kernel

theorem run16_31Codes : codes true 80 0 run16_31Cuts = true := by decide +kernel

def run16_32Hard : List Nat := [8075378]

def run16_32Cuts : Marks := [([], [(6406005, 1050437955, 9)]),
  ([], [(6697586, 1077504539, 12), (6698232, 3229858494, 6)]),
  ([], [(6851575, 3222495202, 7)]),
  ([], [(7115893, 1052010552, 9), (7291259, 3244037765, 3), (7336954, 3239533740, 4)]),
  ([], [(7387381, 1052593012, 9)]),
  ([], [(7689078, 3209498606, 8)]),
  ([], [(8083446, 3209092046, 8)]),
  ([], [(8201084, 3248553910, 2), (8321270, 3208851549, 8)])]

theorem run16_32Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 1 33 11 7 7 262023 0 16 11 65536 113 127 [(11, 0), (11, 1)] [(1, 1),
  (0, 12)] run16_32Hard run16_32Cuts 24 32 = true := by decide +kernel

theorem run16_32Table : hardAll true 80 0 run16_32Hard = true := by decide +kernel

theorem run16_32Codes : codes true 80 0 run16_32Cuts = true := by decide +kernel

def run16_33Hard : List Nat := []

def run16_33Cuts : Marks := [([], []),
  ([], []),
  ([], [(6817663, 3270022149, 0)]),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [])]

theorem run16_33Sweep : Plane.slim ⟨100, 204, 246, 134, 11, 7, 344, byParts⟩ 7 0 33 11 7 7 262023 0 16 11 65536 127 128 [(11, 0)] [(0, 1)]
  run16_33Hard run16_33Cuts 24 32 = true := by decide +kernel

theorem run16_33Table : hardAll true 80 0 run16_33Hard = true := by decide +kernel

theorem run16_33Codes : codes true 80 0 run16_33Cuts = true := by decide +kernel

end AsIf.Digamma
