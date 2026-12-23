import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades runH. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def runH_21Hard : List Nat := []

def runH_21Cuts : Marks := [([(3, .cell), (7, .cell), (8, .cell), (9, .cols .cell .cell)], [(11733130, 3221496709, 4)])]

theorem runH_21Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 11632640 11812864 [(0, 13), (0, 14)] [(14,
  11)] runH_21Hard runH_21Cuts 0 1 = true := by decide +kernel

theorem runH_21Table : hardAll true 63 8388608 runH_21Hard = true := by decide +kernel

theorem runH_21Codes : codes true 63 8388608 runH_21Cuts = true := by decide +kernel

def runH_22Hard : List Nat := []

def runH_22Cuts : Marks := [([], [(11924355, 3222197125, 7), (11961036, 3222336194, 4), (12025413, 3222584182, 1)])]

theorem runH_22Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 11812864 12042240 [(0, 14)] [(14, 14)]
  runH_22Hard runH_22Cuts 0 1 = true := by decide +kernel

theorem runH_22Table : hardAll true 63 8388608 runH_22Hard = true := by decide +kernel

theorem runH_22Codes : codes true 63 8388608 runH_22Cuts = true := by decide +kernel

def runH_23Hard : List Nat := []

def runH_23Cuts : Marks := [([], [(12259967, 3223533293, 0)])]

theorem runH_23Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 12042240 12271616 [(0, 14)] [(14, 14)]
  runH_23Hard runH_23Cuts 0 1 = true := by decide +kernel

theorem runH_23Table : hardAll true 63 8388608 runH_23Hard = true := by decide +kernel

theorem runH_23Codes : codes true 63 8388608 runH_23Cuts = true := by decide +kernel

def runH_24Hard : List Nat := []

def runH_24Cuts : Marks := [([], [])]

theorem runH_24Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 12271616 12500992 [(0, 14)] [(14, 14)]
  runH_24Hard runH_24Cuts 0 1 = true := by decide +kernel

theorem runH_24Table : hardAll true 63 8388608 runH_24Hard = true := by decide +kernel

theorem runH_24Codes : codes true 63 8388608 runH_24Cuts = true := by decide +kernel

def runH_25Hard : List Nat := []

def runH_25Cuts : Marks := [([], [(12648177, 3225289305, 5), (12694635, 3225517589, 2)])]

theorem runH_25Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 12500992 12730368 [(0, 14)] [(14, 14)]
  runH_25Hard runH_25Cuts 0 1 = true := by decide +kernel

theorem runH_25Table : hardAll true 63 8388608 runH_25Hard = true := by decide +kernel

theorem runH_25Codes : codes true 63 8388608 runH_25Cuts = true := by decide +kernel

def runH_26Hard : List Nat := []

def runH_26Cuts : Marks := [([], [(12854001, 3226334791, 6), (12892070, 3226538327, 4), (12930986, 3226749921, 1), (12948399, 3226845783, 0)])]

theorem runH_26Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 12730368 12959744 [(0, 14)] [(14, 14)]
  runH_26Hard runH_26Cuts 0 1 = true := by decide +kernel

theorem runH_26Table : hardAll true 63 8388608 runH_26Hard = true := by decide +kernel

theorem runH_26Codes : codes true 63 8388608 runH_26Cuts = true := by decide +kernel

def runH_27Hard : List Nat := []

def runH_27Cuts : Marks := [([(1, .cell)], [(13061719, 3227488362, 6)])]

theorem runH_27Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 12959744 13172736 [(0, 14)] [(14, 13)]
  runH_27Hard runH_27Cuts 0 1 = true := by decide +kernel

theorem runH_27Table : hardAll true 63 8388608 runH_27Hard = true := by decide +kernel

theorem runH_27Codes : codes true 63 8388608 runH_27Cuts = true := by decide +kernel

def runH_28Hard : List Nat := []

def runH_28Cuts : Marks := [([(4, .cell), (7, .cell)], [(13246170, 3228610083, 8), (13341717, 3229232382, 2), (13343926, 3229247129, 2)])]

theorem runH_28Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 13172736 13385728 [(0, 14)] [(14, 13)]
  runH_28Hard runH_28Cuts 0 1 = true := by decide +kernel

theorem runH_28Table : hardAll true 63 8388608 runH_28Hard = true := by decide +kernel

theorem runH_28Codes : codes true 63 8388608 runH_28Cuts = true := by decide +kernel

def runH_29Hard : List Nat := []

def runH_29Cuts : Marks := [([(9, .cell)], [(13388825, 3229550575, 12), (13514582, 3230026985, 5)])]

theorem runH_29Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 13385728 13598720 [(0, 14)] [(14, 13)]
  runH_29Hard runH_29Cuts 0 1 = true := by decide +kernel

theorem runH_29Table : hardAll true 63 8388608 runH_29Hard = true := by decide +kernel

theorem runH_29Codes : codes true 63 8388608 runH_29Cuts = true := by decide +kernel

def runH_30Hard : List Nat := []

def runH_30Cuts : Marks := [([], [(13615094, 3230405072, 13), (13703705, 3230756848, 7), (13827027, 3231278288, 0)])]

theorem runH_30Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 13598720 13828096 [(0, 14)] [(14, 14)]
  runH_30Hard runH_30Cuts 0 1 = true := by decide +kernel

theorem runH_30Table : hardAll true 63 8388608 runH_30Hard = true := by decide +kernel

theorem runH_30Codes : codes true 63 8388608 runH_30Cuts = true := by decide +kernel

def runH_31Hard : List Nat := []

def runH_31Cuts : Marks := [([], [(13855312, 3231403546, 12), (14005922, 3232110005, 3)])]

theorem runH_31Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 13828096 14057472 [(0, 14)] [(14, 14)]
  runH_31Hard runH_31Cuts 0 1 = true := by decide +kernel

theorem runH_31Table : hardAll true 63 8388608 runH_31Hard = true := by decide +kernel

theorem runH_31Codes : codes true 63 8388608 runH_31Cuts = true := by decide +kernel

def runH_32Hard : List Nat := []

def runH_32Cuts : Marks := [([], [(14163176, 3232927768, 7), (14243322, 3233380898, 2)])]

theorem runH_32Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 14057472 14286848 [(0, 14)] [(14, 14)]
  runH_32Hard runH_32Cuts 0 1 = true := by decide +kernel

theorem runH_32Table : hardAll true 63 8388608 runH_32Hard = true := by decide +kernel

theorem runH_32Codes : codes true 63 8388608 runH_32Cuts = true := by decide +kernel

def runH_33Hard : List Nat := []

def runH_33Cuts : Marks := [([], [(14447011, 3234663964, 4)])]

theorem runH_33Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 14286848 14516224 [(0, 14)] [(14, 14)]
  runH_33Hard runH_33Cuts 0 1 = true := by decide +kernel

theorem runH_33Table : hardAll true 63 8388608 runH_33Hard = true := by decide +kernel

theorem runH_33Codes : codes true 63 8388608 runH_33Cuts = true := by decide +kernel

def runH_34Hard : List Nat := []

def runH_34Cuts : Marks := [([], [(14604559, 3235812168, 8), (14718683, 3236748418, 1)])]

theorem runH_34Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 14516224 14745600 [(0, 14)] [(14, 14)]
  runH_34Hard runH_34Cuts 0 1 = true := by decide +kernel

theorem runH_34Table : hardAll true 63 8388608 runH_34Hard = true := by decide +kernel

theorem runH_34Codes : codes true 63 8388608 runH_34Cuts = true := by decide +kernel

def runH_35Hard : List Nat := []

def runH_35Cuts : Marks := [([], [(14772813, 3237228194, 12), (14828014, 3237743839, 8), (14930841, 3238393123, 2), (14963628, 3238570860, 0)])]

theorem runH_35Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 14745600 14974976 [(0, 14)] [(14, 14)]
  runH_35Hard runH_35Cuts 0 1 = true := by decide +kernel

theorem runH_35Table : hardAll true 63 8388608 runH_35Hard = true := by decide +kernel

theorem runH_35Codes : codes true 63 8388608 runH_35Cuts = true := by decide +kernel

def runH_36Hard : List Nat := []

def runH_36Cuts : Marks := [([], [])]

theorem runH_36Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 14974976 15204352 [(0, 14)] [(14, 14)]
  runH_36Hard runH_36Cuts 0 1 = true := by decide +kernel

theorem runH_36Table : hardAll true 63 8388608 runH_36Hard = true := by decide +kernel

theorem runH_36Codes : codes true 63 8388608 runH_36Cuts = true := by decide +kernel

def runH_37Hard : List Nat := []

def runH_37Cuts : Marks := [([], [(15327768, 3241068481, 6), (15345519, 3241221912, 5), (15376536, 3241499160, 3)])]

theorem runH_37Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 15204352 15433728 [(0, 14)] [(14, 14)]
  runH_37Hard runH_37Cuts 0 1 = true := by decide +kernel

theorem runH_37Table : hardAll true 63 8388608 runH_37Hard = true := by decide +kernel

theorem runH_37Codes : codes true 63 8388608 runH_37Cuts = true := by decide +kernel

def runH_38Hard : List Nat := []

def runH_38Cuts : Marks := [([], [(15652009, 3244619666, 0)])]

theorem runH_38Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 15433728 15663104 [(0, 14)] [(14, 14)]
  runH_38Hard runH_38Cuts 0 1 = true := by decide +kernel

theorem runH_38Table : hardAll true 63 8388608 runH_38Hard = true := by decide +kernel

theorem runH_38Codes : codes true 63 8388608 runH_38Cuts = true := by decide +kernel

def runH_39Hard : List Nat := [15732207]

def runH_39Cuts : Marks := [([], [(15879552, 3247505838, 0)])]

theorem runH_39Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 15663104 15892480 [(0, 14)] [(14, 14)]
  runH_39Hard runH_39Cuts 0 1 = true := by decide +kernel

theorem runH_39Table : hardAll true 63 8388608 runH_39Hard = true := by decide +kernel

theorem runH_39Codes : codes true 63 8388608 runH_39Cuts = true := by decide +kernel

def runH_40Hard : List Nat := []

def runH_40Cuts : Marks := [([(8, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], [(15947817, 3248317982, 7), (15993420, 3248938789, 4)])]

theorem runH_40Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 15892480 16072704 [(0, 10), (0, 11), (0,
  12), (0, 13), (0, 14)] [(14, 11)] runH_40Hard runH_40Cuts 0 1 = true := by decide +kernel

theorem runH_40Table : hardAll true 63 8388608 runH_40Hard = true := by decide +kernel

theorem runH_40Codes : codes true 63 8388608 runH_40Cuts = true := by decide +kernel

def runH_41Hard : List Nat := []

def runH_41Cuts : Marks := [([(12, .cols .cell .cell)], [(16223188, 3253611933, 2)])]

theorem runH_41Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 16072704 16269312 [(0, 13), (0, 14)] [(14,
  12)] runH_41Hard runH_41Cuts 0 1 = true := by decide +kernel

theorem runH_41Table : hardAll true 63 8388608 runH_41Hard = true := by decide +kernel

theorem runH_41Codes : codes true 63 8388608 runH_41Cuts = true := by decide +kernel

def runH_42Hard : List Nat := []

def runH_42Cuts : Marks := [([(13, .cols (.cols .cell .cell) .cell)], [(16335845, 3256226763, 8), (16383425, 3257432693, 6)])]

theorem runH_42Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 16269312 16482304 [(0, 12), (0, 13), (0,
  14)] [(14, 13)] runH_42Hard runH_42Cuts 0 1 = true := by decide +kernel

theorem runH_42Table : hardAll true 63 8388608 runH_42Hard = true := by decide +kernel

theorem runH_42Codes : codes true 63 8388608 runH_42Cuts = true := by decide +kernel

def runH_43Hard : List Nat := []

def runH_43Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell), (10, .cols .cell .cell)], [(16511968, 3262850399, 11), (16518841, 3263230130,
  10), (16540621, 3264014067, 9), (16606012, 3267565415, 5)])]

theorem runH_43Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 14 33 10 30 6 16384 9 3 0 0 16482304 16654336 [(0, 9), (0, 10), (0,
  11), (0, 12), (0, 13), (0, 14)] [(14, 8), (13, 5)] runH_43Hard runH_43Cuts 0 1 = true := by decide +kernel

theorem runH_43Table : hardAll true 63 8388608 runH_43Hard = true := by decide +kernel

theorem runH_43Codes : codes true 63 8388608 runH_43Cuts = true := by decide +kernel

def runH_44Hard : List Nat := []

def runH_44Cuts : Marks := [([], [])]

theorem runH_44Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 13 33 10 30 6 16384 9 3 0 0 16654336 16752640 [(0, 11), (0, 12), (0,
  13)] [(13, 5), (12, 10), (11, 8)] runH_44Hard runH_44Cuts 0 1 = true := by decide +kernel

theorem runH_44Table : hardAll true 63 8388608 runH_44Hard = true := by decide +kernel

theorem runH_44Codes : codes true 63 8388608 runH_44Cuts = true := by decide +kernel

def runH_45Hard : List Nat := []

def runH_45Cuts : Marks := [([(22, .cols .cell .cell)], [(16768897, 3304851953, 13)])]

theorem runH_45Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 11 33 10 30 6 16384 9 3 0 0 16752640 16773888 [(0, 8), (0, 9), (0, 10),
  (0, 11)] [(11, 2), (10, 10), (9, 10), (8, 7)] runH_45Hard runH_45Cuts 0 1 = true := by decide +kernel

theorem runH_45Table : hardAll true 63 8388608 runH_45Hard = true := by decide +kernel

theorem runH_45Codes : codes true 63 8388608 runH_45Cuts = true := by decide +kernel

def runH_46Hard : List Nat := []

def runH_46Cuts : Marks := [([], [])]

theorem runH_46Sweep : Plane.slim ⟨100, 782, 282, 152, 10, 24, 922, byParts⟩ 6 8 33 10 30 6 16384 9 3 0 0 16773888 16776832 [(0, 5), (0, 6), (0, 7),
  (0, 8)] [(8, 3), (7, 10), (6, 10), (5, 8)] runH_46Hard runH_46Cuts 0 1 = true := by decide +kernel

theorem runH_46Table : hardAll true 63 8388608 runH_46Hard = true := by decide +kernel

theorem runH_46Codes : codes true 63 8388608 runH_46Cuts = true := by decide +kernel

end AsIf.Digamma
