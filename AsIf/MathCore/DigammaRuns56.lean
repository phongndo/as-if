import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run0. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run0_32Hard : List Nat := []

def run0_32Cuts : Marks := [([], [(6186703, 3221606586, 15), (6425848, 3223947572, 0)])]

theorem run0_32Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 6176767 6438911 [(0, 14)] [(14, 16)]
  run0_32Hard run0_32Cuts 0 1 = true := by decide +kernel

theorem run0_32Table : hardAll true 64 0 run0_32Hard = true := by decide +kernel

theorem run0_32Codes : codes true 64 0 run0_32Cuts = true := by decide +kernel

def run0_33Hard : List Nat := []

def run0_33Cuts : Marks := [([], [(6472390, 3224458234, 13), (6535791, 3225188378, 10), (6569736, 3225596989, 8)])]

theorem run0_33Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 6438911 6701055 [(0, 14)] [(14, 16)]
  run0_33Hard run0_33Cuts 0 1 = true := by decide +kernel

theorem run0_33Table : hardAll true 64 0 run0_33Hard = true := by decide +kernel

theorem run0_33Codes : codes true 64 0 run0_33Cuts = true := by decide +kernel

def run0_34Hard : List Nat := []

def run0_34Cuts : Marks := [([(2, .cols .cell .cell), (3, .cols (.cols .cell (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) .cell)) (.cols (.cols .cell .cell) .cell))],
  [(6823246, 3229128273, 4), (6840436, 3229404492, 3)])]

theorem run0_34Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 6701055 6897663 [(0, 8), (0, 9), (0, 10),
  (0, 11), (0, 12), (0, 13), (0, 14)] [(14, 12)] run0_34Hard run0_34Cuts 0 1 = true := by decide +kernel

theorem run0_34Table : hardAll true 64 0 run0_34Hard = true := by decide +kernel

theorem run0_34Codes : codes true 64 0 run0_34Cuts = true := by decide +kernel

def run0_35Hard : List Nat := []

def run0_35Cuts : Marks := [([], [(7041914, 3231363940, 7)])]

theorem run0_35Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 6897663 7159807 [(0, 14)] [(14, 16)]
  run0_35Hard run0_35Cuts 0 1 = true := by decide +kernel

theorem run0_35Table : hardAll true 64 0 run0_35Hard = true := by decide +kernel

theorem run0_35Codes : codes true 64 0 run0_35Cuts = true := by decide +kernel

def run0_36Hard : List Nat := []

def run0_36Cuts : Marks := [([], [(7240789, 3233777457, 11), (7263214, 3234099655, 9), (7305748, 3234745456, 7), (7308169, 3234783665, 6)])]

theorem run0_36Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 7159807 7421951 [(0, 14)] [(14, 16)]
  run0_36Hard run0_36Cuts 0 1 = true := by decide +kernel

theorem run0_36Table : hardAll true 64 0 run0_36Hard = true := by decide +kernel

theorem run0_36Codes : codes true 64 0 run0_36Cuts = true := by decide +kernel

def run0_37Hard : List Nat := []

def run0_37Cuts : Marks := [([], [(7645636, 3240215738, 2)])]

theorem run0_37Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 7421951 7684095 [(0, 14)] [(14, 16)]
  run0_37Hard run0_37Cuts 0 1 = true := by decide +kernel

theorem run0_37Table : hardAll true 64 0 run0_37Hard = true := by decide +kernel

theorem run0_37Codes : codes true 64 0 run0_37Cuts = true := by decide +kernel

def run0_38Hard : List Nat := []

def run0_38Cuts : Marks := [([], [(7718172, 3241523182, 13), (7748352, 3242152649, 12), (7869862, 3245414983, 4)])]

theorem run0_38Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 7684095 7946239 [(0, 14)] [(14, 16)]
  run0_38Hard run0_38Cuts 0 1 = true := by decide +kernel

theorem run0_38Table : hardAll true 64 0 run0_38Hard = true := by decide +kernel

theorem run0_38Codes : codes true 64 0 run0_38Cuts = true := by decide +kernel

def run0_39Hard : List Nat := []

def run0_39Cuts : Marks := [([(4, .cols .cell (.cols .cell .cell))], [(7997342, 3248688617, 11), (8015090, 3249225940, 10), (8036436, 3249943500, 9), (8080298, 3251728112, 6),
  (8086599, 3252026874, 6), (8186335, 3257002659, 0)])]

theorem run0_39Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 7946239 8191999 [(0, 12), (0, 13), (0, 14)]
  [(14, 15)] run0_39Hard run0_39Cuts 0 1 = true := by decide +kernel

theorem run0_39Table : hardAll true 64 0 run0_39Hard = true := by decide +kernel

theorem run0_39Codes : codes true 64 0 run0_39Cuts = true := by decide +kernel

def run0_40Hard : List Nat := []

def run0_40Cuts : Marks := [([(8, .cols (.cols .cell .cell) .cell)], [(8228738, 3259890005, 19), (8238978, 3260832267, 18), (8309602, 3268572192, 9), (8311962, 3269000810, 8)])]

theorem run0_40Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 14 33 10 22 5 16384 9 3 0 1 8191999 8347647 [(0, 10), (0, 11), (0, 12),
  (0, 13), (0, 14)] [(14, 2), (13, 10), (12, 10)] run0_40Hard run0_40Cuts 0 1 = true := by decide +kernel

theorem run0_40Table : hardAll true 64 0 run0_40Hard = true := by decide +kernel

theorem run0_40Codes : codes true 64 0 run0_40Cuts = true := by decide +kernel

def run0_41Hard : List Nat := []

def run0_41Cuts : Marks := [([], [])]

theorem run0_41Sweep : Plane.slim ⟨100, 748, 282, 152, 10, 23, 888, byParts⟩ 5 11 33 10 22 5 16384 9 3 0 1 8347647 8384767 [(0, 8), (0, 9), (0, 10),
  (0, 11)] [(11, 10), (10, 10), (9, 10), (8, 5)] run0_41Hard run0_41Cuts 0 1 = true := by decide +kernel

theorem run0_41Table : hardAll true 64 0 run0_41Hard = true := by decide +kernel

theorem run0_41Codes : codes true 64 0 run0_41Cuts = true := by decide +kernel

end AsIf.Digamma
