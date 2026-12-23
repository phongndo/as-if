import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! Checked parts of the binades run9. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def run9_34Hard : List Nat := []

def run9_34Cuts : Marks := [([(2, .cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], [(5221658, 1082903326, 2)]),
  ([], []),
  ([(1, .cols (.cols .cell .cell) .cell)], []),
  ([], [(5860758, 1082750391, 2)]),
  ([], []),
  ([], [(6532890, 1081873616, 0)]),
  ([], []),
  ([(5, .cols (.cols .cell .cell) .cell)], []),
  ([], []),
  ([], []),
  ([], []),
  ([], [(7958379, 1081874474, 0)]),
  ([], [(8382644, 1085279065, 5)])]

theorem run9_34Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 9 33 10 7 8 246271 0 9 4 512 10239 12287 [(3, 4), (4, 4), (4, 5), (4,
  6), (4, 7), (4, 8), (4, 9)] [(9, 2), (8, 4)] run9_34Hard run9_34Cuts 16 32 = true := by decide +kernel

theorem run9_34Table : hardAll true 73 0 run9_34Hard = true := by decide +kernel

theorem run9_34Codes : codes true 73 0 run9_34Cuts = true := by decide +kernel

def run9_35Hard : List Nat := []

def run9_35Cuts : Marks := [([], []),
  ([], [(4632588, 1080127963, 5)]),
  ([(1, .cols .cell (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(4944330, 1077743537, 4)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(2, .cols (.cols (.cols .cell (.cols (.cols .cell .cell) .cell)) (.cols .cell .cell)) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(5861527, 1079780773, 5), (5944748, 1066344530, 0)]),
  ([], [(6091746, 1074333779, 2)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols .cell (.cols .cell .cell))], [(6648720, 1075136910, 2)]),
  ([], []),
  ([(2, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell .cell)))], []),
  ([], []),
  ([], []),
  ([], [(8172973, 1067534565, 0)])]

theorem run9_35Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 8 33 10 7 8 246271 0 9 4 512 12287 13823 [(4, 3), (4, 4), (4, 5), (4,
  6), (4, 7), (4, 8)] [(8, 6)] run9_35Hard run9_35Cuts 16 32 = true := by decide +kernel

theorem run9_35Table : hardAll true 73 0 run9_35Hard = true := by decide +kernel

theorem run9_35Codes : codes true 73 0 run9_35Cuts = true := by decide +kernel

def run9_36Hard : List Nat := []

def run9_36Cuts : Marks := [([(1, .cols (.cols .cell .cell) (.cols .cell (.cols (.cols .cell .cell) (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) (.rows
  (.cols .cell (.rows .cell .cell)) .cell)))))), (2, .cols .cell (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) .cell))],
  [(4273867, 1043836992, 0), (4372158, 1047096981, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols (.cols .cell (.rows .cell .cell)) .cell))) (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows
  .cell (.cols (.rows .cell .cell) .cell))))))), (2, .cols .cell (.cols .cell .cell))], [(4470523, 1025824674, 0), (4667112, 1039152560, 0), (4716121,
  1057942608, 1)]),
  ([(1, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell)))))], [(4797958, 1061955209,
  1), (4798052, 1057510913, 1)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell))))))], []),
  ([(2, .cols .cell (.cols .cell (.cols .cell .cell)))], [(5273303, 1046376362, 0), (5437038, 1057813009, 1), (5502647, 1051415272, 0)]),
  ([(1, .cols .cell (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)) .cell))], [(5535361, 1056988033, 0), (5617352,
  1049905610, 0)]),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols .cell .cell))))], [(5781200, 1049447127, 0), (5895829, 1055851875, 0)]),
  ([(1, .cols .cell .cell)], []),
  ([(1, .cols (.cols (.cols (.cols .cell (.cols .cell (.rows .cell .cell))) .cell) (.cols .cell .cell)) (.cols .cell .cell))], [(6436415, 1061260763,
  1)]),
  ([], [(6665854, 1058446894, 1), (6764107, 1061053438, 1), (6764275, 1047264440, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols .cell (.rows .cell .cell)))) .cell) .cell)], []),
  ([(1, .cols .cell (.cols .cell (.cols .cell (.cols (.cols .cell (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell) .cell))
  .cell))))], [(7124616, 1058449155, 0)]),
  ([(1, .cols .cell (.cols .cell .cell)), (2, .cols .cell .cell)], []),
  ([(1, .cols .cell (.cols (.cols .cell .cell) .cell)), (2, .cols .cell (.cols .cell .cell))], [(7747278, 1054017197, 0)]),
  ([(1, .cols .cell (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell)], [(8189502, 1063182514, 1), (8238806, 1054171011, 0)])]

theorem run9_36Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 13823 14079 [(1, 0), (2, 0), (2, 1), (3,
  1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7)] [(7, 2)] run9_36Hard run9_36Cuts 16 32 = true := by decide +kernel

theorem run9_36Table : hardAll true 73 0 run9_36Hard = true := by decide +kernel

theorem run9_36Codes : codes true 73 0 run9_36Cuts = true := by decide +kernel

def run9_37Hard : List Nat := []

def run9_37Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .gone .cell) .cell)
  (.rows .cell (.rows .cell .cell))) (.cols .cell (.rows (.rows .cell .cell) .cell)))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols
  .cell (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell .cell))) (.rows .cell (.cols .cell
  .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell)
  (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell
  .cell)) .cell)) (.rows .cell (.cols .cell .cell)))) (.cols (.cols .cell .cell) (.cols (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) .cell))
  .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols .cell .cell))], [(4208385, 3097712827, 0), (4241154, 3125589946, 0), (4306706,
  3175594997, 0), (4306721, 3184212443, 0), (4339460, 968702543, 0), (4355843, 1000488156, 0), (4388613, 980245030, 0), (4421382, 958570566, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell))
  (.cols (.rows (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .gone .cell))) (.cols .cell (.rows .cell .cell))) (.rows
  (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.rows .cell .cell)
  (.rows (.rows .cell .cell) .cell)) (.cols .cell .cell)))) (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell
  (.rows .gone .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows .cell (.cols (.rows .cell .cell)
  .cell)))))) (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols .cell (.rows .cell (.cols .cell .cell)))) (.rows .cell
  (.cols .cell (.rows .cell (.cols .cell (.rows .cell .cell)))))) (.cols .cell .cell))) (.cols (.cols (.cols (.rows .cell (.cols .cell .cell)) .cell)
  .cell) .cell)) (.cols (.cols .cell .cell) .cell))], [(4486918, 1001140349, 0), (4503304, 3101075642, 0), (4634379, 943393209, 0), (4667148,
  3125404942, 0), (4699958, 3188708596, 0)])]

theorem run9_37Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_37Hard run9_37Cuts 16 18 = true := by decide +kernel

theorem run9_37Table : hardAll true 73 0 run9_37Hard = true := by decide +kernel

theorem run9_37Codes : codes true 73 0 run9_37Cuts = true := by decide +kernel

def run9_38Hard : List Nat := []

def run9_38Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell)) (.cols (.rows .cell .cell) (.rows (.cols
  (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .gone .cell))) (.cols .cell
  (.rows .cell .cell)))) (.cols .cell (.rows .cell .cell))))) (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .cell)
  (.rows .cell .cell)) (.rows .cell .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell)
  (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell) (.rows (.cols (.rows .cell (.rows .gone .cell)) .cell) (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) (.rows .cell .cell)))))) (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows .cell (.cols (.rows .cell (.rows
  .cell .cell)) .cell)) (.rows .cell (.cols .cell (.rows .cell .cell)))))) (.cols (.rows .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)) (.rows
  (.cols .cell .cell) .cell)))) (.cols (.cols (.cols .cell .cell) .cell) .cell)) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(4765454,
  948590624, 0), (4814607, 972071876, 0), (4896529, 3088604217, 0), (4945681, 997162444, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows .cell .cell))) (.cols (.cols (.rows (.cols (.rows
  (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell)) (.cols .cell (.rows .cell .cell))) (.rows
  (.cols (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell .cell) (.rows (.rows
  .cell .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell .cell)))) (.cols (.rows .cell
  .cell) (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols (.rows .cell .cell) .cell))))) (.cols (.rows (.cols
  (.rows .cell (.cols .cell (.rows .cell .cell))) .cell) (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows .cell .cell)
  (.rows (.rows .cell .cell) (.rows .cell .cell)))) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols
  .cell .cell))))) (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols .cell .cell) .cell))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell)
  .cell))], [(4994825, 1024141295, 0), (5011219, 989110431, 0), (5027621, 3177966877, 0), (5076749, 1021006554, 0), (5076757, 943097975, 0), (5109528,
  3153652001, 0), (5142297, 3154892091, 0), (5191447, 988624880, 0), (5207836, 3160553966, 0)])]

theorem run9_38Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_38Hard run9_38Cuts 18 20 = true := by decide +kernel

theorem run9_38Table : hardAll true 73 0 run9_38Hard = true := by decide +kernel

theorem run9_38Codes : codes true 73 0 run9_38Cuts = true := by decide +kernel

def run9_39Hard : List Nat := []

def run9_39Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols (.cols (.rows .cell .cell) (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows (.cols .cell (.rows
  .cell .cell)) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.rows .gone .cell) .cell) (.rows .cell (.rows .cell .cell))) (.cols .cell
  (.rows (.rows .cell .cell) .cell)))) (.cols .cell (.rows (.cols .cell .cell) .cell))) (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell
  (.rows .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell)
  (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell
  .cell))))))))) (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell (.rows .cell .cell))) (.rows .cell .cell))) .cell)
  .cell) (.cols .cell .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell))], [(5256983, 1004074729, 0), (5256985, 3100686601, 0), (5322513,
  1023478865, 0), (5338913, 3165450719, 0), (5371673, 1007118950, 0), (5437204, 1022628994, 0)]),
  ([(1, .cols (.cols (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell .cell) .cell)) (.cols .cell (.cols (.rows (.cols (.rows (.cols
  .cell .cell) .cell) .cell) .cell) (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell (.rows .cell (.rows .cell .cell)))) (.rows
  (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell))))) (.cols
  (.cols (.cols (.rows (.cols (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.rows .gone
  .cell) .cell))) (.rows (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell))) (.cols (.rows .cell .cell) (.rows (.cols (.rows (.rows
  .cell .cell) .cell) (.rows .cell (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))))) (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell
  .cell) (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell)))) (.rows .cell (.cols .cell .cell))))) (.cols (.rows
  (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell) .cell) (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.rows
  .cell (.cols .cell (.rows .cell .cell))))) (.cols (.cols (.rows .cell .cell) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell
  .cell)))], [(5584672, 920017406, 0), (5633825, 956968617, 0), (5650210, 3137918295, 0), (5666586, 1020641956, 0)])]

theorem run9_39Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_39Hard run9_39Cuts 20 22 = true := by decide +kernel

theorem run9_39Table : hardAll true 73 0 run9_39Hard = true := by decide +kernel

theorem run9_39Codes : codes true 73 0 run9_39Cuts = true := by decide +kernel

def run9_40Hard : List Nat := []

def run9_40Cuts : Marks := [([(1, .cols (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) .cell) .cell) .cell) (.cols (.cols .cell (.rows .cell
  .cell)) (.cols (.rows .cell .cell) (.rows .cell .cell)))) (.cols (.cols (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows
  (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) .cell) (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows
  .cell .cell) .cell) (.rows .cell (.rows .cell .cell))))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell (.rows .cell
  .cell)) .cell)))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell
  .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows .cell (.rows .cell
  .cell)) .cell)))) (.rows .cell (.cols (.rows .cell (.cols .cell .cell)) (.rows (.cols .cell .cell) .cell))))) (.cols (.cols (.rows .cell (.cols
  (.rows (.cols .cell (.rows .cell .cell)) .cell) .cell)) .cell) (.cols .cell .cell)))) (.cols (.cols (.cols .cell .cell) (.cols (.cols .cell .cell)
  .cell)) (.cols (.cols .cell (.cols .cell (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell))) (.cols (.cols (.rows .cell (.cols .cell
  (.rows .cell .cell))) .cell) .cell))))], [(5814053, 3123662207, 0), (5830428, 1023243325, 0), (5863206, 3122719819, 0), (5863223, 3178292379, 0),
  (5879590, 973871106, 0), (5928725, 1031492069, 0), (5945213, 3197793937, 0), (5961512, 3121590848, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows (.cols .cell (.rows (.cols .cell .cell) .cell)) .cell) (.rows .cell (.cols .cell (.rows
  .cell .cell)))))) (.cols (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell)
  .cell) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols
  .cell (.rows .cell .cell)))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols (.rows (.rows .cell
  .cell) .cell) (.rows .cell .cell))) (.rows .cell .cell)) (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell) (.rows
  (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell)))))))) (.cols (.cols
  (.rows (.cols .cell .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell)) .cell)) (.rows (.cols .cell .cell) .cell)) (.cols
  .cell .cell)))) (.cols (.cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell)) (.cols (.cols .cell .cell) .cell)))], [(6059797, 1032867874,
  0), (6141740, 3135309852, 0), (6223661, 972942428, 0), (6272805, 1023331239, 0)])]

theorem run9_40Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 4 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4)] [(7, 1)] run9_40Hard run9_40Cuts 22 24 = true := by decide +kernel

theorem run9_40Table : hardAll true 73 0 run9_40Hard = true := by decide +kernel

theorem run9_40Codes : codes true 73 0 run9_40Cuts = true := by decide +kernel

def run9_41Hard : List Nat := []

def run9_41Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) (.cols (.rows (.cols (.rows .cell .cell) .cell) .cell) (.rows (.cols (.rows
  (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))) .cell))) (.cols (.cols (.rows
  (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell))) (.rows
  (.cols .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))))) (.cols (.rows (.cols .cell .cell) (.cols .cell
  (.rows .cell .cell))) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .gone .cell))) (.cols (.rows .cell .cell) (.rows .cell
  .cell))))) (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .gone)
  (.rows .cell .cell)) .cell)) .cell))) (.cols (.rows (.cols .cell .cell) (.cols .cell (.rows (.cols .cell .cell) .cell))) (.rows (.cols .cell .cell)
  .cell))))) (.cols (.cols (.cols (.cols .cell .cell) .cell) .cell) (.cols .cell .cell)))], [(6469426, 935323787, 0), (6518579, 3102270091, 0),
  (6551321, 1035552760, 0)]),
  ([(1, .cols (.cols (.cols .cell (.cols (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) (.rows (.cols .cell .cell) .cell)) (.cols .cell (.rows
  .cell .cell)))) (.cols (.cols .cell (.cols .cell (.rows .cell (.cols (.rows .cell .cell) .cell)))) (.cols (.cols (.rows (.cols (.rows .cell .cell)
  (.rows (.cols .cell (.rows .cell (.rows .cell .cell))) .cell)) (.cols .cell .cell)) (.rows (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows
  .cell .cell) .cell)) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) .cell))) (.rows (.cols (.rows .cell .cell) .cell) (.cols
  (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell))))) (.cols (.rows .cell (.cols .cell (.rows .cell (.rows .cell .cell)))) (.rows
  (.cols .cell (.rows (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell)))))) (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols .cell
  .cell)) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows .cell .cell) (.rows (.rows
  .cell .gone) (.rows .cell .cell)))) (.rows .cell (.cols .cell .cell)))) (.rows (.cols .cell .cell) (.cols .cell .cell)))))) (.cols (.cols (.cols
  (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell)) .cell) (.cols .cell (.cols .cell (.rows (.cols .cell
  .cell) .cell)))) (.cols .cell .cell)))], [(6616885, 3118215590, 0), (6666010, 1036127022, 0), (6715191, 3125629917, 0), (6731572, 1009658615, 0),
  (6780728, 952575451, 0), (6780750, 3181164144, 0), (6813497, 3130873111, 0)])]

theorem run9_41Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_41Hard run9_41Cuts 24 26 = true := by decide +kernel

theorem run9_41Table : hardAll true 73 0 run9_41Hard = true := by decide +kernel

theorem run9_41Codes : codes true 73 0 run9_41Cuts = true := by decide +kernel

def run9_42Hard : List Nat := []

def run9_42Cuts : Marks := [([(1, .cols (.cols .cell (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols (.cols .cell (.rows (.cols .cell .cell) .cell)) (.cols (.rows
  (.cols (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows .cell .cell)
  .cell)) (.cols .cell (.rows (.rows .cell .cell) (.rows .cell .cell))))) (.cols .cell (.rows .cell .cell))) (.rows (.cols (.rows (.cols .cell (.rows
  .cell .cell)) (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.rows (.cols .cell (.rows .cell .cell)) (.cols .cell .cell))) (.cols (.rows (.cols
  (.rows .cell .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols .cell .cell) (.cols (.rows
  (.rows .cell .gone) (.rows .cell .cell)) .cell)))))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols
  (.rows .cell (.cols .cell .cell)) .cell)) .cell) (.cols .cell .cell)) (.cols .cell .cell)) (.cols .cell (.cols .cell (.cols .cell .cell)))))],
  [(6829881, 3103901457, 0), (6862651, 3147833384, 0), (6928185, 1003409628, 0), (6977300, 1040881941, 0), (7042877, 3096537398, 0), (7059245,
  1030070735, 0)]),
  ([(1, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols (.cols (.cols (.rows .cell .cell) .cell) .cell) (.cols (.cols (.rows .cell .cell) .cell)
  (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.cols .cell .cell) .cell) (.rows (.cols (.rows .cell .cell) (.rows
  (.rows .cell .cell) .cell)) (.cols .cell (.rows .cell .cell)))) (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell) (.rows .cell
  .cell))))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows (.cols .cell .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell
  .gone)))) (.rows .cell (.cols .cell .cell))) (.cols (.rows (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)) (.cols (.rows (.rows .cell
  .cell) .cell) .cell)) (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows .cell .cell) (.rows .cell (.rows .cell .cell)))))) (.rows
  (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell (.cols .cell .cell)) (.rows .cell (.cols .cell .cell))))) (.cols (.rows .cell (.cols .cell
  .cell)) .cell)) (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols .cell .cell)))], [(7124798, 988162749, 0), (7190318, 1031419361, 0),
  (7206720, 950303664, 0), (7223072, 1038283822, 0), (7223093, 1025534356, 0), (7288687, 3190102341, 0), (7305013, 1026938511, 0), (7321410,
  971712396, 0)])]

theorem run9_42Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_42Hard run9_42Cuts 26 28 = true := by decide +kernel

theorem run9_42Table : hardAll true 73 0 run9_42Hard = true := by decide +kernel

theorem run9_42Codes : codes true 73 0 run9_42Cuts = true := by decide +kernel

def run9_43Hard : List Nat := []

def run9_43Cuts : Marks := [([(1, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows .cell .cell) .cell))) (.cols .cell (.cols (.cols (.rows (.cols (.rows .cell .cell) .cell)
  .cell) .cell) (.cols .cell (.rows (.cols .cell (.rows .cell .cell)) .cell))))) (.cols (.cols (.cols (.cols (.rows (.cols (.rows .cell .cell) (.rows
  (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell .cell)) (.cols .cell (.rows .cell .cell)))) (.cols .cell .cell)) (.rows (.cols (.rows (.cols
  (.rows (.rows .cell .gone) (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows .cell .cell) (.rows (.rows .cell .cell) .cell)))
  (.rows (.cols .cell .cell) (.cols .cell .cell))) (.cols (.rows (.cols .cell (.rows .cell .cell)) .cell) (.rows (.cols (.rows (.rows .cell .cell)
  .cell) (.rows .cell (.rows .cell .gone))) (.cols .cell (.rows (.rows .cell .cell) .cell)))))) (.cols (.rows (.cols .cell .cell) (.cols (.rows (.cols
  .cell .cell) (.cols (.rows .cell (.rows .cell .cell)) .cell)) (.rows .cell (.cols .cell .cell)))) (.rows (.cols (.rows .cell (.cols .cell .cell))
  .cell) (.cols (.rows (.cols .cell .cell) .cell) .cell)))) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows (.cols (.rows .cell (.cols .cell
  .cell)) .cell) .cell) .cell))) (.cols (.cols (.cols .cell .cell) .cell) .cell)))], [(7370563, 951860697, 0), (7403338, 3166079624, 0), (7419708,
  1021401109, 0), (7419716, 3113461994, 0), (7485253, 968894739, 0), (7485258, 3163303265, 0), (7534406, 3087738666, 0), (7583559, 3119086092, 0),
  (7599942, 998600453, 0)]),
  ([(1, .cols (.cols .cell (.cols .cell (.cols .cell (.cols (.rows (.cols .cell .cell) .cell) .cell)))) (.cols (.cols (.cols (.cols (.rows (.cols .cell
  .cell) .cell) (.rows (.cols (.rows .cell .cell) (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell))) (.cols (.rows (.cols (.rows (.cols (.rows
  (.rows .cell .cell) .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))) (.rows (.cols .cell .cell) (.cols
  (.rows .cell (.rows .cell .cell)) .cell))) (.cols (.rows (.cols .cell (.rows .cell (.rows .cell .cell))) .cell) (.rows (.cols (.rows .cell .cell)
  (.rows (.rows .cell .cell) (.rows .cell .cell))) (.cols .cell (.rows .cell .cell))))) (.rows (.cols (.rows (.cols .cell .cell) .cell) .cell) (.cols
  (.rows (.cols (.rows .cell (.rows .cell .cell)) .cell) (.cols (.rows (.rows .cell .cell) .cell) (.rows .cell (.rows .cell .cell)))) (.rows .cell
  (.cols .cell (.rows .cell .cell))))))) (.cols (.cols (.rows .cell (.cols .cell (.rows .cell (.cols .cell .cell)))) .cell) (.cols .cell .cell)))
  (.cols (.cols .cell .cell) (.cols (.cols .cell .cell) .cell))))], [(7698248, 995255099, 0), (7731067, 3191161999, 0), (7747402, 3124896171, 0),
  (7812947, 3169329286, 0)])]

theorem run9_43Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 5 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5)] [(7, 1)] run9_43Hard run9_43Cuts 28 30 = true := by decide +kernel

theorem run9_43Table : hardAll true 73 0 run9_43Hard = true := by decide +kernel

theorem run9_43Codes : codes true 73 0 run9_43Cuts = true := by decide +kernel

def run9_44Hard : List Nat := []

def run9_44Cuts : Marks := [([(1, .cols .cell (.cols (.cols (.cols (.cols .cell (.rows .cell (.cols (.rows .cell .cell) (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols
  .cell (.rows (.cols .cell .cell) (.cols (.rows .cell .cell) .cell))) .cell) (.rows (.cols (.rows (.cols .cell (.rows (.rows .cell .cell) .cell))
  .cell) (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows .cell .cell))) (.cols (.rows (.rows .cell .cell) .cell) (.rows (.rows
  .cell .cell) (.rows .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.rows .cell .cell) (.rows .cell .cell))) .cell)))))
  (.cols (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows .cell (.rows .cell .cell)) (.rows .cell (.rows
  .cell .cell))) (.cols (.rows .cell .cell) (.rows .cell (.rows .cell .cell)))) (.rows .cell (.cols .cell .cell)))) (.rows .cell (.cols (.rows .cell
  (.cols .cell (.rows .cell .cell))) .cell))) (.cols (.rows (.cols (.rows .cell (.cols .cell .cell)) .cell) .cell) (.rows .cell (.cols .cell
  .cell))))) (.cols (.cols .cell .cell) .cell)))], [(7894862, 3149545209, 0), (7911245, 3130572172, 0), (7927632, 3157227721, 0), (7976780,
  1003504285, 0), (8025938, 3158348218, 0), (8042317, 1004544136, 0), (8075118, 3185482590, 0), (8124236, 1014695166, 0)]),
  ([(1, .cols (.cols .cell (.cols (.cols .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.cols (.cols (.cols (.cols .cell (.rows (.cols .cell (.rows
  .cell .cell)) .cell)) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows .cell .cell)) .cell))) (.cols (.cols (.rows (.cols (.rows (.cols .cell
  (.rows .cell .cell)) (.cols (.rows .cell .cell) .cell)) (.rows (.cols (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell) (.cols (.rows .cell
  .cell) (.rows (.rows .cell .cell) (.rows .cell .cell))))) (.cols (.rows .cell .cell) (.rows (.cols .cell (.rows (.rows .cell .cell) .cell)) .cell)))
  (.rows (.cols (.rows (.cols (.rows .cell .cell) .cell) (.cols .cell .cell)) .cell) (.cols (.rows (.cols (.rows (.rows .cell .cell) .cell) .cell)
  (.cols (.rows .cell .cell) (.rows (.rows .gone .cell) (.rows .cell .cell)))) (.rows .cell (.cols .cell .cell))))) (.cols (.rows (.cols .cell .cell)
  (.cols (.rows .cell (.cols (.rows .cell .cell) .cell)) .cell)) (.rows (.cols .cell .cell) (.cols (.rows .cell (.cols .cell (.rows .cell .cell)))
  .cell))))) (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell .cell))))], [(8157008, 995397146, 0), (8238926, 1014581689, 0), (8288081,
  1006193553, 0), (8320851, 992275665, 0), (8320852, 3129277394, 0), (8337236, 3088246164, 0)])]

theorem run9_44Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 6 33 10 7 8 246271 0 9 4 512 14079 14207 [(0, 0), (1, 0), (2, 0), (2,
  1), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6)] [(7, 1)] run9_44Hard run9_44Cuts 30 32 = true := by decide +kernel

theorem run9_44Table : hardAll true 73 0 run9_44Hard = true := by decide +kernel

theorem run9_44Codes : codes true 73 0 run9_44Cuts = true := by decide +kernel

def run9_45Hard : List Nat := []

def run9_45Cuts : Marks := [([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols .cell .cell)) .cell), (3, .cols (.cols (.cols .cell (.cols .cell (.cols (.rows .cell (.cols
  .cell .cell)) .cell))) .cell) .cell)], [(4388759, 3204662499, 2)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell (.cols (.cols (.cols .cell .cell) .cell) .cell)) .cell), (3, .cols .cell (.cols .cell .cell))], []),
  ([(3, .cols (.cols .cell .cell) .cell)], []),
  ([(1, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell)], [(5060546, 3206555036, 2), (5142400, 3200095581, 2)]),
  ([(2, .cols .cell (.cols (.cols .cell .cell) .cell)), (3, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(3, .cols (.cols (.cols .cell .cell) .cell) .cell)], []),
  ([(2, .cols .cell .cell), (3, .cols .cell .cell)], [(5863423, 3209673351, 1), (5977990, 3198826542, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) .cell)], [(6223764, 3200000443, 2)]),
  ([(1, .cols .cell .cell), (2, .cols (.cols .cell .cell) .cell), (3, .cols (.cols (.cols (.cols .cell .cell) .cell) (.cols .cell (.cols .cell (.cols
  .cell (.rows (.cols .cell .cell) .cell))))) .cell)], []),
  ([(2, .cols .cell (.cols .cell .cell)), (3, .cols (.cols (.cols (.cols (.cols (.rows (.cols .cell .cell) (.cols .cell .cell)) .cell) .cell) .cell)
  .cell) (.cols .cell .cell))], [(6813571, 3196559971, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols .cell .cell) (.cols .cell .cell))], []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell), (3, .cols (.cols .cell (.cols .cell .cell)) (.cols .cell .cell))],
  [(7321557, 3205199347, 2)]),
  ([(2, .cols .cell .cell), (3, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) (.cols (.cols (.cols .cell .cell) (.cols .cell .cell)) .cell))],
  []),
  ([(1, .cols (.cols .cell .cell) .cell), (2, .cols (.cols .cell .cell) .cell), (3, .cols (.cols (.cols .cell (.cols .cell (.cols .cell .cell))) .cell)
  (.cols .cell (.cols (.cols .cell .cell) .cell)))], []),
  ([(2, .cols .cell .cell), (3, .cols (.cols (.cols .cell .cell) .cell) .cell)], [(7895272, 3219147338, 0), (8009615, 3194957680, 2)]),
  ([(2, .cols (.cols .cell .cell) .cell), (3, .cols (.cols (.cols (.cols .cell .cell) .cell) .cell) .cell)], [])]

theorem run9_45Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 14207 14591 [(3, 1), (3, 2), (4, 2), (4,
  3), (4, 4), (4, 5), (4, 6), (4, 7)] [(7, 3)] run9_45Hard run9_45Cuts 16 32 = true := by decide +kernel

theorem run9_45Table : hardAll true 73 0 run9_45Hard = true := by decide +kernel

theorem run9_45Codes : codes true 73 0 run9_45Cuts = true := by decide +kernel

def run9_46Hard : List Nat := [5634636]

def run9_46Cuts : Marks := [([(10, .cols .cell (.cols (.cols .cell .cell) .cell))], []),
  ([(9, .cols .cell .cell)], [(4618655, 3225526371, 10)]),
  ([(11, .cols .cell .cell)], []),
  ([(11, .cols .cell .cell)], []),
  ([], []),
  ([(12, .cols (.cols .cell .cell) .cell)], []),
  ([], [(5782156, 3231064301, 8), (5978398, 3221917710, 11)]),
  ([(6, .cols .cell (.cols .cell .cell)), (11, .cols .cell .cell)], []),
  ([], [(6371960, 3230622643, 9)]),
  ([(10, .cols (.cols .cell (.cols .cell .cell)) .cell)], [(6634519, 3239412554, 3)]),
  ([], [(6945314, 3228619156, 9)]),
  ([(4, .cols .cell .cell)], []),
  ([(5, .cols (.cols (.cols .cell (.cols .cell .cell)) .cell) .cell)], []),
  ([], []),
  ([(10, .cols .cell (.cols .cell (.cols .cell .cell))), (11, .cols .cell .cell)], [(7896308, 3244237604, 0)]),
  ([], [(8157571, 3223784144, 10)])]

theorem run9_46Sweep : Plane.slim ⟨100, 442, 282, 152, 10, 14, 582, byParts⟩ 8 7 33 10 7 8 246271 0 9 4 512 14591 15615 [(4, 2), (4, 3), (4, 4), (4,
  5), (4, 6), (4, 7)] [(7, 4), (6, 8)] run9_46Hard run9_46Cuts 16 32 = true := by decide +kernel

theorem run9_46Table : hardAll true 73 0 run9_46Hard = true := by decide +kernel

theorem run9_46Codes : codes true 73 0 run9_46Cuts = true := by decide +kernel

end AsIf.Digamma
