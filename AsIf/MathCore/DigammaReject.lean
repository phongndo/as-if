import AsIf.MathCore.DigammaPoint
import AsIf.MathCore.DigammaSlim
import AsIf.MathCore.DigammaTiny

/-! The checks behind `digammaf` reject wrong facts. Each case is a real computation with one thing changed. -/

namespace AsIf.Digamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def leftHard : List Nat := []

def leftCuts : Marks := [([], [(19675, 1266640549, 30), (70378, 1266540222, 27), (108681, 1266465225, 25), (132150, 1266419607, 23), (214133, 1266262202, 18), (241881,
  1266209604, 17), (339538, 1266027149, 11)])]

theorem left_accepted : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] leftHard leftCuts 0 1 = true :=
  by decide +kernel

/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] leftHard (leftCuts.map fun ex =>
  (ex.1, [])) 0 1 = false := by decide +kernel

/-- A neighbour of the listed result. -/
theorem needs_word : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] leftHard (leftCuts.map fun ex => (ex.1,
  ex.2.map fun h => (h.1, h.2.1+1, h.2.2))) 0 1 = false := by decide +kernel

/-- A thousand times the error of the code. -/
theorem needs_margin : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, byValue 130000⟩ .left 14 5 8 3 40 19 14 14 [(0, 14)] leftHard leftCuts 0 1 = false
  := by decide +kernel

/-- The other side of 0. -/
theorem needs_side : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .low 14 5 8 3 40 19 14 14 [(0, 14)] leftHard leftCuts 0 1 = false :=
  by decide +kernel

/-- The next binade. -/
theorem needs_binade : Plane.sweep ⟨90, 252, 142, 82, 5, 23, 378, nearZero⟩ .left 14 5 8 3 41 19 14 14 [(0, 14)] leftHard leftCuts 0 1 = false :=
  by decide +kernel

def runHard : List Nat := []

def runCuts : Marks := [([(50, .cols (.cols .cell .cell) .cell), (51, .cols (.cols (.cols .cell .cell) (.cols (.cols .cell (.rows .cell .cell)) (.cols (.rows .cell (.rows
  (.rows (.rows .cell (.rows .cell .cell)) .cell) (.rows .cell (.rows (.rows .cell .cell) .cell)))) (.rows .cell .cell)))) (.cols (.cols .cell .cell)
  (.cols .cell .cell))), (52, .cols .cell (.cols .cell (.cols .cell (.cols .cell (.rows .cell (.rows .cell .cell)))))), (53, .cols .cell .cell)],
  [(75760, 3270462331, 15), (77589, 3152347647, 50), (130837, 3124538479, 50)])]

theorem run_accepted : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1 2048 [(1, 0), (2, 0), (3, 0), (4, 0),
  (5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] [(0, 16), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 14), (5, 9), (4, 9), (3, 9),
  (2, 9), (1, 10), (0, 17)] runHard runCuts 0 1 = true := by decide +kernel

theorem run_needs_listed : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1 2048 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] [(0, 16), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 14), (5, 9), (4, 9), (3,
  9), (2, 9), (1, 10), (0, 17)] runHard (runCuts.map fun ex => (ex.1, [])) 0 1 = false := by decide +kernel

theorem run_needs_word : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1 2048 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] [(0, 16), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 14), (5, 9), (4, 9), (3,
  9), (2, 9), (1, 10), (0, 17)] runHard (runCuts.map fun ex => (ex.1, ex.2.map fun h => (h.1, h.2.1+1, h.2.2))) 0 1 = false := by decide +kernel

/-- The integers start at 4096. -/
theorem run_needs_integer : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4097 1 2048 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] [(0, 16), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 14), (5, 9), (4, 9), (3,
  9), (2, 9), (1, 10), (0, 17)] runHard runCuts 0 1 = false := by decide +kernel

/-- The last fractions are not covered. -/
theorem run_needs_blocks : Plane.slim ⟨100, 340, 234, 128, 10, 11, 480, byParts⟩ 7 6 33 10 6 7 129087 0 12 6 4096 1 2048 [(1, 0), (2, 0), (3, 0), (4,
  0), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] [(0, 16), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 14), (5, 9), (4, 9), (3,
  9), (2, 9), (1, 10)] runHard runCuts 0 1 = false := by decide +kernel

/-- Without the table some results are wrong, on both sides of 0: the code runs, and its result is not between the midpoints around the
exact value. -/
theorem table_needed : (withLog 110 fun L =>
    ([0x3e4f2685#32, 0x43771e46#32, 0x4516dc6a#32, 0x46424dbd#32, 0x4d54cbc0#32].all fun x => isHard x && posK x fun p => Bool.not (posTest 110 L x p)) &&
    [0xbd85a51f#32, 0xbfba92bd#32, 0xc027160d#32, 0xc1c6e6e9#32, 0xc25b277f#32].all fun x => isHard x && leftK x fun p => Bool.not (negTest 110 L x p)) = true := by
  decide +kernel

/-- Below `2^-26` as well. -/
theorem table_needed_tiny : ([0x2914f105#32, 0x2f85faf4#32, 0xa7384a93#32, 0xb0c67ca9#32].all fun x => isHard x && Bool.not (tinyOk x)) = true := by
  decide +kernel

end AsIf.Digamma
