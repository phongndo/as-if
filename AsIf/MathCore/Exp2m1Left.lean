import AsIf.MathCore.Exp2m1Lines
import AsIf.MathCore.Exp2m1Link

/-! The inputs that the lines of `exp2m1f` leave: each is computed on its own. -/

namespace AsIf.Exp2m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem left_0 : keysOk checkNear hardWords fast ((left.drop 0).take 45) = true := by decide +kernel
theorem left_1 : keysOk checkNear hardWords fast ((left.drop 45).take 45) = true := by decide +kernel
theorem left_2 : keysOk checkNear hardWords fast ((left.drop 90).take 45) = true := by decide +kernel
theorem left_3 : keysOk checkNear hardWords fast ((left.drop 135).take 45) = true := by decide +kernel
theorem left_4 : keysOk checkNear hardWords fast ((left.drop 180).take 45) = true := by decide +kernel
theorem left_5 : keysOk checkNear hardWords fast ((left.drop 225).take 45) = true := by decide +kernel
theorem left_6 : keysOk checkNear hardWords fast ((left.drop 270).take 45) = true := by decide +kernel
theorem low_points : keysOk checkNear hardWords fast lowLeft = true := by decide +kernel

theorem left_points : keysOk checkNear hardWords fast left = true := by
  have join (n : Nat) (h : keysOk checkNear hardWords fast (left.drop (n+45)) = true)
      (h' : keysOk checkNear hardWords fast ((left.drop n).take 45) = true) : keysOk checkNear hardWords fast (left.drop n) = true := by
    unfold keysOk at *
    rw [← List.take_append_drop 45 (left.drop n), List.all_append, h', List.drop_drop, h]; rfl
  have e : keysOk checkNear hardWords fast (left.drop 315) = true := by
    rw [List.drop_eq_nil_of_le (show left.length ≤ 315 by decide +kernel)]; rfl
  exact (join 0 (join 45 (join 90 (join 135 (join 180 (join 225 (join 270 e left_6) left_5) left_4) left_3) left_2) left_1) left_0)

end AsIf.Exp2m1
