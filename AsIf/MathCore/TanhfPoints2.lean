import AsIf.MathCore.TanhfRuns
import AsIf.MathCore.TanhfMain

/-! The inputs that the sweeps of `tanhKind` skip, part 2: each is computed on its own. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span1_points_0 : span1.points tanhKind hardWords fast 0 38 = true := by decide +kernel
theorem span1_points_1 : span1.points tanhKind hardWords fast 38 39 = true := by decide +kernel
theorem span1_points_2 : span1.points tanhKind hardWords fast 77 39 = true := by decide +kernel
theorem span1_points_3 : span1.points tanhKind hardWords fast 116 38 = true := by decide +kernel
theorem span1_points_4 : span1.points tanhKind hardWords fast 154 39 = true := by decide +kernel
theorem span1_points_5 : span1.points tanhKind hardWords fast 193 39 = true := by decide +kernel
theorem span1_points_01 : span1.points tanhKind hardWords fast 0 77 = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points_02 : span1.points tanhKind hardWords fast 0 116 = true :=
  pointRange_join span1_points_01 span1_points_2 rfl rfl
theorem span1_points_03 : span1.points tanhKind hardWords fast 0 154 = true :=
  pointRange_join span1_points_02 span1_points_3 rfl rfl
theorem span1_points_04 : span1.points tanhKind hardWords fast 0 193 = true :=
  pointRange_join span1_points_03 span1_points_4 rfl rfl
theorem span1_points : span1.points tanhKind hardWords fast 0 span1.skip.length = true :=
  pointRange_join span1_points_04 span1_points_5 rfl rfl
theorem span1_ok : span1.ok tanhKind = true := by decide +kernel
theorem span2_points : span2.points tanhKind hardWords fast 0 span2.skip.length = true := by decide +kernel
theorem span2_ok : span2.ok tanhKind = true := by decide +kernel
theorem span3_points_0 : span3.points tanhKind hardWords fast 0 34 = true := by decide +kernel
theorem span3_points_1 : span3.points tanhKind hardWords fast 34 35 = true := by decide +kernel
theorem span3_points : span3.points tanhKind hardWords fast 0 span3.skip.length = true :=
  pointRange_join span3_points_0 span3_points_1 rfl rfl
theorem span3_ok : span3.ok tanhKind = true := by decide +kernel
theorem span4_points_0 : span4.points tanhKind hardWords fast 0 24 = true := by decide +kernel
theorem span4_points_1 : span4.points tanhKind hardWords fast 24 25 = true := by decide +kernel
theorem span4_points : span4.points tanhKind hardWords fast 0 span4.skip.length = true :=
  pointRange_join span4_points_0 span4_points_1 rfl rfl
theorem span4_ok : span4.ok tanhKind = true := by decide +kernel
theorem span5_points : span5.points tanhKind hardWords fast 0 span5.skip.length = true := by decide +kernel
theorem span5_ok : span5.ok tanhKind = true := by decide +kernel
theorem span6_points : span6.points tanhKind hardWords fast 0 span6.skip.length = true := by decide +kernel
theorem span6_ok : span6.ok tanhKind = true := by decide +kernel
theorem span7_points : span7.points tanhKind hardWords fast 0 span7.skip.length = true := by decide +kernel
theorem span7_ok : span7.ok tanhKind = true := by decide +kernel

end AsIf.Tanhf
