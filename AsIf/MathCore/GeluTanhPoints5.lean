import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! The inputs that the sweeps of `gelu_tanhf` skip, part 5: each is computed on its own. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span143_points : span143.points (geluAt false 1 12) hardWords (branchF false false) 0 span143.skip.length = true := by decide +kernel
theorem span144_points : span144.points (geluAt false 1 12) hardWords (branchF false false) 0 span144.skip.length = true := by decide +kernel
theorem span145_points : span145.points (geluAt false 1 12) hardWords (branchF false false) 0 span145.skip.length = true := by decide +kernel
theorem span146_points : span146.points (geluAt false 1 12) hardWords (branchF false false) 0 span146.skip.length = true := by decide +kernel
theorem span147_points : span147.points (geluAt false 1 12) hardWords (branchF false false) 0 span147.skip.length = true := by decide +kernel
theorem span148_points : span148.points (geluAt false 1 12) hardWords (branchF false false) 0 span148.skip.length = true := by decide +kernel
theorem span149_points : span149.points (geluAt false 1 12) hardWords (branchF false false) 0 span149.skip.length = true := by decide +kernel
theorem span150_points : span150.points (geluAt false 1 12) hardWords (branchF false false) 0 span150.skip.length = true := by decide +kernel
theorem span151_points : span151.points (geluAt false 1 12) hardWords (branchF false false) 0 span151.skip.length = true := by decide +kernel
theorem span152_points : span152.points (geluAt false 1 12) hardWords (branchF false false) 0 span152.skip.length = true := by decide +kernel
theorem span153_points : span153.points (geluAt false 1 12) hardWords (branchF false false) 0 span153.skip.length = true := by decide +kernel
theorem span154_points : span154.points (geluAt false 1 12) hardWords (branchF false false) 0 span154.skip.length = true := by decide +kernel
theorem span155_points : span155.points (geluAt false 1 12) hardWords (branchF false false) 0 span155.skip.length = true := by decide +kernel
theorem span156_points : span156.points (geluAt false 1 12) hardWords (branchF false false) 0 span156.skip.length = true := by decide +kernel
theorem span157_points : span157.points (geluAt false 1 12) hardWords (branchF false false) 0 span157.skip.length = true := by decide +kernel
theorem span158_points : span158.points (geluAt false 1 12) hardWords (branchF false false) 0 span158.skip.length = true := by decide +kernel
theorem span159_points : span159.points (geluAt false 1 12) hardWords (branchF false false) 0 span159.skip.length = true := by decide +kernel
theorem span160_points : span160.points (geluAt false 1 12) hardWords (branchF false false) 0 span160.skip.length = true := by decide +kernel
theorem span161_points : span161.points (geluAt false 1 12) hardWords (branchF false false) 0 span161.skip.length = true := by decide +kernel
theorem span162_points : span162.points (geluAt false 1 12) hardWords (branchF false false) 0 span162.skip.length = true := by decide +kernel
theorem span163_points : span163.points (geluAt false 1 12) hardWords (branchF false false) 0 span163.skip.length = true := by decide +kernel
theorem span164_points : span164.points (geluAt false 1 12) hardWords (branchF false false) 0 span164.skip.length = true := by decide +kernel
theorem span165_points : span165.points (geluAt false 1 12) hardWords (branchF false false) 0 span165.skip.length = true := by decide +kernel
theorem span166_points : span166.points (geluAt false 1 12) hardWords (branchF false false) 0 span166.skip.length = true := by decide +kernel
theorem span167_points : span167.points (geluAt false 1 12) hardWords (branchF false false) 0 span167.skip.length = true := by decide +kernel
theorem span168_points : span168.points (geluAt false 1 12) hardWords (branchF false false) 0 span168.skip.length = true := by decide +kernel
theorem span169_points : span169.points (geluAt false 1 12) hardWords (branchF false false) 0 span169.skip.length = true := by decide +kernel
theorem span170_points : span170.points (geluAt false 1 12) hardWords (branchF false false) 0 span170.skip.length = true := by decide +kernel
theorem span171_points : span171.points (geluAt false 1 12) hardWords (branchF false false) 0 span171.skip.length = true := by decide +kernel
theorem span172_points : span172.points (geluAt false 1 12) hardWords (branchF false false) 0 span172.skip.length = true := by decide +kernel
theorem span173_points : span173.points (geluAt false 1 12) hardWords (branchF false false) 0 span173.skip.length = true := by decide +kernel
theorem span174_points : span174.points (geluAt false 1 12) hardWords (branchF false false) 0 span174.skip.length = true := by decide +kernel
theorem span175_points : span175.points (geluAt false 1 12) hardWords (branchF false false) 0 span175.skip.length = true := by decide +kernel
theorem span176_points : span176.points (geluAt false 1 12) hardWords (branchF false false) 0 span176.skip.length = true := by decide +kernel
theorem span177_points : span177.points (geluAt false 1 12) hardWords (branchF false false) 0 span177.skip.length = true := by decide +kernel
theorem span178_points : span178.points (geluAt false 1 12) hardWords (branchF false false) 0 span178.skip.length = true := by decide +kernel
theorem span179_points_0 : span179.points (geluAt false 1 12) hardWords (branchF true false) 0 26 = true := by decide +kernel
theorem span179_points_1 : span179.points (geluAt false 1 12) hardWords (branchF true false) 26 26 = true := by decide +kernel
theorem span179_points : span179.points (geluAt false 1 12) hardWords (branchF true false) 0 span179.skip.length = true :=
  pointRange_join span179_points_0 span179_points_1 rfl rfl
theorem span180_points : span180.points (geluAt false 1 12) hardWords (branchF true false) 0 span180.skip.length = true := by decide +kernel
theorem span181_points : span181.points (geluAt false 1 12) hardWords (branchF true false) 0 span181.skip.length = true := by decide +kernel
theorem span182_points : span182.points (geluAt false 1 12) hardWords (branchF true false) 0 span182.skip.length = true := by decide +kernel
theorem span183_points : span183.points (geluAt false 1 12) hardWords (branchF true false) 0 span183.skip.length = true := by decide +kernel
theorem span184_points : span184.points (geluAt false 1 12) hardWords (branchF true false) 0 span184.skip.length = true := by decide +kernel
theorem span185_points : span185.points (geluAt false 1 12) hardWords (branchF true false) 0 span185.skip.length = true := by decide +kernel
theorem span186_points : span186.points (geluAt false 1 12) hardWords (branchF true false) 0 span186.skip.length = true := by decide +kernel
theorem span187_points : span187.points (geluAt false 1 12) hardWords (branchF true false) 0 span187.skip.length = true := by decide +kernel
theorem span188_points : span188.points (geluAt false 1 12) hardWords (branchF true false) 0 span188.skip.length = true := by decide +kernel
theorem span189_points : span189.points (geluAt false 1 12) hardWords (branchF true false) 0 span189.skip.length = true := by decide +kernel
theorem span190_points : span190.points (geluAt false 1 12) hardWords (branchF true false) 0 span190.skip.length = true := by decide +kernel
theorem span191_points : span191.points (geluAt false 1 12) hardWords (branchF true false) 0 span191.skip.length = true := by decide +kernel

end AsIf.GeluTanh
