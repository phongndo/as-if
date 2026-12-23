import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! The inputs that the sweeps of `logerfcf` skip, part 2: each is computed on its own. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span135_points : span135.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span135.skip.length = true := by decide +kernel
theorem span136_points : span136.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span136.skip.length = true := by decide +kernel
theorem span137_points : span137.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span137.skip.length = true := by decide +kernel
theorem span138_points : span138.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span138.skip.length = true := by decide +kernel
theorem span139_points : span139.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span139.skip.length = true := by decide +kernel
theorem span140_points : span140.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span140.skip.length = true := by decide +kernel
theorem span141_points : span141.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span141.skip.length = true := by decide +kernel
theorem span142_points : span142.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span142.skip.length = true := by decide +kernel
theorem span143_points : span143.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span143.skip.length = true := by decide +kernel
theorem span144_points : span144.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span144.skip.length = true := by decide +kernel
theorem span145_points : span145.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span145.skip.length = true := by decide +kernel
theorem span146_points : span146.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span146.skip.length = true := by decide +kernel
theorem span147_points : span147.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span147.skip.length = true := by decide +kernel
theorem span148_points : span148.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span148.skip.length = true := by decide +kernel
theorem span149_points : span149.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span149.skip.length = true := by decide +kernel
theorem span150_points : span150.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span150.skip.length = true := by decide +kernel
theorem span151_points : span151.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span151.skip.length = true := by decide +kernel
theorem span152_points : span152.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span152.skip.length = true := by decide +kernel
theorem span153_points : span153.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span153.skip.length = true := by decide +kernel
theorem span154_points : span154.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span154.skip.length = true := by decide +kernel
theorem span155_points : span155.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span155.skip.length = true := by decide +kernel
theorem span156_points : span156.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span156.skip.length = true := by decide +kernel
theorem span157_points : span157.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span157.skip.length = true := by decide +kernel
theorem span158_points : span158.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span158.skip.length = true := by decide +kernel
theorem span159_points : span159.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span159.skip.length = true := by decide +kernel
theorem span160_points : span160.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span160.skip.length = true := by decide +kernel
theorem span161_points : span161.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span161.skip.length = true := by decide +kernel
theorem span162_points : span162.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span162.skip.length = true := by decide +kernel
theorem span163_points : span163.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span163.skip.length = true := by decide +kernel
theorem span164_points : span164.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span164.skip.length = true := by decide +kernel
theorem span165_points_0 : span165.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 23 = true := by decide +kernel
theorem span165_points_1 : span165.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 23 22 = true := by decide +kernel
theorem span165_points : span165.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span165.skip.length = true :=
  pointRange_join span165_points_0 span165_points_1 rfl rfl
theorem span166_points_0 : span166.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 23 = true := by decide +kernel
theorem span166_points_1 : span166.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 23 22 = true := by decide +kernel
theorem span166_points : span166.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span166.skip.length = true :=
  pointRange_join span166_points_0 span166_points_1 rfl rfl
theorem span167_points : span167.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span167.skip.length = true := by decide +kernel
theorem span168_points : span168.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span168.skip.length = true := by decide +kernel
theorem span169_points : span169.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span169.skip.length = true := by decide +kernel
theorem span170_points : span170.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span170.skip.length = true := by decide +kernel
theorem span171_points : span171.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span171.skip.length = true := by decide +kernel
theorem span172_points : span172.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span172.skip.length = true := by decide +kernel
theorem span173_points : span173.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span173.skip.length = true := by decide +kernel
theorem span174_points : span174.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span174.skip.length = true := by decide +kernel
theorem span175_points : span175.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span175.skip.length = true := by decide +kernel
theorem span176_points : span176.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span176.skip.length = true := by decide +kernel
theorem span177_points_0 : span177.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 22 = true := by decide +kernel
theorem span177_points_1 : span177.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 22 22 = true := by decide +kernel
theorem span177_points : span177.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span177.skip.length = true :=
  pointRange_join span177_points_0 span177_points_1 rfl rfl
theorem span178_points : span178.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span178.skip.length = true := by decide +kernel
theorem span179_points : span179.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span179.skip.length = true := by decide +kernel
theorem span180_points : span180.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span180.skip.length = true := by decide +kernel
theorem span181_points : span181.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span181.skip.length = true := by decide +kernel
theorem span182_points : span182.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span182.skip.length = true := by decide +kernel
theorem span183_points : span183.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span183.skip.length = true := by decide +kernel
theorem span184_points : span184.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span184.skip.length = true := by decide +kernel
theorem span185_points : span185.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span185.skip.length = true := by decide +kernel
theorem span186_points : span186.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span186.skip.length = true := by decide +kernel
theorem span187_points : span187.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span187.skip.length = true := by decide +kernel
theorem span188_points : span188.points (fallAt 2 kappa 1 14) [] (codeF 1 false 0) 0 span188.skip.length = true := by decide +kernel

end AsIf.Logerfc
