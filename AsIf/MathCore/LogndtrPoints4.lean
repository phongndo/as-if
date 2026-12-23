import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! The inputs that the sweeps of `logndtrf` skip, part 4: each is computed on its own. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span152_points : span152.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span152.skip.length = true := by decide +kernel
theorem span153_points : span153.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span153.skip.length = true := by decide +kernel
theorem span154_points : span154.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span154.skip.length = true := by decide +kernel
theorem span155_points : span155.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span155.skip.length = true := by decide +kernel
theorem span156_points : span156.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span156.skip.length = true := by decide +kernel
theorem span157_points : span157.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span157.skip.length = true := by decide +kernel
theorem span158_points : span158.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span158.skip.length = true := by decide +kernel
theorem span159_points : span159.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span159.skip.length = true := by decide +kernel
theorem span160_points : span160.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span160.skip.length = true := by decide +kernel
theorem span161_points : span161.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span161.skip.length = true := by decide +kernel
theorem span162_points : span162.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span162.skip.length = true := by decide +kernel
theorem span163_points : span163.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span163.skip.length = true := by decide +kernel
theorem span164_points : span164.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span164.skip.length = true := by decide +kernel
theorem span165_points : span165.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span165.skip.length = true := by decide +kernel
theorem span166_points_0 : span166.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span166_points_1 : span166.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span166_points : span166.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span166.skip.length = true :=
  pointRange_join span166_points_0 span166_points_1 rfl rfl
theorem span167_points : span167.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span167.skip.length = true := by decide +kernel
theorem span168_points : span168.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span168.skip.length = true := by decide +kernel
theorem span169_points : span169.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span169.skip.length = true := by decide +kernel
theorem span170_points : span170.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span170.skip.length = true := by decide +kernel
theorem span171_points : span171.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span171.skip.length = true := by decide +kernel
theorem span172_points : span172.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span172.skip.length = true := by decide +kernel
theorem span173_points : span173.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span173.skip.length = true := by decide +kernel
theorem span174_points_0 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span174_points_1 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span174_points_2 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span174_points_3 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 3 = true := by decide +kernel
theorem span174_points_upto_1 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span174_points_0 span174_points_1 rfl rfl
theorem span174_points_upto_2 : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span174_points_upto_1 span174_points_2 rfl rfl
theorem span174_points : span174.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span174.skip.length = true :=
  pointRange_join span174_points_upto_2 span174_points_3 rfl rfl
theorem span175_points : span175.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span175.skip.length = true := by decide +kernel
theorem span176_points_0 : span176.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span176_points_1 : span176.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 6 = true := by decide +kernel
theorem span176_points : span176.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span176.skip.length = true :=
  pointRange_join span176_points_0 span176_points_1 rfl rfl
theorem span177_points : span177.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span177.skip.length = true := by decide +kernel
theorem span178_points : span178.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span178.skip.length = true := by decide +kernel
theorem span179_points_0 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span179_points_1 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span179_points_2 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span179_points_3 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 10 = true := by decide +kernel
theorem span179_points_4 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 40 3 = true := by decide +kernel
theorem span179_points_upto_1 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span179_points_0 span179_points_1 rfl rfl
theorem span179_points_upto_2 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span179_points_upto_1 span179_points_2 rfl rfl
theorem span179_points_upto_3 : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 40 = true :=
  pointRange_join span179_points_upto_2 span179_points_3 rfl rfl
theorem span179_points : span179.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span179.skip.length = true :=
  pointRange_join span179_points_upto_3 span179_points_4 rfl rfl
theorem span180_points_0 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span180_points_1 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span180_points_2 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span180_points_3 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 10 = true := by decide +kernel
theorem span180_points_4 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 40 3 = true := by decide +kernel
theorem span180_points_upto_1 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span180_points_0 span180_points_1 rfl rfl
theorem span180_points_upto_2 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span180_points_upto_1 span180_points_2 rfl rfl
theorem span180_points_upto_3 : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 40 = true :=
  pointRange_join span180_points_upto_2 span180_points_3 rfl rfl
theorem span180_points : span180.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span180.skip.length = true :=
  pointRange_join span180_points_upto_3 span180_points_4 rfl rfl
theorem span181_points : span181.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span181.skip.length = true := by decide +kernel
theorem span182_points_0 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span182_points_1 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span182_points_2 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span182_points_3 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 10 = true := by decide +kernel
theorem span182_points_4 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 40 2 = true := by decide +kernel
theorem span182_points_upto_1 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span182_points_0 span182_points_1 rfl rfl
theorem span182_points_upto_2 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span182_points_upto_1 span182_points_2 rfl rfl
theorem span182_points_upto_3 : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 40 = true :=
  pointRange_join span182_points_upto_2 span182_points_3 rfl rfl
theorem span182_points : span182.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span182.skip.length = true :=
  pointRange_join span182_points_upto_3 span182_points_4 rfl rfl
theorem span183_points_0 : span183.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span183_points_1 : span183.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span183_points_2 : span183.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 2 = true := by decide +kernel
theorem span183_points_upto_1 : span183.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span183_points_0 span183_points_1 rfl rfl
theorem span183_points : span183.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span183.skip.length = true :=
  pointRange_join span183_points_upto_1 span183_points_2 rfl rfl
theorem span184_points_0 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span184_points_1 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span184_points_2 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span184_points_3 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 2 = true := by decide +kernel
theorem span184_points_upto_1 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span184_points_0 span184_points_1 rfl rfl
theorem span184_points_upto_2 : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span184_points_upto_1 span184_points_2 rfl rfl
theorem span184_points : span184.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span184.skip.length = true :=
  pointRange_join span184_points_upto_2 span184_points_3 rfl rfl
theorem span185_points_0 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span185_points_1 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span185_points_2 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span185_points_3 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 8 = true := by decide +kernel
theorem span185_points_upto_1 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span185_points_0 span185_points_1 rfl rfl
theorem span185_points_upto_2 : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span185_points_upto_1 span185_points_2 rfl rfl
theorem span185_points : span185.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span185.skip.length = true :=
  pointRange_join span185_points_upto_2 span185_points_3 rfl rfl
theorem span186_points_0 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span186_points_1 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span186_points_2 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span186_points_3 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 5 = true := by decide +kernel
theorem span186_points_upto_1 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span186_points_0 span186_points_1 rfl rfl
theorem span186_points_upto_2 : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span186_points_upto_1 span186_points_2 rfl rfl
theorem span186_points : span186.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span186.skip.length = true :=
  pointRange_join span186_points_upto_2 span186_points_3 rfl rfl
theorem span187_points_0 : span187.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span187_points_1 : span187.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span187_points_2 : span187.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span187_points_upto_1 : span187.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span187_points_0 span187_points_1 rfl rfl
theorem span187_points : span187.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span187.skip.length = true :=
  pointRange_join span187_points_upto_1 span187_points_2 rfl rfl
theorem span188_points_0 : span188.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span188_points_1 : span188.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span188_points_2 : span188.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span188_points_upto_1 : span188.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span188_points_0 span188_points_1 rfl rfl
theorem span188_points : span188.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span188.skip.length = true :=
  pointRange_join span188_points_upto_1 span188_points_2 rfl rfl
theorem span189_points_0 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span189_points_1 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span189_points_2 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span189_points_3 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 2 = true := by decide +kernel
theorem span189_points_upto_1 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span189_points_0 span189_points_1 rfl rfl
theorem span189_points_upto_2 : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span189_points_upto_1 span189_points_2 rfl rfl
theorem span189_points : span189.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span189.skip.length = true :=
  pointRange_join span189_points_upto_2 span189_points_3 rfl rfl
theorem span190_points_0 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span190_points_1 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span190_points_2 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span190_points_3 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 2 = true := by decide +kernel
theorem span190_points_upto_1 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span190_points_0 span190_points_1 rfl rfl
theorem span190_points_upto_2 : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span190_points_upto_1 span190_points_2 rfl rfl
theorem span190_points : span190.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span190.skip.length = true :=
  pointRange_join span190_points_upto_2 span190_points_3 rfl rfl
theorem span191_points_0 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span191_points_1 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span191_points_2 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span191_points_3 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 3 = true := by decide +kernel
theorem span191_points_upto_1 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span191_points_0 span191_points_1 rfl rfl
theorem span191_points_upto_2 : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span191_points_upto_1 span191_points_2 rfl rfl
theorem span191_points : span191.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span191.skip.length = true :=
  pointRange_join span191_points_upto_2 span191_points_3 rfl rfl
theorem span192_points_0 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span192_points_1 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span192_points_2 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span192_points_3 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 8 = true := by decide +kernel
theorem span192_points_upto_1 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span192_points_0 span192_points_1 rfl rfl
theorem span192_points_upto_2 : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span192_points_upto_1 span192_points_2 rfl rfl
theorem span192_points : span192.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span192.skip.length = true :=
  pointRange_join span192_points_upto_2 span192_points_3 rfl rfl
theorem span193_points_0 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span193_points_1 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span193_points_2 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span193_points_3 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 3 = true := by decide +kernel
theorem span193_points_upto_1 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span193_points_0 span193_points_1 rfl rfl
theorem span193_points_upto_2 : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span193_points_upto_1 span193_points_2 rfl rfl
theorem span193_points : span193.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span193.skip.length = true :=
  pointRange_join span193_points_upto_2 span193_points_3 rfl rfl
theorem span194_points_0 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span194_points_1 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span194_points_2 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span194_points_3 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 7 = true := by decide +kernel
theorem span194_points_upto_1 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span194_points_0 span194_points_1 rfl rfl
theorem span194_points_upto_2 : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span194_points_upto_1 span194_points_2 rfl rfl
theorem span194_points : span194.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span194.skip.length = true :=
  pointRange_join span194_points_upto_2 span194_points_3 rfl rfl
theorem span195_points_0 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span195_points_1 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span195_points_2 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span195_points_3 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 5 = true := by decide +kernel
theorem span195_points_upto_1 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span195_points_0 span195_points_1 rfl rfl
theorem span195_points_upto_2 : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span195_points_upto_1 span195_points_2 rfl rfl
theorem span195_points : span195.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span195.skip.length = true :=
  pointRange_join span195_points_upto_2 span195_points_3 rfl rfl
theorem span196_points_0 : span196.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span196_points_1 : span196.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span196_points_2 : span196.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 7 = true := by decide +kernel
theorem span196_points_upto_1 : span196.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span196_points_0 span196_points_1 rfl rfl
theorem span196_points : span196.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span196.skip.length = true :=
  pointRange_join span196_points_upto_1 span196_points_2 rfl rfl
theorem span197_points_0 : span197.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span197_points_1 : span197.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span197_points_2 : span197.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 8 = true := by decide +kernel
theorem span197_points_upto_1 : span197.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span197_points_0 span197_points_1 rfl rfl
theorem span197_points : span197.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span197.skip.length = true :=
  pointRange_join span197_points_upto_1 span197_points_2 rfl rfl
theorem span198_points_0 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 10 = true := by decide +kernel
theorem span198_points_1 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 10 10 = true := by decide +kernel
theorem span198_points_2 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 20 10 = true := by decide +kernel
theorem span198_points_3 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 30 8 = true := by decide +kernel
theorem span198_points_upto_1 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 20 = true :=
  pointRange_join span198_points_0 span198_points_1 rfl rfl
theorem span198_points_upto_2 : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 30 = true :=
  pointRange_join span198_points_upto_1 span198_points_2 rfl rfl
theorem span198_points : span198.points (fallAt 1 rootInv 1 14) [] (codeF 1 true 0) 0 span198.skip.length = true :=
  pointRange_join span198_points_upto_2 span198_points_3 rfl rfl

end AsIf.Logndtr
