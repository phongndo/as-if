import AsIf.MathCore.LogndtrSweep1
import AsIf.MathCore.LogndtrSweep2
import AsIf.MathCore.LogndtrSweep3
import AsIf.MathCore.LogndtrSweep4
import AsIf.MathCore.LogndtrSweep5
import AsIf.MathCore.LogndtrSweep6
import AsIf.MathCore.LogndtrSweep7
import AsIf.MathCore.LogndtrSweep8
import AsIf.MathCore.LogndtrSweep9
import AsIf.MathCore.LogndtrSweep10
import AsIf.MathCore.LogndtrSweep11
import AsIf.MathCore.LogndtrSweep12
import AsIf.MathCore.LogndtrSweep13
import AsIf.MathCore.LogndtrSweep14
import AsIf.MathCore.LogndtrSweep15
import AsIf.MathCore.LogndtrSweep16
import AsIf.MathCore.LogndtrSweep17
import AsIf.MathCore.LogndtrSweep18
import AsIf.MathCore.LogndtrSweep19
import AsIf.MathCore.LogndtrPoints1
import AsIf.MathCore.LogndtrPoints2
import AsIf.MathCore.LogndtrPoints3
import AsIf.MathCore.LogndtrPoints4
import AsIf.MathCore.LogndtrPoints5

/-! All sweeps and points of `logndtrf`. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem jobs_0 : ∀ u ∈ (jobs.drop 0).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span0_clear, span0_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span1_clear, span1_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span2_clear, span2_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span3_clear, span3_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span4_clear, span4_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span5_clear, span5_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span6_clear, span6_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span7_clear, span7_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span8_clear, span8_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span9_clear, span9_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span10_clear, span10_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span11_clear, span11_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span12_clear, span12_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span13_clear, span13_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span14_clear, span14_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span15_clear, span15_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span16_clear, span16_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span17_clear, span17_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span18_clear, span18_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span19_clear, span19_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span20_clear, span20_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span21_clear, span21_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span22_clear, span22_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span23_clear, span23_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_1 : ∀ u ∈ (jobs.drop 24).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span24_clear, span24_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span25_clear, span25_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span26_clear, span26_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span27_clear, span27_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span28_clear, span28_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span29_clear, span29_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span30_clear, span30_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span31_clear, span31_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span32_clear, span32_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span33_clear, span33_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span34_clear, span34_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span35_clear, span35_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span36_clear, span36_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span37_clear, span37_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span38_clear, span38_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span39_clear, span39_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span40_clear, span40_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span41_clear, span41_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span42_clear, span42_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span43_clear, span43_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span44_clear, span44_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span45_clear, span45_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span46_clear, span46_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span47_clear, span47_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_2 : ∀ u ∈ (jobs.drop 48).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span48_clear, span48_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span49_clear, span49_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span50_clear, span50_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span51_clear, span51_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span52_clear, span52_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span53_clear, span53_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span54_clear, span54_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span55_clear, span55_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span56_clear, span56_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span57_clear, span57_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span58_clear, span58_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span59_clear, span59_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span60_clear, span60_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span61_clear, span61_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span62_clear, span62_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span63_clear, span63_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span64_clear, span64_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span65_clear, span65_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span66_clear, span66_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span67_clear, span67_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span68_clear, span68_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span69_clear, span69_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span70_clear, span70_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span71_clear, span71_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_3 : ∀ u ∈ (jobs.drop 72).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span72_clear, span72_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span73_clear, span73_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span74_clear, span74_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span75_clear, span75_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span76_clear, span76_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span77_clear, span77_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span78_clear, span78_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span79_clear, span79_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span80_clear, span80_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span81_clear, span81_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span82_clear, span82_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span83_clear, span83_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span84_clear, span84_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span85_clear, span85_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span86_clear, span86_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span87_clear, span87_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span88_clear, span88_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span89_clear, span89_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span90_clear, span90_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span91_clear, span91_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span92_clear, span92_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span93_clear, span93_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span94_clear, span94_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span95_clear, span95_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_4 : ∀ u ∈ (jobs.drop 96).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span96_clear, span96_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span97_clear, span97_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span98_clear, span98_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span99_clear, span99_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span100_clear, span100_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span101_clear, span101_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span102_clear, span102_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span103_clear, span103_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span104_clear, span104_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span105_clear, span105_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span106_clear, span106_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span107_clear, span107_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span108_clear, span108_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span109_clear, span109_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span110_clear, span110_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span111_clear, span111_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span112_clear, span112_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span113_clear, span113_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span114_clear, span114_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span115_clear, span115_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span116_clear, span116_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span117_clear, span117_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span118_clear, span118_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span119_clear, span119_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_5 : ∀ u ∈ (jobs.drop 120).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span120_clear, span120_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span121_clear, span121_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span122_clear, span122_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span123_clear, span123_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span124_clear, span124_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span125_clear, span125_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span126_clear, span126_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span127_clear, span127_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span128_clear, span128_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span129_clear, span129_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span130_clear, span130_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span131_clear, span131_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span132_clear, span132_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span133_clear, span133_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span134_clear, span134_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span135_clear, span135_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span136_clear, span136_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span137_clear, span137_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span138_clear, span138_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span139_clear, span139_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span140_clear, span140_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span141_clear, span141_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span142_clear, span142_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span143_clear, span143_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_6 : ∀ u ∈ (jobs.drop 144).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span144_clear, span144_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span145_clear, span145_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span146_clear, span146_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span147_clear, span147_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span148_clear, span148_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span149_clear, span149_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span150_clear, span150_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span151_clear, span151_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span152_clear, span152_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span153_clear, span153_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span154_clear, span154_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span155_clear, span155_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span156_clear, span156_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span157_clear, span157_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span158_clear, span158_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span159_clear, span159_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span160_clear, span160_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span161_clear, span161_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span162_clear, span162_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span163_clear, span163_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span164_clear, span164_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span165_clear, span165_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span166_clear, span166_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span167_clear, span167_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_7 : ∀ u ∈ (jobs.drop 168).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span168_clear, span168_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span169_clear, span169_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span170_clear, span170_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span171_clear, span171_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span172_clear, span172_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span173_clear, span173_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span174_clear, span174_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span175_clear, span175_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span176_clear, span176_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span177_clear, span177_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span178_clear, span178_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span179_clear, span179_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span180_clear, span180_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span181_clear, span181_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span182_clear, span182_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span183_clear, span183_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span184_clear, span184_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span185_clear, span185_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span186_clear, span186_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span187_clear, span187_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span188_clear, span188_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span189_clear, span189_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span190_clear, span190_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span191_clear, span191_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_8 : ∀ u ∈ (jobs.drop 192).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span192_clear, span192_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span193_clear, span193_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span194_clear, span194_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span195_clear, span195_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span196_clear, span196_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span197_clear, span197_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span198_clear, span198_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span199_clear, span199_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span200_clear, span200_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span201_clear, span201_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span202_clear, span202_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span203_clear, span203_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span204_clear, span204_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span205_clear, span205_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span206_clear, span206_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span207_clear, span207_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span208_clear, span208_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span209_clear, span209_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span210_clear, span210_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span211_clear, span211_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span212_clear, span212_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span213_clear, span213_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span214_clear, span214_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span215_clear, span215_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_9 : ∀ u ∈ (jobs.drop 216).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span216_clear, span216_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span217_clear, span217_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span218_clear, span218_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span219_clear, span219_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span220_clear, span220_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span221_clear, span221_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span222_clear, span222_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span223_clear, span223_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span224_clear, span224_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span225_clear, span225_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span226_clear, span226_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span227_clear, span227_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span228_clear, span228_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span229_clear, span229_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span230_clear, span230_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span231_clear, span231_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span232_clear, span232_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span233_clear, span233_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span234_clear, span234_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span235_clear, span235_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span236_clear, span236_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span237_clear, span237_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span238_clear, span238_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span239_clear, span239_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_10 : ∀ u ∈ (jobs.drop 240).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span240_clear, span240_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span241_clear, span241_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span242_clear, span242_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span243_clear, span243_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span244_clear, span244_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span245_clear, span245_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span246_clear, span246_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span247_clear, span247_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span248_clear, span248_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span249_clear, span249_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span250_clear, span250_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span251_clear, span251_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span252_clear, span252_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span253_clear, span253_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span254_clear, span254_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span255_clear, span255_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span256_clear, span256_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span257_clear, span257_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span258_clear, span258_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span259_clear, span259_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span260_clear, span260_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span261_clear, span261_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span262_clear, span262_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span263_clear, span263_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_11 : ∀ u ∈ (jobs.drop 264).take 24, Checked u :=
  List.forall_mem_cons.mpr ⟨⟨span264_clear, span264_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span265_clear, span265_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span266_clear, span266_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span267_clear, span267_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span268_clear, span268_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span269_clear, span269_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span270_clear, span270_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span271_clear, span271_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span272_clear, span272_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span273_clear, span273_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span274_clear, span274_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span275_clear, span275_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span276_clear, span276_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span277_clear, span277_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span278_clear, span278_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span279_clear, span279_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span280_clear, span280_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span281_clear, span281_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span282_clear, span282_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span283_clear, span283_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem jobs_length : jobs.length = 284 := rfl

/-- **What the kernel checked.** -/
theorem all_jobs : ∀ u ∈ jobs, Checked u := by
  intro u hu
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hu
  rw [jobs_length] at hi
  have mem (a : Nat) (lo : a ≤ i) (up : i < a+24) : u ∈ (jobs.drop a).take 24 := by
    refine List.mem_iff_getElem.mpr ⟨i-a, by rw [List.length_take, List.length_drop, jobs_length]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    simp only [show a + (i-a) = i by omega]; exact e
  by_cases h0 : i < 24
  · exact jobs_0 u (mem 0 (by omega) h0)
  by_cases h1 : i < 48
  · exact jobs_1 u (mem 24 (by omega) h1)
  by_cases h2 : i < 72
  · exact jobs_2 u (mem 48 (by omega) h2)
  by_cases h3 : i < 96
  · exact jobs_3 u (mem 72 (by omega) h3)
  by_cases h4 : i < 120
  · exact jobs_4 u (mem 96 (by omega) h4)
  by_cases h5 : i < 144
  · exact jobs_5 u (mem 120 (by omega) h5)
  by_cases h6 : i < 168
  · exact jobs_6 u (mem 144 (by omega) h6)
  by_cases h7 : i < 192
  · exact jobs_7 u (mem 168 (by omega) h7)
  by_cases h8 : i < 216
  · exact jobs_8 u (mem 192 (by omega) h8)
  by_cases h9 : i < 240
  · exact jobs_9 u (mem 216 (by omega) h9)
  by_cases h10 : i < 264
  · exact jobs_10 u (mem 240 (by omega) h10)
  exact jobs_11 u (mem 264 (by omega) (by omega))

end AsIf.Logndtr
