import AsIf.MathCore.ExprelSweep1
import AsIf.MathCore.ExprelSweep2
import AsIf.MathCore.ExprelSweep3
import AsIf.MathCore.ExprelSweep4
import AsIf.MathCore.ExprelSweep5
import AsIf.MathCore.ExprelSweep6
import AsIf.MathCore.ExprelSweep7
import AsIf.MathCore.ExprelSweep8
import AsIf.MathCore.ExprelSweep9
import AsIf.MathCore.ExprelSweep10
import AsIf.MathCore.ExprelSweep11
import AsIf.MathCore.ExprelSweep12
import AsIf.MathCore.ExprelSweep13
import AsIf.MathCore.ExprelSweep14
import AsIf.MathCore.ExprelPoints1
import AsIf.MathCore.ExprelPoints2
import AsIf.MathCore.ExprelPoints3
import AsIf.MathCore.ExprelPoints4

/-! All sweeps and points of `exprelf`. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000

theorem all_spans : ∀ r ∈ spans, r.part (exprelAt r.n r.n) 0 r.count = true ∧
    r.points (exprelAt 1 12) hardWords (branchF (decide (29 ≤ r.g))) 0 r.skip.length = true :=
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
  List.forall_mem_cons.mpr ⟨⟨span120_clear, span120_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span121_clear, span121_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span122_clear, span122_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span123_clear, span123_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span124_clear, span124_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.Exprel
