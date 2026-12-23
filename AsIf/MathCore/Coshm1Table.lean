import AsIf.MathCore.Coshm1Sweep1
import AsIf.MathCore.Coshm1Sweep2
import AsIf.MathCore.Coshm1Sweep3
import AsIf.MathCore.Coshm1Sweep4
import AsIf.MathCore.Coshm1Points1
import AsIf.MathCore.Coshm1Points2
import AsIf.MathCore.Coshm1Points3
import AsIf.MathCore.Coshm1Points4
import AsIf.MathCore.Coshm1Points5
import AsIf.MathCore.Coshm1Points6

/-! All sweeps and points of `coshm1f`. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000

theorem all_patches : ∀ r ∈ patches, r.swept = true ∧
    r.points 2 hardWords fast 0 r.skip.length = true :=
  List.forall_mem_cons.mpr ⟨⟨patch0_clear, patch0_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch1_clear, patch1_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch2_clear, patch2_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch3_clear, patch3_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch4_clear, patch4_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch5_clear, patch5_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch6_clear, patch6_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch7_clear, patch7_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch8_clear, patch8_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch9_clear, patch9_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch10_clear, patch10_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch11_clear, patch11_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch12_clear, patch12_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch13_clear, patch13_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch14_clear, patch14_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch15_clear, patch15_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch16_clear, patch16_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch17_clear, patch17_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch18_clear, patch18_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch19_clear, patch19_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch20_clear, patch20_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch21_clear, patch21_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch22_clear, patch22_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch23_clear, patch23_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch24_clear, patch24_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch25_clear, patch25_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch26_clear, patch26_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch27_clear, patch27_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch28_clear, patch28_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch29_clear, patch29_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch30_clear, patch30_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch31_clear, patch31_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch32_clear, patch32_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch33_clear, patch33_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch34_clear, patch34_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch35_clear, patch35_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch36_clear, patch36_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch37_clear, patch37_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch38_clear, patch38_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch39_clear, patch39_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch40_clear, patch40_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch41_clear, patch41_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch42_clear, patch42_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch43_clear, patch43_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch44_clear, patch44_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch45_clear, patch45_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch46_clear, patch46_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch47_clear, patch47_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch48_clear, patch48_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch49_clear, patch49_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_spans : ∀ r ∈ spans, r.part 0 r.count = true ∧
    r.points 2 hardWords fast 0 r.skip.length = true :=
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
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_runs : ∀ r ∈ runs, r.part 0 r.count = true ∧
    pointRange ⟨1, 1, -2⟩ 2 hardWords fast r.g r.lo r.hi r.skip 0 r.skip.length = true :=
  List.forall_mem_cons.mpr ⟨⟨run0_clear, run0_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run1_clear, run1_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩

end AsIf.Coshm1
