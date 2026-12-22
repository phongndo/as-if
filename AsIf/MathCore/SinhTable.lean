import AsIf.MathCore.SinhSweep1
import AsIf.MathCore.SinhPoints1

/-! All sweeps and points of `sinhf`. -/

namespace AsIf.Sinh
open Hyp

set_option maxRecDepth 100000

theorem all_patches : ∀ r ∈ patches, r.swept = true ∧ r.points 2 hardWords fast 0 r.skip.length = true :=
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
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_spans : ∀ r ∈ spans, r.part 0 r.count = true ∧ r.points 2 hardWords fast 0 r.skip.length = true :=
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
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.Sinh
