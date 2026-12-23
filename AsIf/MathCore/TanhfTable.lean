import AsIf.MathCore.TanhfSweep1
import AsIf.MathCore.TanhfSweep2
import AsIf.MathCore.TanhfSweep3
import AsIf.MathCore.TanhfSweep4
import AsIf.MathCore.TanhfSweep5
import AsIf.MathCore.TanhfPoints1
import AsIf.MathCore.TanhfPoints2

/-! All sweeps and points of `tanhKind`. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000

theorem all_patches : ∀ r ∈ patches, r.swept tanhKind = true ∧ r.points tanhKind hardWords fast 0 r.skip.length = true ∧ r.ok tanhKind = true :=
  List.forall_mem_cons.mpr ⟨⟨patch0_clear, patch0_points, patch0_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch1_clear, patch1_points, patch1_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch2_clear, patch2_points, patch2_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch3_clear, patch3_points, patch3_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch4_clear, patch4_points, patch4_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch5_clear, patch5_points, patch5_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch6_clear, patch6_points, patch6_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch7_clear, patch7_points, patch7_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch8_clear, patch8_points, patch8_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch9_clear, patch9_points, patch9_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch10_clear, patch10_points, patch10_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch11_clear, patch11_points, patch11_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch12_clear, patch12_points, patch12_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch13_clear, patch13_points, patch13_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch14_clear, patch14_points, patch14_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch15_clear, patch15_points, patch15_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch16_clear, patch16_points, patch16_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch17_clear, patch17_points, patch17_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch18_clear, patch18_points, patch18_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch19_clear, patch19_points, patch19_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨patch20_clear, patch20_points, patch20_ok⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_spans : ∀ r ∈ spans, r.part tanhKind 0 r.count = true ∧ r.points tanhKind hardWords fast 0 r.skip.length = true ∧ r.ok tanhKind = true :=
  List.forall_mem_cons.mpr ⟨⟨span0_clear, span0_points, span0_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span1_clear, span1_points, span1_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span2_clear, span2_points, span2_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span3_clear, span3_points, span3_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span4_clear, span4_points, span4_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span5_clear, span5_points, span5_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span6_clear, span6_points, span6_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span7_clear, span7_points, span7_ok⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.Tanhf
