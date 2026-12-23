import AsIf.MathCore.TanhDerivSweep1
import AsIf.MathCore.TanhDerivPoints1

/-! All sweeps and points of `(slope 2)`. -/

namespace AsIf.TanhDeriv
open AsIf.Quot

set_option maxRecDepth 100000

theorem all_spans : ∀ r ∈ spans, r.part (slope 2) 0 r.count = true ∧ r.points (slope 2) [] fast 0 r.skip.length = true ∧ r.ok (slope 2) = true :=
  List.forall_mem_cons.mpr ⟨⟨span0_clear, span0_points, span0_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span1_clear, span1_points, span1_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span2_clear, span2_points, span2_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span3_clear, span3_points, span3_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span4_clear, span4_points, span4_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span5_clear, span5_points, span5_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span6_clear, span6_points, span6_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span7_clear, span7_points, span7_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span8_clear, span8_points, span8_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span9_clear, span9_points, span9_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span10_clear, span10_points, span10_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span11_clear, span11_points, span11_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span12_clear, span12_points, span12_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span13_clear, span13_points, span13_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span14_clear, span14_points, span14_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span15_clear, span15_points, span15_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span16_clear, span16_points, span16_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span17_clear, span17_points, span17_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span18_clear, span18_points, span18_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span19_clear, span19_points, span19_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span20_clear, span20_points, span20_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span21_clear, span21_points, span21_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span22_clear, span22_points, span22_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span23_clear, span23_points, span23_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span24_clear, span24_points, span24_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span25_clear, span25_points, span25_ok⟩,
  List.forall_mem_cons.mpr ⟨⟨span26_clear, span26_points, span26_ok⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.TanhDeriv
