import AsIf.MathCore.Sigmoid1Sweep1
import AsIf.MathCore.Sigmoid1Sweep2
import AsIf.MathCore.Sigmoid1Sweep3
import AsIf.MathCore.Sigmoid1Sweep4
import AsIf.MathCore.Sigmoid1Sweep5
import AsIf.MathCore.Sigmoid1Sweep6
import AsIf.MathCore.Sigmoid1Sweep7
import AsIf.MathCore.Sigmoid1Sweep8
import AsIf.MathCore.Sigmoid1Sweep9
import AsIf.MathCore.Sigmoid1Points1
import AsIf.MathCore.Sigmoid1Points2
import AsIf.MathCore.Sigmoid1Points3

/-! All sweeps and points of `sigmoidf`. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000

/-- The arithmetic for an input of a span. -/
noncomputable def runF (g : Nat) : MathCore.W → (Nat → Bool) → Bool := cond (Nat.ble 28 g) smallF ordinaryF

theorem all_spans : ∀ r ∈ spans, r.part (sigmoidAt r.n r.n) 0 r.count = true ∧
    r.points (sigmoidAt 1 12) hardWords (runF r.g) 0 r.skip.length = true :=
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
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.Sigmoid1
