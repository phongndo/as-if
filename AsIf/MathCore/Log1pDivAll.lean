import AsIf.MathCore.Log1pDivSweep1
import AsIf.MathCore.Log1pDivSweep2
import AsIf.MathCore.Log1pDivSweep3
import AsIf.MathCore.Log1pDivSweep4
import AsIf.MathCore.Log1pDivSweep5
import AsIf.MathCore.Log1pDivSweep6
import AsIf.MathCore.Log1pDivSweep7
import AsIf.MathCore.Log1pDivSweep8
import AsIf.MathCore.Log1pDivSweep9
import AsIf.MathCore.Log1pDivSweep10
import AsIf.MathCore.Log1pDivSweep11
import AsIf.MathCore.Log1pDivSweep12
import AsIf.MathCore.Log1pDivSweep13
import AsIf.MathCore.Log1pDivSweep14
import AsIf.MathCore.Log1pDivSweep15
import AsIf.MathCore.Log1pDivSweep16
import AsIf.MathCore.Log1pDivSweep17
import AsIf.MathCore.Log1pDivSweep18
import AsIf.MathCore.Log1pDivSweep19
import AsIf.MathCore.Log1pDivSweep20
import AsIf.MathCore.Log1pDivSweep21
import AsIf.MathCore.Log1pDivSweep22
import AsIf.MathCore.Log1pDivSweep23
import AsIf.MathCore.Log1pDivSweep24
import AsIf.MathCore.Log1pDivSweep25
import AsIf.MathCore.Log1pDivSweep26
import AsIf.MathCore.Log1pDivSweep27
import AsIf.MathCore.Log1pDivSweep28
import AsIf.MathCore.Log1pDivSweep29
import AsIf.MathCore.Log1pDivSweep30
import AsIf.MathCore.Log1pDivSweep31
import AsIf.MathCore.Log1pDivSweep32
import AsIf.MathCore.Log1pDivSweep33
import AsIf.MathCore.Log1pDivSweep34
import AsIf.MathCore.Log1pDivSweep35
import AsIf.MathCore.Log1pDivPoints1
import AsIf.MathCore.Log1pDivPoints2
import AsIf.MathCore.Log1pDivPoints3
import AsIf.MathCore.Log1pDivPoints4
import AsIf.MathCore.Log1pDivPoints5
import AsIf.MathCore.Log1pDivPoints6
import AsIf.MathCore.Log1pDivPoints7
import AsIf.MathCore.Log1pDivPoints8
import AsIf.MathCore.Log1pDivPoints9
import AsIf.MathCore.Log1pDivPoints10

/-! All sweeps and points of the function. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000

/-- The sweep of a run, and the inputs that it skips. -/
def Run.Ok (d : Run) : Prop := d.r.part d.make 0 d.r.count = true ∧ d.points 0 d.r.skip.length = true

theorem pos102_ok : ∀ d ∈ pos102, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run0_clear, run0_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos103_ok : ∀ d ∈ pos103, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run2_clear, run2_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos104_ok : ∀ d ∈ pos104, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run4_clear, run4_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos105_ok : ∀ d ∈ pos105, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run6_clear, run6_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos106_ok : ∀ d ∈ pos106, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run8_clear, run8_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos107_ok : ∀ d ∈ pos107, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run10_clear, run10_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos108_ok : ∀ d ∈ pos108, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run12_clear, run12_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos109_ok : ∀ d ∈ pos109, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run14_clear, run14_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos110_ok : ∀ d ∈ pos110, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run16_clear, run16_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos111_ok : ∀ d ∈ pos111, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run18_clear, run18_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos112_ok : ∀ d ∈ pos112, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run20_clear, run20_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos113_ok : ∀ d ∈ pos113, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run22_clear, run22_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos114_ok : ∀ d ∈ pos114, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run24_clear, run24_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos115_ok : ∀ d ∈ pos115, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run26_clear, run26_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos116_ok : ∀ d ∈ pos116, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run28_clear, run28_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos117_ok : ∀ d ∈ pos117, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run30_clear, run30_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos118_ok : ∀ d ∈ pos118, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run32_clear, run32_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos119_ok : ∀ d ∈ pos119, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run34_clear, run34_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos120_ok : ∀ d ∈ pos120, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run36_clear, run36_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos121_ok : ∀ d ∈ pos121, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run38_clear, run38_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos122_ok : ∀ d ∈ pos122, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run40_clear, run40_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos123_ok : ∀ d ∈ pos123, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run42_clear, run42_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos124_ok : ∀ d ∈ pos124, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run44_clear, run44_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos125_ok : ∀ d ∈ pos125, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run47_clear, run47_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run48_clear, run48_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos126_ok : ∀ d ∈ pos126, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run51_clear, run51_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run52_clear, run52_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos127_ok : ∀ d ∈ pos127, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run81_clear, run81_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos128_ok : ∀ d ∈ pos128, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run82_clear, run82_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run83_clear, run83_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos129_ok : ∀ d ∈ pos129, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run84_clear, run84_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run85_clear, run85_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos130_ok : ∀ d ∈ pos130, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run86_clear, run86_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run87_clear, run87_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos131_ok : ∀ d ∈ pos131, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run88_clear, run88_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run89_clear, run89_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run90_clear, run90_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run91_clear, run91_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run92_clear, run92_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run93_clear, run93_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩
theorem pos132_ok : ∀ d ∈ pos132, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run94_clear, run94_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run95_clear, run95_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos133_ok : ∀ d ∈ pos133, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run96_clear, run96_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run97_clear, run97_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos134_ok : ∀ d ∈ pos134, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run98_clear, run98_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run99_clear, run99_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos135_ok : ∀ d ∈ pos135, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run100_clear, run100_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run101_clear, run101_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos136_ok : ∀ d ∈ pos136, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run102_clear, run102_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run103_clear, run103_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem pos137_ok : ∀ d ∈ pos137, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run104_clear, run104_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos138_ok : ∀ d ∈ pos138, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run105_clear, run105_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos139_ok : ∀ d ∈ pos139, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run106_clear, run106_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos140_ok : ∀ d ∈ pos140, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run107_clear, run107_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos141_ok : ∀ d ∈ pos141, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run108_clear, run108_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos142_ok : ∀ d ∈ pos142, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run109_clear, run109_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos143_ok : ∀ d ∈ pos143, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run110_clear, run110_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos144_ok : ∀ d ∈ pos144, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run111_clear, run111_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos145_ok : ∀ d ∈ pos145, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run112_clear, run112_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos146_ok : ∀ d ∈ pos146, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run113_clear, run113_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos147_ok : ∀ d ∈ pos147, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run114_clear, run114_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos148_ok : ∀ d ∈ pos148, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run115_clear, run115_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos149_ok : ∀ d ∈ pos149, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run116_clear, run116_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos150_ok : ∀ d ∈ pos150, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run117_clear, run117_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos151_ok : ∀ d ∈ pos151, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run118_clear, run118_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos152_ok : ∀ d ∈ pos152, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run119_clear, run119_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos153_ok : ∀ d ∈ pos153, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run120_clear, run120_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos154_ok : ∀ d ∈ pos154, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run121_clear, run121_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos155_ok : ∀ d ∈ pos155, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run122_clear, run122_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos156_ok : ∀ d ∈ pos156, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run123_clear, run123_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos157_ok : ∀ d ∈ pos157, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run124_clear, run124_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos158_ok : ∀ d ∈ pos158, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run125_clear, run125_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos159_ok : ∀ d ∈ pos159, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run126_clear, run126_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos160_ok : ∀ d ∈ pos160, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run127_clear, run127_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos161_ok : ∀ d ∈ pos161, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run128_clear, run128_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos162_ok : ∀ d ∈ pos162, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run129_clear, run129_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos163_ok : ∀ d ∈ pos163, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run130_clear, run130_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos164_ok : ∀ d ∈ pos164, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run131_clear, run131_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos165_ok : ∀ d ∈ pos165, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run132_clear, run132_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos166_ok : ∀ d ∈ pos166, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run133_clear, run133_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos167_ok : ∀ d ∈ pos167, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run134_clear, run134_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos168_ok : ∀ d ∈ pos168, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run135_clear, run135_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos169_ok : ∀ d ∈ pos169, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run136_clear, run136_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos170_ok : ∀ d ∈ pos170, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run137_clear, run137_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos171_ok : ∀ d ∈ pos171, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run138_clear, run138_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos172_ok : ∀ d ∈ pos172, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run139_clear, run139_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run140_clear, run140_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run141_clear, run141_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩
theorem pos173_ok : ∀ d ∈ pos173, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run142_clear, run142_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos174_ok : ∀ d ∈ pos174, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run143_clear, run143_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos175_ok : ∀ d ∈ pos175, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run144_clear, run144_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos176_ok : ∀ d ∈ pos176, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run145_clear, run145_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos177_ok : ∀ d ∈ pos177, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run146_clear, run146_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos178_ok : ∀ d ∈ pos178, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run147_clear, run147_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos179_ok : ∀ d ∈ pos179, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run148_clear, run148_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos180_ok : ∀ d ∈ pos180, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run149_clear, run149_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos181_ok : ∀ d ∈ pos181, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run150_clear, run150_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos182_ok : ∀ d ∈ pos182, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run151_clear, run151_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos183_ok : ∀ d ∈ pos183, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run152_clear, run152_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run153_clear, run153_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run154_clear, run154_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run155_clear, run155_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run156_clear, run156_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
theorem pos184_ok : ∀ d ∈ pos184, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run157_clear, run157_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos185_ok : ∀ d ∈ pos185, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run158_clear, run158_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run159_clear, run159_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run160_clear, run160_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run161_clear, run161_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
theorem pos186_ok : ∀ d ∈ pos186, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run162_clear, run162_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos187_ok : ∀ d ∈ pos187, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run163_clear, run163_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos188_ok : ∀ d ∈ pos188, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run164_clear, run164_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos189_ok : ∀ d ∈ pos189, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run165_clear, run165_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run166_clear, run166_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run167_clear, run167_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run168_clear, run168_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run169_clear, run169_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run170_clear, run170_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run171_clear, run171_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run172_clear, run172_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩
theorem pos190_ok : ∀ d ∈ pos190, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run173_clear, run173_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos191_ok : ∀ d ∈ pos191, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run174_clear, run174_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos192_ok : ∀ d ∈ pos192, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run175_clear, run175_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos193_ok : ∀ d ∈ pos193, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run176_clear, run176_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos194_ok : ∀ d ∈ pos194, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run177_clear, run177_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos195_ok : ∀ d ∈ pos195, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run178_clear, run178_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos196_ok : ∀ d ∈ pos196, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run179_clear, run179_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos197_ok : ∀ d ∈ pos197, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run180_clear, run180_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos198_ok : ∀ d ∈ pos198, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run181_clear, run181_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos199_ok : ∀ d ∈ pos199, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run182_clear, run182_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos200_ok : ∀ d ∈ pos200, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run183_clear, run183_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos201_ok : ∀ d ∈ pos201, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run184_clear, run184_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos202_ok : ∀ d ∈ pos202, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run185_clear, run185_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos203_ok : ∀ d ∈ pos203, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run186_clear, run186_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos204_ok : ∀ d ∈ pos204, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run187_clear, run187_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos205_ok : ∀ d ∈ pos205, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run188_clear, run188_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos206_ok : ∀ d ∈ pos206, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run189_clear, run189_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos207_ok : ∀ d ∈ pos207, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run190_clear, run190_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos208_ok : ∀ d ∈ pos208, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run191_clear, run191_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos209_ok : ∀ d ∈ pos209, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run192_clear, run192_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos210_ok : ∀ d ∈ pos210, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run193_clear, run193_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos211_ok : ∀ d ∈ pos211, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run194_clear, run194_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos212_ok : ∀ d ∈ pos212, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run195_clear, run195_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos213_ok : ∀ d ∈ pos213, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run196_clear, run196_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos214_ok : ∀ d ∈ pos214, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run197_clear, run197_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos215_ok : ∀ d ∈ pos215, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run198_clear, run198_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos216_ok : ∀ d ∈ pos216, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run199_clear, run199_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos217_ok : ∀ d ∈ pos217, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run200_clear, run200_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos218_ok : ∀ d ∈ pos218, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run201_clear, run201_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos219_ok : ∀ d ∈ pos219, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run202_clear, run202_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos220_ok : ∀ d ∈ pos220, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run203_clear, run203_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos221_ok : ∀ d ∈ pos221, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run204_clear, run204_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos222_ok : ∀ d ∈ pos222, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run205_clear, run205_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos223_ok : ∀ d ∈ pos223, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run206_clear, run206_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos224_ok : ∀ d ∈ pos224, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run207_clear, run207_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos225_ok : ∀ d ∈ pos225, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run208_clear, run208_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos226_ok : ∀ d ∈ pos226, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run209_clear, run209_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos227_ok : ∀ d ∈ pos227, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run210_clear, run210_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos228_ok : ∀ d ∈ pos228, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run211_clear, run211_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos229_ok : ∀ d ∈ pos229, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run212_clear, run212_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos230_ok : ∀ d ∈ pos230, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run213_clear, run213_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos231_ok : ∀ d ∈ pos231, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run214_clear, run214_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos232_ok : ∀ d ∈ pos232, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run215_clear, run215_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos233_ok : ∀ d ∈ pos233, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run216_clear, run216_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos234_ok : ∀ d ∈ pos234, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run217_clear, run217_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos235_ok : ∀ d ∈ pos235, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run218_clear, run218_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos236_ok : ∀ d ∈ pos236, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run219_clear, run219_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos237_ok : ∀ d ∈ pos237, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run220_clear, run220_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run221_clear, run221_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run222_clear, run222_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run223_clear, run223_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
theorem pos238_ok : ∀ d ∈ pos238, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run224_clear, run224_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos239_ok : ∀ d ∈ pos239, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run225_clear, run225_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos240_ok : ∀ d ∈ pos240, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run226_clear, run226_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos241_ok : ∀ d ∈ pos241, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run227_clear, run227_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run228_clear, run228_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run229_clear, run229_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run230_clear, run230_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
theorem pos242_ok : ∀ d ∈ pos242, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run231_clear, run231_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run232_clear, run232_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run233_clear, run233_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run234_clear, run234_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run235_clear, run235_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
theorem pos243_ok : ∀ d ∈ pos243, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run236_clear, run236_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos244_ok : ∀ d ∈ pos244, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run237_clear, run237_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos245_ok : ∀ d ∈ pos245, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run238_clear, run238_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run239_clear, run239_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run240_clear, run240_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run241_clear, run241_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
theorem pos246_ok : ∀ d ∈ pos246, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run242_clear, run242_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos247_ok : ∀ d ∈ pos247, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run243_clear, run243_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos248_ok : ∀ d ∈ pos248, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run244_clear, run244_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos249_ok : ∀ d ∈ pos249, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run245_clear, run245_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos250_ok : ∀ d ∈ pos250, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run246_clear, run246_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos251_ok : ∀ d ∈ pos251, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run247_clear, run247_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos252_ok : ∀ d ∈ pos252, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run248_clear, run248_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run249_clear, run249_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run250_clear, run250_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run251_clear, run251_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩
theorem pos253_ok : ∀ d ∈ pos253, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run252_clear, run252_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem pos254_ok : ∀ d ∈ pos254, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run253_clear, run253_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg102_ok : ∀ d ∈ neg102, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run1_clear, run1_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg103_ok : ∀ d ∈ neg103, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run3_clear, run3_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg104_ok : ∀ d ∈ neg104, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run5_clear, run5_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg105_ok : ∀ d ∈ neg105, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run7_clear, run7_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg106_ok : ∀ d ∈ neg106, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run9_clear, run9_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg107_ok : ∀ d ∈ neg107, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run11_clear, run11_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg108_ok : ∀ d ∈ neg108, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run13_clear, run13_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg109_ok : ∀ d ∈ neg109, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run15_clear, run15_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg110_ok : ∀ d ∈ neg110, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run17_clear, run17_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg111_ok : ∀ d ∈ neg111, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run19_clear, run19_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg112_ok : ∀ d ∈ neg112, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run21_clear, run21_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg113_ok : ∀ d ∈ neg113, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run23_clear, run23_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg114_ok : ∀ d ∈ neg114, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run25_clear, run25_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg115_ok : ∀ d ∈ neg115, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run27_clear, run27_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg116_ok : ∀ d ∈ neg116, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run29_clear, run29_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg117_ok : ∀ d ∈ neg117, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run31_clear, run31_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg118_ok : ∀ d ∈ neg118, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run33_clear, run33_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg119_ok : ∀ d ∈ neg119, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run35_clear, run35_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg120_ok : ∀ d ∈ neg120, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run37_clear, run37_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg121_ok : ∀ d ∈ neg121, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run39_clear, run39_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg122_ok : ∀ d ∈ neg122, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run41_clear, run41_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg123_ok : ∀ d ∈ neg123, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run43_clear, run43_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩
theorem neg124_ok : ∀ d ∈ neg124, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run45_clear, run45_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run46_clear, run46_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem neg125_ok : ∀ d ∈ neg125, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run49_clear, run49_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run50_clear, run50_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩
theorem neg126_ok : ∀ d ∈ neg126, d.Ok :=
  List.forall_mem_cons.mpr ⟨⟨run53_clear, run53_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run54_clear, run54_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run55_clear, run55_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run56_clear, run56_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run57_clear, run57_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run58_clear, run58_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run59_clear, run59_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run60_clear, run60_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run61_clear, run61_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run62_clear, run62_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run63_clear, run63_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run64_clear, run64_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run65_clear, run65_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run66_clear, run66_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run67_clear, run67_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run68_clear, run68_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run69_clear, run69_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run70_clear, run70_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run71_clear, run71_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run72_clear, run72_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run73_clear, run73_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run74_clear, run74_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run75_clear, run75_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run76_clear, run76_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run77_clear, run77_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run78_clear, run78_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run79_clear, run79_points⟩,
  List.forall_mem_cons.mpr ⟨⟨run80_clear, run80_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem above_ok : ∀ l ∈ above, ∀ d ∈ l, d.Ok :=
  List.forall_mem_cons.mpr ⟨pos102_ok,
  List.forall_mem_cons.mpr ⟨pos103_ok,
  List.forall_mem_cons.mpr ⟨pos104_ok,
  List.forall_mem_cons.mpr ⟨pos105_ok,
  List.forall_mem_cons.mpr ⟨pos106_ok,
  List.forall_mem_cons.mpr ⟨pos107_ok,
  List.forall_mem_cons.mpr ⟨pos108_ok,
  List.forall_mem_cons.mpr ⟨pos109_ok,
  List.forall_mem_cons.mpr ⟨pos110_ok,
  List.forall_mem_cons.mpr ⟨pos111_ok,
  List.forall_mem_cons.mpr ⟨pos112_ok,
  List.forall_mem_cons.mpr ⟨pos113_ok,
  List.forall_mem_cons.mpr ⟨pos114_ok,
  List.forall_mem_cons.mpr ⟨pos115_ok,
  List.forall_mem_cons.mpr ⟨pos116_ok,
  List.forall_mem_cons.mpr ⟨pos117_ok,
  List.forall_mem_cons.mpr ⟨pos118_ok,
  List.forall_mem_cons.mpr ⟨pos119_ok,
  List.forall_mem_cons.mpr ⟨pos120_ok,
  List.forall_mem_cons.mpr ⟨pos121_ok,
  List.forall_mem_cons.mpr ⟨pos122_ok,
  List.forall_mem_cons.mpr ⟨pos123_ok,
  List.forall_mem_cons.mpr ⟨pos124_ok,
  List.forall_mem_cons.mpr ⟨pos125_ok,
  List.forall_mem_cons.mpr ⟨pos126_ok,
  List.forall_mem_cons.mpr ⟨pos127_ok,
  List.forall_mem_cons.mpr ⟨pos128_ok,
  List.forall_mem_cons.mpr ⟨pos129_ok,
  List.forall_mem_cons.mpr ⟨pos130_ok,
  List.forall_mem_cons.mpr ⟨pos131_ok,
  List.forall_mem_cons.mpr ⟨pos132_ok,
  List.forall_mem_cons.mpr ⟨pos133_ok,
  List.forall_mem_cons.mpr ⟨pos134_ok,
  List.forall_mem_cons.mpr ⟨pos135_ok,
  List.forall_mem_cons.mpr ⟨pos136_ok,
  List.forall_mem_cons.mpr ⟨pos137_ok,
  List.forall_mem_cons.mpr ⟨pos138_ok,
  List.forall_mem_cons.mpr ⟨pos139_ok,
  List.forall_mem_cons.mpr ⟨pos140_ok,
  List.forall_mem_cons.mpr ⟨pos141_ok,
  List.forall_mem_cons.mpr ⟨pos142_ok,
  List.forall_mem_cons.mpr ⟨pos143_ok,
  List.forall_mem_cons.mpr ⟨pos144_ok,
  List.forall_mem_cons.mpr ⟨pos145_ok,
  List.forall_mem_cons.mpr ⟨pos146_ok,
  List.forall_mem_cons.mpr ⟨pos147_ok,
  List.forall_mem_cons.mpr ⟨pos148_ok,
  List.forall_mem_cons.mpr ⟨pos149_ok,
  List.forall_mem_cons.mpr ⟨pos150_ok,
  List.forall_mem_cons.mpr ⟨pos151_ok,
  List.forall_mem_cons.mpr ⟨pos152_ok,
  List.forall_mem_cons.mpr ⟨pos153_ok,
  List.forall_mem_cons.mpr ⟨pos154_ok,
  List.forall_mem_cons.mpr ⟨pos155_ok,
  List.forall_mem_cons.mpr ⟨pos156_ok,
  List.forall_mem_cons.mpr ⟨pos157_ok,
  List.forall_mem_cons.mpr ⟨pos158_ok,
  List.forall_mem_cons.mpr ⟨pos159_ok,
  List.forall_mem_cons.mpr ⟨pos160_ok,
  List.forall_mem_cons.mpr ⟨pos161_ok,
  List.forall_mem_cons.mpr ⟨pos162_ok,
  List.forall_mem_cons.mpr ⟨pos163_ok,
  List.forall_mem_cons.mpr ⟨pos164_ok,
  List.forall_mem_cons.mpr ⟨pos165_ok,
  List.forall_mem_cons.mpr ⟨pos166_ok,
  List.forall_mem_cons.mpr ⟨pos167_ok,
  List.forall_mem_cons.mpr ⟨pos168_ok,
  List.forall_mem_cons.mpr ⟨pos169_ok,
  List.forall_mem_cons.mpr ⟨pos170_ok,
  List.forall_mem_cons.mpr ⟨pos171_ok,
  List.forall_mem_cons.mpr ⟨pos172_ok,
  List.forall_mem_cons.mpr ⟨pos173_ok,
  List.forall_mem_cons.mpr ⟨pos174_ok,
  List.forall_mem_cons.mpr ⟨pos175_ok,
  List.forall_mem_cons.mpr ⟨pos176_ok,
  List.forall_mem_cons.mpr ⟨pos177_ok,
  List.forall_mem_cons.mpr ⟨pos178_ok,
  List.forall_mem_cons.mpr ⟨pos179_ok,
  List.forall_mem_cons.mpr ⟨pos180_ok,
  List.forall_mem_cons.mpr ⟨pos181_ok,
  List.forall_mem_cons.mpr ⟨pos182_ok,
  List.forall_mem_cons.mpr ⟨pos183_ok,
  List.forall_mem_cons.mpr ⟨pos184_ok,
  List.forall_mem_cons.mpr ⟨pos185_ok,
  List.forall_mem_cons.mpr ⟨pos186_ok,
  List.forall_mem_cons.mpr ⟨pos187_ok,
  List.forall_mem_cons.mpr ⟨pos188_ok,
  List.forall_mem_cons.mpr ⟨pos189_ok,
  List.forall_mem_cons.mpr ⟨pos190_ok,
  List.forall_mem_cons.mpr ⟨pos191_ok,
  List.forall_mem_cons.mpr ⟨pos192_ok,
  List.forall_mem_cons.mpr ⟨pos193_ok,
  List.forall_mem_cons.mpr ⟨pos194_ok,
  List.forall_mem_cons.mpr ⟨pos195_ok,
  List.forall_mem_cons.mpr ⟨pos196_ok,
  List.forall_mem_cons.mpr ⟨pos197_ok,
  List.forall_mem_cons.mpr ⟨pos198_ok,
  List.forall_mem_cons.mpr ⟨pos199_ok,
  List.forall_mem_cons.mpr ⟨pos200_ok,
  List.forall_mem_cons.mpr ⟨pos201_ok,
  List.forall_mem_cons.mpr ⟨pos202_ok,
  List.forall_mem_cons.mpr ⟨pos203_ok,
  List.forall_mem_cons.mpr ⟨pos204_ok,
  List.forall_mem_cons.mpr ⟨pos205_ok,
  List.forall_mem_cons.mpr ⟨pos206_ok,
  List.forall_mem_cons.mpr ⟨pos207_ok,
  List.forall_mem_cons.mpr ⟨pos208_ok,
  List.forall_mem_cons.mpr ⟨pos209_ok,
  List.forall_mem_cons.mpr ⟨pos210_ok,
  List.forall_mem_cons.mpr ⟨pos211_ok,
  List.forall_mem_cons.mpr ⟨pos212_ok,
  List.forall_mem_cons.mpr ⟨pos213_ok,
  List.forall_mem_cons.mpr ⟨pos214_ok,
  List.forall_mem_cons.mpr ⟨pos215_ok,
  List.forall_mem_cons.mpr ⟨pos216_ok,
  List.forall_mem_cons.mpr ⟨pos217_ok,
  List.forall_mem_cons.mpr ⟨pos218_ok,
  List.forall_mem_cons.mpr ⟨pos219_ok,
  List.forall_mem_cons.mpr ⟨pos220_ok,
  List.forall_mem_cons.mpr ⟨pos221_ok,
  List.forall_mem_cons.mpr ⟨pos222_ok,
  List.forall_mem_cons.mpr ⟨pos223_ok,
  List.forall_mem_cons.mpr ⟨pos224_ok,
  List.forall_mem_cons.mpr ⟨pos225_ok,
  List.forall_mem_cons.mpr ⟨pos226_ok,
  List.forall_mem_cons.mpr ⟨pos227_ok,
  List.forall_mem_cons.mpr ⟨pos228_ok,
  List.forall_mem_cons.mpr ⟨pos229_ok,
  List.forall_mem_cons.mpr ⟨pos230_ok,
  List.forall_mem_cons.mpr ⟨pos231_ok,
  List.forall_mem_cons.mpr ⟨pos232_ok,
  List.forall_mem_cons.mpr ⟨pos233_ok,
  List.forall_mem_cons.mpr ⟨pos234_ok,
  List.forall_mem_cons.mpr ⟨pos235_ok,
  List.forall_mem_cons.mpr ⟨pos236_ok,
  List.forall_mem_cons.mpr ⟨pos237_ok,
  List.forall_mem_cons.mpr ⟨pos238_ok,
  List.forall_mem_cons.mpr ⟨pos239_ok,
  List.forall_mem_cons.mpr ⟨pos240_ok,
  List.forall_mem_cons.mpr ⟨pos241_ok,
  List.forall_mem_cons.mpr ⟨pos242_ok,
  List.forall_mem_cons.mpr ⟨pos243_ok,
  List.forall_mem_cons.mpr ⟨pos244_ok,
  List.forall_mem_cons.mpr ⟨pos245_ok,
  List.forall_mem_cons.mpr ⟨pos246_ok,
  List.forall_mem_cons.mpr ⟨pos247_ok,
  List.forall_mem_cons.mpr ⟨pos248_ok,
  List.forall_mem_cons.mpr ⟨pos249_ok,
  List.forall_mem_cons.mpr ⟨pos250_ok,
  List.forall_mem_cons.mpr ⟨pos251_ok,
  List.forall_mem_cons.mpr ⟨pos252_ok,
  List.forall_mem_cons.mpr ⟨pos253_ok,
  List.forall_mem_cons.mpr ⟨pos254_ok,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem below_ok : ∀ l ∈ below, ∀ d ∈ l, d.Ok :=
  List.forall_mem_cons.mpr ⟨neg102_ok,
  List.forall_mem_cons.mpr ⟨neg103_ok,
  List.forall_mem_cons.mpr ⟨neg104_ok,
  List.forall_mem_cons.mpr ⟨neg105_ok,
  List.forall_mem_cons.mpr ⟨neg106_ok,
  List.forall_mem_cons.mpr ⟨neg107_ok,
  List.forall_mem_cons.mpr ⟨neg108_ok,
  List.forall_mem_cons.mpr ⟨neg109_ok,
  List.forall_mem_cons.mpr ⟨neg110_ok,
  List.forall_mem_cons.mpr ⟨neg111_ok,
  List.forall_mem_cons.mpr ⟨neg112_ok,
  List.forall_mem_cons.mpr ⟨neg113_ok,
  List.forall_mem_cons.mpr ⟨neg114_ok,
  List.forall_mem_cons.mpr ⟨neg115_ok,
  List.forall_mem_cons.mpr ⟨neg116_ok,
  List.forall_mem_cons.mpr ⟨neg117_ok,
  List.forall_mem_cons.mpr ⟨neg118_ok,
  List.forall_mem_cons.mpr ⟨neg119_ok,
  List.forall_mem_cons.mpr ⟨neg120_ok,
  List.forall_mem_cons.mpr ⟨neg121_ok,
  List.forall_mem_cons.mpr ⟨neg122_ok,
  List.forall_mem_cons.mpr ⟨neg123_ok,
  List.forall_mem_cons.mpr ⟨neg124_ok,
  List.forall_mem_cons.mpr ⟨neg125_ok,
  List.forall_mem_cons.mpr ⟨neg126_ok,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end AsIf.Log1pDiv
