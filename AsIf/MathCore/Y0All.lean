import AsIf.MathCore.Y0Below
import AsIf.MathCore.Y0Sweep1
import AsIf.MathCore.Y0Sweep2
import AsIf.MathCore.Y0Sweep3
import AsIf.MathCore.Y0Sweep4
import AsIf.MathCore.Y0Sweep5
import AsIf.MathCore.Y0Sweep6
import AsIf.MathCore.Y0Sweep7
import AsIf.MathCore.Y0Sweep8
import AsIf.MathCore.Y0Sweep9
import AsIf.MathCore.Y0Sweep10
import AsIf.MathCore.Y0Sweep11
import AsIf.MathCore.Y0Sweep12
import AsIf.MathCore.Y0Sweep13
import AsIf.MathCore.Y0Sweep14
import AsIf.MathCore.Y0Sweep15
import AsIf.MathCore.Y0Sweep16
import AsIf.MathCore.Y0Sweep17
import AsIf.MathCore.Y0Sweep18
import AsIf.MathCore.Y0Sweep19
import AsIf.MathCore.Y0Sweep20
import AsIf.MathCore.Y0Sweep21
import AsIf.MathCore.Y0Sweep22
import AsIf.MathCore.Y0Sweep23
import AsIf.MathCore.Y0Sweep24
import AsIf.MathCore.Y0Sweep25
import AsIf.MathCore.Y0Sweep26
import AsIf.MathCore.Y0Sweep27
import AsIf.MathCore.Y0Sweep28
import AsIf.MathCore.Y0Sweep29
import AsIf.MathCore.Y0Sweep30
import AsIf.MathCore.Y0Sweep31
import AsIf.MathCore.Y0Sweep32
import AsIf.MathCore.Y0Sweep33
import AsIf.MathCore.Y0Sweep34
import AsIf.MathCore.Y0Sweep35
import AsIf.MathCore.Y0Sweep36
import AsIf.MathCore.Y0Sweep37
import AsIf.MathCore.Y0Sweep38
import AsIf.MathCore.Y0Sweep39
import AsIf.MathCore.Y0Sweep40
import AsIf.MathCore.Y0Sweep41
import AsIf.MathCore.Y0Sweep42
import AsIf.MathCore.Y0Sweep43
import AsIf.MathCore.Y0Sweep44
import AsIf.MathCore.Y0Sweep45

/-! All checks of `y0f`. -/

namespace AsIf.Y0
open MathCore BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem hard_far : Run.hardOk true false Run.exact0 ASIF_HARD_Y0 := by unfold Run.hardOk; decide +kernel

theorem swept : ∀ e ≤ 124, ∀ p < 32, Swept false (cut e ds0) deepFar e p := fun e he =>
  if h : e < 1 then sweeps1 e (by omega) h else
  if h : e < 2 then sweeps2 e (by omega) h else
  if h : e < 3 then sweeps3 e (by omega) h else
  if h : e < 5 then sweeps4 e (by omega) h else
  if h : e < 7 then sweeps5 e (by omega) h else
  if h : e < 10 then sweeps6 e (by omega) h else
  if h : e < 13 then sweeps7 e (by omega) h else
  if h : e < 16 then sweeps8 e (by omega) h else
  if h : e < 19 then sweeps9 e (by omega) h else
  if h : e < 22 then sweeps10 e (by omega) h else
  if h : e < 25 then sweeps11 e (by omega) h else
  if h : e < 28 then sweeps12 e (by omega) h else
  if h : e < 31 then sweeps13 e (by omega) h else
  if h : e < 34 then sweeps14 e (by omega) h else
  if h : e < 37 then sweeps15 e (by omega) h else
  if h : e < 40 then sweeps16 e (by omega) h else
  if h : e < 43 then sweeps17 e (by omega) h else
  if h : e < 46 then sweeps18 e (by omega) h else
  if h : e < 49 then sweeps19 e (by omega) h else
  if h : e < 52 then sweeps20 e (by omega) h else
  if h : e < 55 then sweeps21 e (by omega) h else
  if h : e < 58 then sweeps22 e (by omega) h else
  if h : e < 61 then sweeps23 e (by omega) h else
  if h : e < 64 then sweeps24 e (by omega) h else
  if h : e < 67 then sweeps25 e (by omega) h else
  if h : e < 70 then sweeps26 e (by omega) h else
  if h : e < 73 then sweeps27 e (by omega) h else
  if h : e < 76 then sweeps28 e (by omega) h else
  if h : e < 79 then sweeps29 e (by omega) h else
  if h : e < 82 then sweeps30 e (by omega) h else
  if h : e < 85 then sweeps31 e (by omega) h else
  if h : e < 88 then sweeps32 e (by omega) h else
  if h : e < 91 then sweeps33 e (by omega) h else
  if h : e < 94 then sweeps34 e (by omega) h else
  if h : e < 97 then sweeps35 e (by omega) h else
  if h : e < 100 then sweeps36 e (by omega) h else
  if h : e < 103 then sweeps37 e (by omega) h else
  if h : e < 106 then sweeps38 e (by omega) h else
  if h : e < 109 then sweeps39 e (by omega) h else
  if h : e < 112 then sweeps40 e (by omega) h else
  if h : e < 115 then sweeps41 e (by omega) h else
  if h : e < 118 then sweeps42 e (by omega) h else
  if h : e < 121 then sweeps43 e (by omega) h else
  if h : e < 124 then sweeps44 e (by omega) h else
  sweeps45 e (by omega) (by omega)

end AsIf.Y0
