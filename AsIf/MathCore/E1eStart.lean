import AsIf.MathCore.E1Start

/-! The starting values of the walks for `e^x*E_1(x)`. Written by a script. -/

namespace AsIf.E1e
open E1 (gOk)

/-- `2^160*G(2^37)`. -/
def yTop : Nat := 10633823966201955730776246114968379392
theorem yTop_ok : gOk (2^37) 0 4 yTop 160 160 = true := by decide +kernel

/-- `G(x)` is close to 1/2 at `x = xHalf/2^60`. -/
def xHalf : Nat := 1486214660384185487
/-- `2^90*G(x)` at this place. -/
def gHalf : Nat := 618970019642690137331917618
theorem gHalf_ok : gOk xHalf 60 160 gHalf 90 74 = true := by decide +kernel

end AsIf.E1e
