import AsIf.MathCore.Source
import AsIf.MathCore.AlgTools

/-! The parts of `as_if_trigammaf_cr`. -/

namespace AsIf.Trigamma
open MathCore EFT EFT.Lane

/-- One step of the recurrence: the sum so far and the argument. -/
def step (s : DF × DF) : DF × DF :=
  (asif_df_add s.1 (asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_mul s.2 s.2)), asif_df_add_f s.2 0x3f800000#32)

def more (s : DF × DF) : Bool := flt s.2.hi 0x41200000#32

/-- The polynomial in `inv2`, after `1/x + 1/(2*x^2)`. -/
def poly (inv2 : DF) : DF :=
  let w := inv2.hi
  let t := fmaf w (fmaf w (fmaf w 0x3f955555#32 0xbe819608#32) 0x3d9b13b1#32) 0xbd088889#32
  let p := asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ (fmul w t)
  let p := asif_df_add ⟨0xbd088889#32, 0x30888889#32⟩ (asif_df_mul p inv2)
  asif_df_add ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (asif_df_mul p inv2)

/-- The Stirling series. -/
def series (x : DF) : DF :=
  let invx := asif_df_div ⟨0x3f800000#32, 0#32⟩ x
  let inv2 := asif_df_mul invx invx
  asif_df_add (asif_df_add invx (asif_df_mul_f inv2 0x3f000000#32)) (asif_df_mul (asif_df_mul inv2 invx) (poly inv2))

theorem ge1_eq (x : DF) : asif_trigamma_ge1_df x =
    let s := (whileLoop more step 64 (⟨0#32, 0#32⟩, x)).getD default
    asif_df_add s.1 (series s.2) := rfl

end AsIf.Trigamma
