import AsIf.GPU.PTX64.HeapStart
import AsIf.Machine.Math64.AtanSide
import AsIf.Machine.Math64.HyperSide
import AsIf.Machine.Math64.LimbCalls
import AsIf.Machine.Math64.LnSide
import AsIf.Machine.Math64.SeriesCalls
import AsIf.Machine.Math64.TanSide

/-!
The contracts of the PTX functions with a heap, `HSpecs.F`. They are the contracts of the CPU
functions with the registers of Calls64.lean. The arguments that are addresses, by their numbers,
have to be multiples of 8. A contract says nothing about the text before `F` is proved.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine AsIf.Math64

ptx_hspec asif_m64_more [] := Machine.More.callee
ptx_hspec_block asif_m64_limbs [] := Machine.Limbs.callee
ptx_hspec asif_m64_free [] := Machine.Free.callee
ptx_hspec asif_m64_copy [0, 1] := Machine.Copy.callee
ptx_hspec asif_m64_mul_limb [0] := Machine.MulLimb.callee
ptx_hspec asif_m64_div_limb [0] := Machine.DivLimb.callee
ptx_hspec asif_m64_add [0, 1] := Machine.Add.callee
ptx_hspec asif_m64_sub [0, 1] := Machine.Sub.callee
ptx_hspec asif_m64_shr [0] := Machine.Shr.callee
ptx_hspec asif_m64_mul [0, 1, 2] := Machine.Mul.callee
ptx_hspec asif_m64_part [0, 1] := Machine.Part.callee
ptx_hspec asif_m64_whole [0] := Machine.Whole.callee
ptx_hspec asif_m64_order [0, 1] := Machine.Order.callee
ptx_hspec asif_m64_arctan [0] := Machine.Arctan.callee
ptx_hspec asif_m64_pi [0] := Machine.Pi.callee
ptx_hspec asif_m64_tail [0, 1] := Machine.Tail.callee
ptx_hspec asif_m64_cos_rest [0, 1] := Machine.CosRest.callee
ptx_hspec asif_m64_sin_rest [0, 1] := Machine.SinRest.callee
ptx_hspec asif_m64_angle_side [1] := Machine.AngleSide.callee
ptx_hspec asif_m64_sinpi_side [] := Machine.SinpiSide.callee
ptx_hspec asif_m64_quarter [0] := Machine.Quarter.callee
ptx_hspec asif_m64_trig_side [] := Machine.TrigSide.callee
ptx_hspec asif_m64_atan2_side [] := Machine.Atan2Side.callee
ptx_hspec asif_m64_ln_two_sum [0] := Machine.LnTwoSum.callee
ptx_hspec asif_m64_ln_two [0] := Machine.LnTwo.callee
ptx_hspec asif_m64_ln_split [0] := Machine.LnSplit.callee
ptx_hspec asif_m64_exp_limbs [0, 1] := Machine.ExpLimbs.callee
ptx_hspec asif_m64_hyper_side [] := Machine.HyperSide.callee
ptx_hspec asif_m64_atanpi_side [] := Machine.AtanpiSide.callee
ptx_hspec asif_m64_two_atanh [0] := Machine.TwoAtanh.callee
ptx_hspec asif_m64_ln_ratio [0] := Machine.LnRatio.callee
ptx_hspec asif_m64_ln_mantissa [0] := Machine.LnMantissa.callee
ptx_hspec asif_m64_ln_term [0, 1, 2] := Machine.LnTerm.callee
ptx_hspec asif_m64_ln_try [] := Machine.LnTry.callee
ptx_hspec asif_m64_ratio_side [1] := Machine.RatioSide.callee
ptx_hspec asif_m64_tan_side [] := Machine.TanSide.callee
ptx_hspec asif_m64_tanpi_side [] := Machine.TanpiSide.callee

/-- `asif_m64_limbs` gives an address that all the others take. -/
theorem HSpecs.limbs_aligned {args vs : List W64} {h h' : Heap}
    (p : HSpecs.asif_m64_limbs.post args h vs h') : (vs.getD 0 0#64).toNat % 8 = 0 := p.2.1

/-- `asif_m64_copy` wants both addresses to be multiples of 8. -/
theorem HSpecs.copy_aligned {r a n : W64} {h : Heap} (p : HSpecs.asif_m64_copy.pre [r, a, n] h) :
    r.toNat % 8 = 0 ∧ a.toNat % 8 = 0 := ⟨p.2.1, p.2.2.1⟩

end AsIf.GPU.PTX64
