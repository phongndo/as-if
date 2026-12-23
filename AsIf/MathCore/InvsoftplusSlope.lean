import AsIf.MathCore.InvsoftplusMain

/-! The error of the short series of `log(1 + t)`, for `|t| ≤ 1/64`, in units of `2^-160`. -/

namespace AsIf.Invsoftplus
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Alg Hyp

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The operations of `slope t * t`. The argument is in registers 0 and 1, the result in registers 79 and 81. -/
def slopeOps : List Op := [
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 2 3, .const 0x3e4ccccd#32, .fused 0 4 5,
  .const 0x00000000#32, .mul 6 0, .neg 8, .fused 6 0 9, .fused 7 0 10, .add 8 11, .sub 12 8, .sub 11 13,
  .const 0xbe800000#32, .twoSum 12 15, .add 17 14, .add 16 18, .sub 19 16, .sub 18 20,
  .mul 19 0, .neg 22, .fused 19 0 23, .fused 21 0 24, .fused 19 1 25, .add 22 26, .sub 27 22, .sub 26 28,
  .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .twoSum 27 30, .twoSum 29 31, .add 33 34, .add 32 36, .sub 37 32, .sub 36 38,
  .add 39 35, .add 37 40, .sub 41 37, .sub 40 42,
  .mul 41 0, .neg 44, .fused 41 0 45, .fused 43 0 46, .fused 41 1 47, .add 44 48, .sub 49 44, .sub 48 50,
  .const 0xbf000000#32, .twoSum 49 52, .add 54 51, .add 53 55, .sub 56 53, .sub 55 57,
  .mul 56 0, .neg 59, .fused 56 0 60, .fused 58 0 61, .fused 56 1 62, .add 59 63, .sub 64 59, .sub 63 65,
  .const 0x3f800000#32, .twoSum 64 67, .add 69 66, .add 68 70, .sub 71 68, .sub 70 72,
  .mul 71 0, .neg 74, .fused 71 0 75, .fused 73 0 76, .fused 71 1 77, .add 74 78, .sub 79 74, .sub 78 80]

theorem slope_eq (z : DF) : asif_df_mul (slope z) z =
    ⟨get (run slopeOps [z.hi, z.lo]) 79, get (run slopeOps [z.hi, z.lo]) 81⟩ := by
  obtain ⟨a, b⟩ := z
  unfold slope
  rw [show fneg 0x3e2aaaab#32 = 0xbe2aaaab#32 by decide, show fneg 0x3e800000#32 = 0xbe800000#32 by decide,
    show fneg 0x3f000000#32 = 0xbf000000#32 by decide]
  dsimp only
  have h := steps_run (p := slopeOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run slopeOps [a, b]) i := (get_run slopeOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := slopeOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run slopeOps [a, b] = R at *
  subst h0 h1
  simp only [slopeOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add_f, asif_df_add, asif_df_mul, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, h]

noncomputable def slopeOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 79).size (2^155) && Nat.ble (at' ms 81).size (2^131) &&
  gapOk T gap ms 79 81 (horner T ((at' ms 0).add (at' ms 1)) Logf.coeffs)

theorem slope_analysis : analyze (2^90) slopeOps [(0, 2^154), (0, 2^130)] (slopeOk (2^90) (2^111)) = true := by decide +kernel

theorem slope_near {z : DF} (h : Inside [z.hi, z.lo] [(0, 2^154), (0, 2^130)]) :
    finite (asif_df_mul (slope z) z).hi ∧ finite (asif_df_mul (slope z) z).lo ∧
      Within (rv (asif_df_mul (slope z) z).hi*unit) (2^155 : Nat) ∧ Within (rv (asif_df_mul (slope z) z).lo*unit) (2^131 : Nat) ∧
      Within ((rv (asif_df_mul (slope z) z).hi + rv (asif_df_mul (slope z) z).lo - series Logf.coeffs (rv z.hi + rv z.lo))*unit)
        (2^111 : Nat) := by
  rw [slope_eq]
  obtain ⟨a, b⟩ := z
  dsimp only at h ⊢
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound slope_analysis (by decide) h
  simp only [slopeOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run slopeOps (by simp)] at a0 b0
  exact ⟨(f.2 79).1, (f.2 81).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) Logf.coeffs) ok.2⟩

end AsIf.Invsoftplus
