import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.LogfLink

/-!
The polynomial of `asif_lgamma_log_df_pos` for a reduced argument, compared with its series. The unit of the errors is
`2^-160`.
-/

namespace AsIf.E1
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools
open AsIf.Logf (small)
open AsIf.Logcosh (logBody)

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The operations of `logBody`. The argument is in registers 0 and 1, the result in registers 53 and 55. -/
def bodyOps : List Op := [
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 2 3, .const 0x3e4ccccd#32, .fused 0 4 5,
  .const 0xbe800000#32, .fused 0 6 7, .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .mul 15 0, .neg 18,
  .fused 15 0 19, .fused 17 0 20, .fused 15 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .const 0xbf000000#32, .twoSum 23 26, .add 28 25, .add 27 29, .sub 30 27, .sub 29 31, .mul 30 0,
  .neg 33, .fused 30 0 34, .fused 32 0 35, .fused 30 1 36, .add 33 37, .sub 38 33, .sub 37 39,
  .const 0x3f800000#32, .twoSum 38 41, .add 43 40, .add 42 44, .sub 45 42, .sub 44 46, .mul 45 0,
  .neg 48, .fused 45 0 49, .fused 47 0 50, .fused 45 1 51, .add 48 52, .sub 53 48, .sub 52 54]

theorem logBody_eq (z : DF) :
    logBody z = ⟨get (run bodyOps [z.hi, z.lo]) 53, get (run bodyOps [z.hi, z.lo]) 55⟩ := by
  obtain ⟨a, b⟩ := z
  unfold logBody
  rw [show fneg 0x3e2aaaab#32 = 0xbe2aaaab#32 by decide, show fneg 0x3e800000#32 = 0xbe800000#32 by decide,
    show fneg 0x3f000000#32 = 0xbf000000#32 by decide]
  dsimp only
  have h := steps_run (p := bodyOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run bodyOps [a, b]) i := (get_run bodyOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := bodyOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run bodyOps [a, b] = R at *
  subst h0 h1
  simp only [bodyOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [bodyOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

noncomputable def bodyOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 53).size (78*2^147) && Nat.ble (at' ms 55).size (2^130) &&
  gapOk T gap ms 53 55 (horner T ((at' ms 0).add (at' ms 1)) Logf.coeffs)

theorem body_analysis : analyze (2^90) bodyOps small (bodyOk (2^90) (5*2^108)) = true := by decide +kernel

theorem body_near {z : DF} (h : Inside [z.hi, z.lo] small) :
    finite (logBody z).hi ∧ finite (logBody z).lo ∧ Within (rv (logBody z).hi*unit) (78*2^147 : Nat) ∧
      Within (rv (logBody z).lo*unit) (2^130 : Nat) ∧
      Within ((rv (logBody z).hi + rv (logBody z).lo - LogTools.series Logf.coeffs (rv z.hi + rv z.lo))*unit) (5*2^108 : Nat) := by
  rw [logBody_eq]
  obtain ⟨a, b⟩ := z
  dsimp only at h ⊢
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound body_analysis (by decide) h
  simp only [bodyOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run bodyOps (by simp)] at a0 b0
  exact ⟨(f.2 53).1, (f.2 55).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) Logf.coeffs) ok.2⟩

end AsIf.E1
