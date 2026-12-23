import AsIf.MathCore.Log1mexpMain

/-! The error of `x^2/24 - x^4/2880 + x^6/181440 - x/2` in the arithmetic of `log1mexpf`, for `|x| ≤ 1/16`, in units of `2^-160`. -/

namespace AsIf.Log1mexp
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Alg Hyp

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The operations of `small`. The argument is in register 0, and `-x/2`, which is exact, in register 1. The result is in registers 40 and
42. -/
def smallOps : List Op := [
  .const 0x36b8ef1d#32, .const 0xb9b60b61#32, .mul 0 0, .neg 4, .fused 0 0 5, .fused 4 2 3,
  .mul 4 7, .neg 8, .fused 4 7 9, .fused 6 7 10, .add 8 11, .sub 12 8, .sub 11 13,
  .const 0x3d2aaaab#32, .const 0xb0aaaaab#32, .twoSum 15 12, .twoSum 16 14, .add 18 19, .add 17 21, .sub 22 17, .sub 21 23,
  .add 24 20, .add 22 25, .sub 26 22, .sub 25 27,
  .mul 26 4, .neg 29, .fused 26 4 30, .fused 28 4 31, .fused 26 6 32, .add 29 33, .sub 34 29, .sub 33 35,
  .twoSum 34 1, .add 38 36, .add 37 39, .sub 40 37, .sub 39 41]

theorem small_eq (x : W) : small x = ⟨get (run smallOps [x, fmul 0xbf000000#32 x]) 40, get (run smallOps [x, fmul 0xbf000000#32 x]) 42⟩ := by
  unfold small
  rw [show fdiv 0x3f800000#32 0x48313000#32 = 0x36b8ef1d#32 by decide +kernel,
    show fdiv (fneg 0x3f800000#32) 0x45340000#32 = 0xb9b60b61#32 by decide +kernel, show fneg 0x3f000000#32 = 0xbf000000#32 by decide]
  dsimp only
  generalize fmul 0xbf000000#32 x = u
  have h := steps_run (p := smallOps) (l := [x, u]) (by rw [show [x, u].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [x, u] i = get (run smallOps [x, u]) i := (get_run smallOps (l := [x, u]) lt).symm
  have h0 : x = _ := old 0 (by decide)
  have h1 : u = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := smallOps) (l := [x, u])
  rw [show [x, u].length = 2 from rfl] at h c
  generalize run smallOps [x, u] = R at *
  subst h0 h1
  simp only [smallOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [smallOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add_f, asif_df_add, asif_df_mul, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, h]

/-- The coefficients of the polynomial without `-x/2`, in units of `2^-100`. -/
def smallCoeffs : List Int := [0, 0, 2^100/24, 0, -(2^100/2880), 0, 2^100/181440]

noncomputable def smallOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 40).size (2^156) && Nat.ble (at' ms 42).size (2^132) &&
  gapOk T gap ms 40 42 ((at' ms 1).add (horner T (at' ms 0) smallCoeffs))

theorem small_analysis : analyze (2^90) smallOps [(0, 2^156), (0, 2^155)] (smallOk (2^90) (17*2^106)) = true := by decide +kernel

/-- For `|x| ≤ 1/16`, with `u = -x/2`. -/
theorem small_near {x : W} (h : Inside [x, fmul 0xbf000000#32 x] [(0, 2^156), (0, 2^155)]) :
    finite (small x).hi ∧ finite (small x).lo ∧ Within (rv (small x).hi*unit) (2^156 : Nat) ∧ Within (rv (small x).lo*unit) (2^132 : Nat) ∧
      Within ((rv (small x).hi + rv (small x).lo - (rv (fmul 0xbf000000#32 x) + series smallCoeffs (rv x)))*unit) (17*2^106 : Nat) := by
  rw [small_eq]
  generalize fmul 0xbf000000#32 x = u at *
  dsimp only at h ⊢
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound small_analysis (by decide) h
  simp only [smallOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have a1 := (f.2 1).2
  rw [get_run smallOps (by simp)] at a0 a1
  exact ⟨(f.2 40).1, (f.2 42).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (Model.add_sound a1 (horner_sound bd _ a0 smallCoeffs)) ok.2⟩

end AsIf.Log1mexp
