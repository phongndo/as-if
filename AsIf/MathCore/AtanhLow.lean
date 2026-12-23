import AsIf.MathCore.Atanh
import AsIf.MathCore.AsinhPoly

/-! The polynomial of `atanhf` for small inputs, computed on pairs: its operations and its error. Operations, ranges and
bounds are written by `.local/verify/arcs/emit_low.py`. -/

namespace AsIf.Atanh
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools
open AsIf.Asinh (span polyOk polyOk_sound)

set_option maxRecDepth 10000
set_option Elab.async false

/-- Registers 0 and 1 hold the argument, 83 and 85 the result. -/
def polyOps : List Op := [
  .const 0x3d8bda39#32, .const 0x3d690c3d#32, .fused 0 2 3, .const 0x3d88c9ee#32, .fused 0 4 5,
  .const 0x3d9d8767#32, .fused 0 6 7, .const 0x3dba2e99#32, .fused 0 8 9, .const 0x3de38e39#32,
  .const 0xb10e3f7c#32, .mul 0 10, .twoSum 11 13, .add 15 12, .add 14 16, .sub 17 14, .sub 16 18,
  .const 0x3e124925#32, .const 0xb1db2af9#32, .mul 17 0, .neg 22, .fused 17 0 23, .fused 19 0 24,
  .fused 17 1 25, .add 22 26, .sub 27 22, .sub 26 28, .twoSum 20 27, .twoSum 21 29, .add 31 32,
  .add 30 34, .sub 35 30, .sub 34 36, .add 37 33, .add 35 38, .sub 39 35, .sub 38 40,
  .const 0x3e4ccccd#32, .const 0xb14ccd1d#32, .mul 39 0, .neg 44, .fused 39 0 45, .fused 41 0 46,
  .fused 39 1 47, .add 44 48, .sub 49 44, .sub 48 50, .twoSum 42 49, .twoSum 43 51, .add 53 54,
  .add 52 56, .sub 57 52, .sub 56 58, .add 59 55, .add 57 60, .sub 61 57, .sub 60 62,
  .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 61 0, .neg 66, .fused 61 0 67, .fused 63 0 68,
  .fused 61 1 69, .add 66 70, .sub 71 66, .sub 70 72, .twoSum 64 71, .twoSum 65 73, .add 75 76,
  .add 74 78, .sub 79 74, .sub 78 80, .add 81 77, .add 79 82, .sub 83 79, .sub 82 84]

/-- The same with its exact residuals. -/
def polyM : List Macro := [
  .op (.const 0x3d8bda39#32), .op (.const 0x3d690c3d#32), .op (.fused 0 2 3),
  .op (.const 0x3d88c9ee#32), .op (.fused 0 4 5), .op (.const 0x3d9d8767#32), .op (.fused 0 6 7),
  .op (.const 0x3dba2e99#32), .op (.fused 0 8 9), .op (.const 0x3de38e39#32),
  .op (.const 0xb10e3f7c#32), .op (.mul 0 10), .op (.twoSum 11 13), .op (.add 15 12), .fast 14 16,
  .op (.const 0x3e124925#32), .op (.const 0xb1db2af9#32), .prod 17 0, .op (.fused 19 0 24),
  .op (.fused 17 1 25), .fast 22 26, .op (.twoSum 20 27), .op (.twoSum 21 29), .op (.add 31 32),
  .fast 30 34, .op (.add 37 33), .fast 35 38, .op (.const 0x3e4ccccd#32),
  .op (.const 0xb14ccd1d#32), .prod 39 0, .op (.fused 41 0 46), .op (.fused 39 1 47), .fast 44 48,
  .op (.twoSum 42 49), .op (.twoSum 43 51), .op (.add 53 54), .fast 52 56, .op (.add 59 55),
  .fast 57 60, .op (.const 0x3eaaaaab#32), .op (.const 0xb22aaaab#32), .prod 61 0,
  .op (.fused 63 0 68), .op (.fused 61 1 69), .fast 66 70, .op (.twoSum 64 71),
  .op (.twoSum 65 73), .op (.add 75 76), .fast 74 78, .op (.add 81 77), .fast 79 82]

theorem poly_macros : expand 2 polyM = polyOps := rfl

/-- The coefficients of the C function, in units of `2^-100`. -/
def polyCoeffs : List Int := [
  422550200076076091865598787584, 253530120045623306006208446464, 181092942899365539839406505984,
  140850065117428073237963603968, 115241089873088669561126912000, 97505675862693772603665940480,
  84668158697336785572494049280, 72124802462564231611328495616, 86564462737464954565215387648]

theorem poly_ops (t : DF) :
    poly t = ⟨get (run polyOps [t.hi, t.lo]) 83, get (run polyOps [t.hi, t.lo]) 85⟩ ∧
    poly t = asif_df_fast2sum (get (run polyOps [t.hi, t.lo]) 79) (get (run polyOps [t.hi, t.lo]) 82) := by
  obtain ⟨a, b⟩ := t
  unfold poly lowPoly
  dsimp only
  have h := steps_run (p := polyOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run polyOps [a, b]) i :=
    (get_run polyOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := polyOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run polyOps [a, b] = R at *
  subst h0 h1
  simp only [polyOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [polyOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  constructor <;> simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

/-- Ranges of the square of the input, from the top, and the error of the polynomial on each in units of `2^-52`. -/
def ranges : List (Nat × Nat × Nat) := [

  (1427247692705959881058285969449495136382746624, 45671937055626457663895981850371282180830658560, 1240),
  (1393796574908163946345982392040522594123776, 1427247692705959881058285969449495136382746624, 14),
  (1361129467683753853853498429727072845824, 1393796574908163946345982392040522594123776, 14)]

noncomputable def polyFine (p : List Macro) (r : Nat × Nat × Nat) : Bool :=
  analyzeM (2^90) p (span r.1 r.2.1) fun ms => polyOk (2^90) (r.2.2*2^108) (2^160) (2^137) 83 85 79 82
    (horner (2^90) ((at' ms 0).add (at' ms 1)) polyCoeffs) ms

theorem ranges_ok : ranges.all (polyFine polyM) = true := by decide +kernel

/-- **The error of the polynomial.** -/
theorem poly_near {L T G : Nat} (h : ∃ r ∈ ranges, r.1 = L ∧ r.2.1 = T ∧ r.2.2 ≤ G) {t : DF} (g : Inside [t.hi, t.lo] (span L T)) :
    ∃ S c : W, poly t = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (rv c*unit) (2^137 : Nat) ∧
      Within (rv S*unit) (2^160 : Nat) ∧
      Within ((rv (poly t).hi + rv (poly t).lo - series polyCoeffs (rv t.hi + rv t.lo))*unit) (G*2^108 : Nat) := by
  obtain ⟨r, mem, rfl, rfl, less⟩ := h
  have ok := List.all_eq_true.mp ranges_ok r mem
  unfold polyFine at ok
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (show 2 ≤ 128 by decide) g
  rw [show (span r.1 r.2.1).length = 2 from rfl, poly_macros] at f
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run polyOps (by simp)] at a0 b0
  obtain ⟨small, big, near⟩ := polyOk_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) polyCoeffs) ok
  refine ⟨_, _, (poly_ops t).2, (f.2 79).1, (f.2 82).1, small, big, ?_⟩
  rw [(poly_ops t).1]
  dsimp only
  change Within ((_ + _ - series polyCoeffs (rv t.hi + rv t.lo))*unit) _ at near
  exact near.mono (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right (2^108) less))

end AsIf.Atanh
