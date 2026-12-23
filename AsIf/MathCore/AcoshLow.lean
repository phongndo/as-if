import AsIf.MathCore.Acosh
import AsIf.MathCore.AsinhPoly

/-! The polynomial of `acoshf` for small inputs, computed on pairs: its operations and its error. Operations, ranges and
bounds are written by `.local/verify/arcs/emit_low.py`. -/

namespace AsIf.Acosh
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools
open AsIf.Asinh (span polyOk polyOk_sound)

set_option maxRecDepth 10000
set_option Elab.async false

/-- Registers 0 and 1 hold the argument, 79 and 81 the result. -/
def polyOps : List Op := [
  .const 0xbe000000#32, .const 0x3e124925#32, .fused 0 2 3, .const 0xbe2aaaab#32, .fused 0 4 5,
  .const 0x3e4ccccd#32, .const 0xb14ccccd#32, .mul 0 6, .twoSum 7 9, .add 11 8, .add 10 12,
  .sub 13 10, .sub 12 14, .const 0xbe800000#32, .const 0x00000000#32, .mul 13 0, .neg 18,
  .fused 13 0 19, .fused 15 0 20, .fused 13 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .twoSum 16 23, .twoSum 17 25, .add 27 28, .add 26 30, .sub 31 26, .sub 30 32, .add 33 29,
  .add 31 34, .sub 35 31, .sub 34 36, .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 35 0,
  .neg 40, .fused 35 0 41, .fused 37 0 42, .fused 35 1 43, .add 40 44, .sub 45 40, .sub 44 46,
  .twoSum 38 45, .twoSum 39 47, .add 49 50, .add 48 52, .sub 53 48, .sub 52 54, .add 55 51,
  .add 53 56, .sub 57 53, .sub 56 58, .const 0xbf000000#32, .const 0x00000000#32, .mul 57 0,
  .neg 62, .fused 57 0 63, .fused 59 0 64, .fused 57 1 65, .add 62 66, .sub 67 62, .sub 66 68,
  .twoSum 60 67, .twoSum 61 69, .add 71 72, .add 70 74, .sub 75 70, .sub 74 76, .add 77 73,
  .add 75 78, .sub 79 75, .sub 78 80]

/-- The same with its exact residuals. -/
def polyM : List Macro := [
  .op (.const 0xbe000000#32), .op (.const 0x3e124925#32), .op (.fused 0 2 3),
  .op (.const 0xbe2aaaab#32), .op (.fused 0 4 5), .op (.const 0x3e4ccccd#32),
  .op (.const 0xb14ccccd#32), .op (.mul 0 6), .op (.twoSum 7 9), .op (.add 11 8), .fast 10 12,
  .op (.const 0xbe800000#32), .op (.const 0x00000000#32), .prod 13 0, .op (.fused 15 0 20),
  .op (.fused 13 1 21), .fast 18 22, .op (.twoSum 16 23), .op (.twoSum 17 25), .op (.add 27 28),
  .fast 26 30, .op (.add 33 29), .fast 31 34, .op (.const 0x3eaaaaab#32),
  .op (.const 0xb22aaaab#32), .prod 35 0, .op (.fused 37 0 42), .op (.fused 35 1 43), .fast 40 44,
  .op (.twoSum 38 45), .op (.twoSum 39 47), .op (.add 49 50), .fast 48 52, .op (.add 55 51),
  .fast 53 56, .op (.const 0xbf000000#32), .op (.const 0x00000000#32), .prod 57 0,
  .op (.fused 59 0 64), .op (.fused 57 1 65), .fast 62 66, .op (.twoSum 60 67),
  .op (.twoSum 61 69), .op (.add 71 72), .fast 70 74, .op (.add 77 73), .fast 75 78]

theorem poly_macros : expand 2 polyM = polyOps := rfl

/-- The coefficients of the C function, in units of `2^-100`. -/
def polyCoeffs : List Int := [
  -633825300114114700748351602688, 422550200076076091865598787584,
  -316912650057057350374175801344, 253530120045645824004345298944,
  -211275106334526877408977485824, 181092950985232456561777967104,
  -158456325028528675187087900672]

theorem poly_ops (t : DF) :
    poly t = ⟨get (run polyOps [t.hi, t.lo]) 79, get (run polyOps [t.hi, t.lo]) 81⟩ ∧
    poly t = asif_df_fast2sum (get (run polyOps [t.hi, t.lo]) 75) (get (run polyOps [t.hi, t.lo]) 78) := by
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

/-- Ranges of the argument, from the top, and the error of the polynomial on each in units of `2^-52`. -/
def ranges : List (Nat × Nat × Nat) := [

  (22300745198530623141535718272648361505980416, 45671937055626457663895981850371282180830658560, 2027),
  (22300745198530623141535718272648361505980416, 22835963083295358096932575511191922182123945984, 145)]

noncomputable def polyFine (p : List Macro) (r : Nat × Nat × Nat) : Bool :=
  analyzeM (2^90) p (span r.1 r.2.1) fun ms => polyOk (2^90) (r.2.2*2^108) (2^160) (2^137) 79 81 75 78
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
  refine ⟨_, _, (poly_ops t).2, (f.2 75).1, (f.2 78).1, small, big, ?_⟩
  rw [(poly_ops t).1]
  dsimp only
  change Within ((_ + _ - series polyCoeffs (rv t.hi + rv t.lo))*unit) _ at near
  exact near.mono (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right (2^108) less))

end AsIf.Acosh
