import AsIf.MathCore.Exp2m1Main
import AsIf.MathCore.Expm1Near

/-! The series of `exp2m1f` near 0 on the pair `t = x*ln 2`: `Program.check` bounds its error. -/

namespace AsIf.Exp2m1
open MathCore Real32 Model Model.Model Program EFT EFT.Lane Grid Hyp
open AsIf.Exp (Pair horner horner_sound order_of_models)
open AsIf.Exp2 (series)

set_option Elab.async false

/-- `|h| ≤ H/2^160` and `|l| ≤ 2^(e-160)`. -/
def begin (H e : Nat) : List Model := [⟨[(H, 1)], [], 0⟩, ⟨[(2^e, 64)], [], 0⟩]

/-- `Hyp.tail_sound` for any bound `H` of the high word. -/
theorem tailSound {H e T gap top i j a b c : Nat} {p : List Op} {C : List Nat} {h l : W} (H0 : 0 < H)
    (fh : finite h) (fl : finite l) (hh : Within (rv h) ((H : Rat)/2^160)) (hl : Within (rv l) (2^e/2^160))
    (ok : check T p (begin H e) (close T gap top i j a C) = true)
    (ha : fadd (get (run p [h, l]) i) (get (run p [h, l]) j) = get (run p [h, l]) a)
    (hb : fsub (get (run p [h, l]) a) (get (run p [h, l]) i) = get (run p [h, l]) b)
    (hc : fsub (get (run p [h, l]) j) (get (run p [h, l]) b) = get (run p [h, l]) c) :
    Pair (get (run p [h, l]) a) (get (run p [h, l]) c) ∧
      Within (rv (get (run p [h, l]) a)) ((top : Rat)/2^160) ∧
      Within (rv (get (run p [h, l]) a) + rv (get (run p [h, l]) c) - series C (rv h + rv l))
        ((gap : Rat)/2^160) := by
  have pw (n : Nat) : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have pE : (0:Rat) < H := by exact_mod_cast H0
  have nE : (H:Rat) ≠ 0 := Rat.ne_of_gt pE
  have pe := pw e
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => 2^160/H*rv h
    | 1 => 2^160/2^e*rv l
    | _ => 0
  have scale {P x : Rat} (p0 : 0 < P) (w : Within x (P/2^160)) : Within (2^160/P*x) 1 := by
    have k : 0 < 2^160/P := by
      rw [Rat.div_def]; exact Rat.mul_pos (pw _) (Rat.inv_pos.mpr p0)
    have e : 2^160/P*(P/2^160) = 1 := by grind
    unfold Within at *
    have a := Rat.mul_le_mul_of_nonneg_left w.1 (Rat.le_of_lt k)
    have b := Rat.mul_le_mul_of_nonneg_left w.2 (Rat.le_of_lt k)
    constructor <;> grind
  have bnd : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => exact scale pE hh
    | 1 => exact scale pe hl
    | i+2 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [h, l]) T p _ bnd (by
      intro ρ _ agree
      have e0 : ρ 0 = 2^160/H*rv h := agree 0 (by simp [begin])
      have e1 : ρ 1 = 2^160/2^e*rv l := agree 1 (by simp [begin])
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(H, 1)], [], 0⟩ (rv h)
        simp only [Holds, poly, sum, m0, e0]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fl, ?_⟩
        change Holds ρ ⟨[(2^e, 64)], [], 0⟩ (rv l)
        simp only [Holds, poly, sum, m1, e1]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | i+2 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) ok
  have g0 := (f.2 0).2
  have g1 := (f.2 1).2
  rw [get_run p (l := [h, l]) (show 0 < 2 by decide)] at g0
  rw [get_run p (l := [h, l]) (show 1 < 2 by decide)] at g1
  generalize run p [h, l] = R at *
  simp only [close, forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨⟨order, bound⟩, last⟩ := last
  have ord := order_of_models bρ (f.2 i).2 (f.2 j).2 false order
  have ha : EFT.Lane.add (get R i) (get R j) = get R a := ha
  have hb : EFT.Lane.sub (get R a) (get R i) = get R b := hb
  have hc : EFT.Lane.sub (get R j) (get R b) = get R c := hc
  have pair := fastTwoSum_pair (f.2 i).1 (f.2 j).1 ord.1 ord.2
    (by rw [ha]; exact (f.2 a).1) (by rw [ha, hb]; exact (f.2 b).1)
    (by rw [ha, hb, hc]; exact (f.2 c).1)
  rw [ha, hb, hc] at pair
  have up := unit_pos
  have down {x : Rat} {n : Nat} (w : Within (x*unit) (n : Rat)) : Within x ((n : Rat)/2^160) := by
    have e : (n : Rat) = (n : Rat)/2^160*unit := by unfold unit; have := pw 160; grind
    rw [e] at w
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  refine ⟨⟨(f.2 a).1, (f.2 c).1, pair.2⟩,
    down ((size_sound bρ (f.2 a).2).mono (Rat.natCast_le_natCast.mpr bound)), ?_⟩
  have value : rv (get R a) + rv (get R c) = rv (get R i) + rv (get R j) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ T (ideal_sound bρ T f (o := .add i j) rfl)
  have target := trimmed_sound bρ T (horner_sound bρ T (add_sound g0 g1) C)
  have diff := (size_sound bρ (add_sound ideal (neg_sound target))).mono
    (Rat.natCast_le_natCast.mpr last)
  change Within ((rv (get R i) + rv (get R j) + -series C (rv h + rv l))*unit) _ at diff
  rw [value, Rat.sub_eq_add_neg]
  exact down diff

/-- The operations of `Power.tail`. The pair is in registers 0 and 1, the result in registers 103 and 105.
Written by `.local/verify/em1/ops.py`. -/
def program : List Op := [
  .const 0x3493f27e#32, .const 0x3638ef1d#32, .fused 0 2 3, .const 0x37d00d01#32, .fused 0 4 5,
  .const 0x39500d01#32, .fused 0 6 7, .const 0x3ab60b61#32, .const 0xae13e93f#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .const 0x3c088889#32,
  .const 0xafeeeeef#32, .mul 15 0, .neg 20, .fused 15 0 21, .fused 17 0 22, .fused 15 1 23,
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 18 25, .twoSum 19 27, .add 29 30, .add 28 32,
  .sub 33 28, .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38, .const 0x3d2aaaab#32,
  .const 0xb0aaaaab#32, .mul 37 0, .neg 42, .fused 37 0 43, .fused 39 0 44, .fused 37 1 45,
  .add 42 46, .sub 47 42, .sub 46 48, .twoSum 40 47, .twoSum 41 49, .add 51 52, .add 50 54,
  .sub 55 50, .sub 54 56, .add 57 53, .add 55 58, .sub 59 55, .sub 58 60, .const 0x3e2aaaab#32,
  .const 0xb1aaaaab#32, .mul 59 0, .neg 64, .fused 59 0 65, .fused 61 0 66, .fused 59 1 67,
  .add 64 68, .sub 69 64, .sub 68 70, .twoSum 62 69, .twoSum 63 71, .add 73 74, .add 72 76,
  .sub 77 72, .sub 76 78, .add 79 75, .add 77 80, .sub 81 77, .sub 80 82, .const 0x3f000000#32,
  .const 0x00000000#32, .mul 81 0, .neg 86, .fused 81 0 87, .fused 83 0 88, .fused 81 1 89,
  .add 86 90, .sub 91 86, .sub 90 92, .twoSum 84 91, .twoSum 85 93, .add 95 96, .add 94 98,
  .sub 99 94, .sub 98 100, .add 101 97, .add 99 102, .sub 103 99, .sub 102 104]

/-- `|t.hi| ≤ 711/4096` (above `ln 2/4`) and `|t.lo| ≤ 2^-26`: the series is within `100/2^52`.
With `|t.hi| ≤ 1/4` the bound is above `2^-45`. -/
theorem analysis : check (2^90) program (begin (711*2^148) 134)
    (close (2^90) (100*2^108) (2^160*55/100) 99 102 103 Expm1.coeffs) = true := by decide +kernel

theorem tail_eq (y : DF) : Power.tail y =
    ⟨get (run program [y.hi, y.lo]) 103, get (run program [y.hi, y.lo]) 105⟩ := by
  obtain ⟨h, l⟩ := y
  dsimp only
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  have h0 : h = get (run program [h, l]) 0 := (get_run program (l := [h, l]) (show 0 < 2 by decide)).symm
  have h1 : l = get (run program [h, l]) 1 := (get_run program (l := [h, l]) (show 1 < 2 by decide)).symm
  have c := consts_run (p := program) (l := [h, l])
  rw [show [h, l].length = 2 from rfl] at s c
  generalize run program [h, l] = R at *
  subst h0 h1
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [Power.tail, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

/-- **The series on a pair** `|y.hi| ≤ 711/4096`, `|y.lo| ≤ 2^-26`. -/
theorem tail_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo)
    (hh : Within (rv y.hi) (711/4096)) (hl : Within (rv y.lo) (2^134/2^160)) :
    Exp.Pair (Power.tail y).hi (Power.tail y).lo ∧ Within (rv (Power.tail y).hi) (55/100) ∧
      Within (rv (Power.tail y).hi + rv (Power.tail y).lo - series Expm1.coeffs (rv y.hi + rv y.lo))
        (25/2^50) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tailSound (H := 711*2^148) (e := 134) (b := 104) (c := 105) (by decide) fh fl
    (hh.mono (by decide +kernel)) hl analysis
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  clear s
  generalize get (run program [h, l]) 103 = a at *
  generalize get (run program [h, l]) 105 = c at *
  refine ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2.mono (by decide +kernel)⟩

end AsIf.Exp2m1
