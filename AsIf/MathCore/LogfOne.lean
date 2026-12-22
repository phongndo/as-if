import AsIf.MathCore.LogfPoints
import AsIf.MathCore.LogfOdd

/-!
The branch of `logf` for inputs from `1-2^-6` to `1+2^-6`. With `u = x-1` the program `one` computes `log(1+u)`
as a sum of three words, and the C function rounds that sum once.
-/

namespace AsIf.Logf
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Grid

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 600

/-- Register 0 holds `u`. The result is the sum of registers 67, 68 and 66. Written by `lean_trace.py`. -/
def one : List Op := [
  .const 0x00000000#32, .mul 0 0, .neg 2, .fused 0 0 3,                      -- 1
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 5 6,                  -- 5
  .const 0x3e4ccccd#32, .fused 0 7 8, .const 0xbe800000#32, .mul 0 9,        -- 8
  .twoSum 10 11, .add 13 1, .add 12 14, .sub 15 12, .sub 14 16,              -- 12
  .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 15 0, .neg 20,            -- 18
  .fused 15 0 21, .fused 17 0 22, .add 20 23, .sub 24 20, .sub 23 25,        -- 22
  .twoSum 18 24, .twoSum 19 26, .add 28 29, .add 27 31, .sub 32 27,          -- 27
  .sub 31 33, .add 34 30, .add 32 35, .sub 36 32, .sub 35 37,                -- 34
  .const 0xbf000000#32, .mul 36 0, .neg 40, .fused 36 0 41,                  -- 39
  .fused 38 0 42, .add 40 43, .sub 44 40, .sub 43 45, .twoSum 39 44,         -- 43
  .twoSum 1 46, .add 48 49, .add 47 51, .sub 52 47, .sub 51 53,              -- 49
  .add 54 50, .add 52 55, .sub 56 52, .sub 55 57, .mul 56 2, .neg 59,        -- 55
  .fused 56 2 60, .fused 58 2 61, .fused 56 4 62, .add 59 63, .sub 64 59,    -- 61
  .sub 63 65, .twoSum 0 64]                                                  -- 66

/-- The coefficients of `log(1+u)`, in units of `2^-100`. -/
def oneCoeffs : List Int := [
  0, 1267650600228229401496703205376, -633825300114114700748351602688,
  422550200076076467165567735125, -316912650057057350374175801344, 253530120045645880299340641075,
  -211275100038038233582783867563, 181092942889747057356671886482,
  -158456325028528675187087900672, 140850066692025489055189245042,
  -126765060022822940149670320538, 115240963657111763772427564125,
  -105637550019019116791391933781]

/-- The sizes `2^-(i+1) ≤ |u| ≤ 2^-i`, for both signs. -/
def interval (i : Nat) (n : Bool) : List (Int × Nat) :=
  [(cond n (-(3*2^(158-i))) (3*2^(158-i)), 2^(158-i))]

/-- The error for these sizes, in units of `2^-160`. -/
def oneGap (i : Nat) : Nat := if i = 6 then 3*2^108 else 2^(118-2*i)

noncomputable def oneOk (T gap r : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 68).size r && Nat.ble (at' ms 66).size r &&
  forceModel (horner T (at' ms 0) oneCoeffs) fun S =>
    Nat.ble (((((at' ms 67).add (at' ms 68)).add (at' ms 66)).trimmed T).add S.neg').size gap

noncomputable def oneFine (i : Nat) : Bool := [false, true].all fun n =>
  analyze (2^70) one (interval i n) (oneOk (2^70) (oneGap i) (2^(150-i)))

theorem one_part0 : ((List.range 3).all fun i => oneFine (6+i)) = true := by decide +kernel
theorem one_part1 : ((List.range 3).all fun i => oneFine (9+i)) = true := by decide +kernel
theorem one_part2 : ((List.range 3).all fun i => oneFine (12+i)) = true := by decide +kernel
theorem one_part3 : ((List.range 3).all fun i => oneFine (15+i)) = true := by decide +kernel
theorem one_part4 : ((List.range 3).all fun i => oneFine (18+i)) = true := by decide +kernel
theorem one_part5 : ((List.range 3).all fun i => oneFine (21+i)) = true := by decide +kernel

theorem one_analysis {i : Nat} (i6 : 6 ≤ i) (i23 : i ≤ 23) : oneFine i = true := by
  have go {c : Nat} (h : ((List.range 3).all fun i => oneFine (c+i)) = true) (a : c ≤ i) (b : i < c+3) :
      oneFine i = true := by
    have := List.all_eq_true.mp h (i-c) (List.mem_range.mpr (by omega))
    rwa [show c + (i-c) = i by omega] at this
  by_cases h0 : i < 9
  · exact go one_part0 (by omega) (by omega)
  by_cases h1 : i < 12
  · exact go one_part1 (by omega) (by omega)
  by_cases h2 : i < 15
  · exact go one_part2 (by omega) (by omega)
  by_cases h3 : i < 18
  · exact go one_part3 (by omega) (by omega)
  by_cases h4 : i < 21
  · exact go one_part4 (by omega) (by omega)
  exact go one_part5 (by omega) (by omega)

/-- The branch, as in the C function. -/
def oneC (u : W) : W :=
  let udf : DF := (DF.mk u 0x00000000#32)
  let u2 : DF := (asif_df_2prod u u)
  let pt : W := (fmaf u 0x3e124925#32 0xbe2aaaab#32)
  let pt := (fmaf u pt 0x3e4ccccd#32)
  let p : DF := (asif_df_add_f (DF.mk 0xbe800000#32 0x00000000#32) (fmul u pt))
  let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p u))
  let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul_f p u))
  let corr : DF := (asif_df_mul p u2)
  let s : DF := (asif_df_2sum udf.hi corr.hi)
  (asif_mc_rto_add3 s.hi s.lo corr.lo)

theorem one_eq (u : W) :
    oneC u = asif_mc_rto_add3 (get (run one [u]) 67) (get (run one [u]) 68) (get (run one [u]) 66) := by
  unfold oneC
  dsimp only
  have h := steps_run (p := one) (l := [u]) (by rw [show [u].length = 1 from rfl]; decide)
  have h0 : get [u] 0 = get (run one [u]) 0 := (get_run one (l := [u]) (by simp)).symm
  have c := consts_run (p := one) (l := [u])
  rw [show [u].length = 1 from rfl] at h c
  change u = _ at h0
  generalize run one [u] = R at *
  subst h0
  simp only [one, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [one, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, h]

/-- The coefficients for `u = X/2^24`, in units of `2^-448`. -/
def oneRaised : Nat → List Int → List Int
  | _, [] => []
  | i, c::l => c*2^(348-24*i) :: oneRaised (i+1) l

/-- The logarithm of `1 + X/2^24`, in units of `2^-448`. -/
def oneTarget (X : Int) : Int := Poly.eval (oneRaised 0 oneCoeffs) X

theorem one_series (X : Int) (l : List Int) (i : Nat) (h : i + l.length ≤ 13) :
    (Poly.eval (oneRaised i l) X : Rat) = 2^(448-24*i)*series l ((X:Rat)/2^24) := by
  induction l generalizing i with
  | nil => simp [oneRaised, Poly.eval, series]
  | cons c l ih =>
    rw [List.length_cons] at h
    simp only [oneRaised, Poly.eval, series]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ih (i+1) (by omega), Rat.intCast_pow]
    have a : (2:Rat)^(448-24*i) = 2^(348-24*i)*2^100 := by rw [← rat_pow_add]; congr 1; omega
    have b : (2:Rat)^(448-24*i) = 2^(448-24*(i+1))*2^24 := by rw [← rat_pow_add]; congr 1; omega
    generalize series l ((X:Rat)/2^24) = f
    change _*(2:Rat)^(348-24*i) + _ = _
    generalize (2:Rat)^(448-24*i) = A at *
    generalize (2:Rat)^(348-24*i) = B at *
    generalize (2:Rat)^(448-24*(i+1)) = C at *
    grind

/-- The error analysis and the last bits of the comparison, in units of `2^-448`. -/
def oneMargin (i : Nat) : Nat := (oneGap i + 2^80 + 1)*2^288

/-- **The sum of the three words is close to the polynomial.** -/
theorem one_near {u : W} {X : Int} (fu : finite u) (vu : val u = X*2^125) {i : Nat} (i6 : 6 ≤ i) (i23 : i ≤ 23)
    (lo : 2^(23-i) ≤ X.natAbs) (hi : X.natAbs ≤ 2^(24-i)) :
    let R := run one [u]
    finite (get R 67) ∧ finite (get R 68) ∧ finite (get R 66) ∧
      (val (get R 68)*2^11).natAbs ≤ 2^(150-i) ∧ (val (get R 66)*2^11).natAbs ≤ 2^(150-i) ∧
      ((val (get R 67) + val (get R 68) + val (get R 66))*((2^299 : Nat) : Int) - oneTarget X).natAbs + 2^368 <
        oneMargin i := by
  have ok := one_analysis i6 i23
  unfold oneFine at ok
  have ok := List.all_eq_true.mp ok (decide (X < 0)) (by cases decide (X < 0) <;> decide)
  have ins : Inside [u] (interval i (decide (X < 0))) := by
    refine ⟨Log2.inside_of fu ?_, trivial⟩
    have p1 : 2^(158-i) = 2^(23-i)*2^135 := by rw [← Nat.pow_add]; congr 1; omega
    have p2 : 2^(24-i) = 2^(23-i)*2 := by rw [← Nat.pow_succ]; congr 1; omega
    rw [vu, Bool.cond_decide]
    have p3 : (2:Int)^(158-i) = ((2^(23-i)*2^135 : Nat) : Int) := by rw [← p1]; push_cast; rfl
    rw [p1, p3]
    rw [p2] at hi
    generalize 2^(23-i) = p at *
    split <;> omega
  clear lo hi
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound ok (by simp [interval]; decide) ins
  simp only [oneOk, forceModel_eq, Bool.and_eq_true] at ok
  have b0 := (f.2 0).2
  rw [get_run one (by simp)] at b0
  change Model.Holds ρ _ (rv u) at b0
  have s1 := reg_bound bd f ok.1.1
  have s2 := reg_bound bd f ok.1.2
  have t := size_sound bd (Model.add_sound (trimmed_sound bd (2^70) (Model.add_sound (Model.add_sound (f.2 67).2 (f.2 68).2)
    (f.2 66).2)) (neg_sound (horner_sound bd (2^70) b0 oneCoeffs)))
  rw [← Rat.sub_eq_add_neg] at t
  have t := t.mono (Rat.natCast_le_natCast.mpr (Nat.ble_eq.mp ok.2))
  dsimp only
  refine ⟨(f.2 67).1, (f.2 68).1, (f.2 66).1, ?_⟩
  clear ok
  have fold {w : W} {r : Nat} (h : Within (rv w*unit) r) : (val w*2^11).natAbs ≤ r := by
    rw [Log2.rv_unit] at h
    have a := h.1
    have b := h.2
    rw [← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.intCast_le_intCast] at a
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast] at b
    omega
  refine ⟨fold s1, fold s2, ?_⟩
  clear s1 s2 fold f b0
  generalize get (run one [u]) 67 = a at *
  generalize get (run one [u]) 68 = b at *
  generalize get (run one [u]) 66 = c at *
  have ser := one_series X oneCoeffs 0 (by decide)
  have eu : rv u = (X:Rat)/2^24 := by unfold rv; rw [vu]; push_cast; grind
  rw [eu] at t
  unfold oneTarget oneMargin
  generalize series oneCoeffs ((X:Rat)/2^24) = v at *
  generalize Poly.eval (oneRaised 0 oneCoeffs) X = P at *
  generalize oneGap i = g at *
  have K : (((val a + val b + val c)*((2^299 : Nat) : Int) - P : Int) : Rat) =
      2^288*((rv a + rv b + rv c - v)*unit) := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add, ser, Rat.intCast_natCast, Rat.natCast_pow]
    change _*(2:Rat)^299 - (2:Rat)^448*_ = _
    rw [a1, a3]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  generalize (val a + val b + val c)*((2^299 : Nat) : Int) - P = d at *
  have bound : Within (d:Rat) ((g*2^288 : Nat) : Rat) := by
    rw [K, Rat.natCast_mul, Rat.natCast_pow]
    have k0 := pow_two_pos 288
    change Within _ (_*(2:Rat)^288)
    generalize (2:Rat)^288 = k at *
    have a := Rat.mul_le_mul_of_nonneg_left t.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left t.2 (Rat.le_of_lt k0)
    constructor <;> grind
  have low : -((g*2^288 : Nat) : Int) ≤ d := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : d ≤ ((g*2^288 : Nat) : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  omega

end AsIf.Logf
