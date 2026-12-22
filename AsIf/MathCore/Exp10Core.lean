import AsIf.MathCore.ExpCoreWords

/-!
The core of `as_if_exp10f_cr`: a product of the argument with a double word for `log2 10`, and
then the statements that `asif_exp_df_scaled` shares.
-/

namespace AsIf.Exp10
open Real32 Model Model.Model MathCore Program EFT.Lane
open AsIf.Exp (Pair natAbs_rat scaled order_of_models bound_rv Power power_spec power scaleOf)

/-- Register 0 holds the argument. The result is in 7 and 9. -/
def reduction : List Op := [
  .const 0x40549a78#32, .const 0x33979a37#32, .mul 1 0, .neg 3, .fused 1 0 4, .fused 2 0 5,
  .add 3 6, .sub 7 3, .sub 6 8]

/-- `log2 10 * x`. -/
def product (x : W) : DF := ⟨get (run reduction [x]) 7, get (run reduction [x]) 9⟩

theorem product_eq (x : W) : asif_df_mul_f (DF.mk 0x40549a78#32 0x33979a37#32) x = product x := rfl

/-- `log2 10` in units of `2^-100`. -/
def rate : Nat := 4211044143398983473606445350867

/-- `x = ±2^(A-160) * (3/4 + s/4)`: one binade of either sign. -/
def binade (neg : Bool) (A : Nat) : List Model :=
  [cond neg ⟨[(2^(A-2), 1)], [(3*2^(A-2), 0)], 0⟩ ⟨[(3*2^(A-2), 0), (2^(A-2), 1)], [], 0⟩]

/-- The product is within `14/2^48 * 2^(A-160)` of `log2 10 * x`. -/
noncomputable def productClose (neg : Bool) (A : Nat) (ms : List Model) : Bool :=
  Nat.blt (at' ms 6).size (cond neg (at' ms 3).neg' (at' ms 3)).least &&
  Nat.ble (at' ms 7).size (2^(A+2)) &&
  forceModel ((ideal (2^(A-70)) ms (.add 3 6)).trimmed (2^(A-70))) fun V =>
  forceModel (((at' ms 0).mul (2^(A-70)) ⟨[(rate*2^60, 0)], [], 0⟩).trimmed (2^(A-70))) fun S =>
  Nat.ble (V.add S.neg').size (7*2^(A-47))

noncomputable def productOk (A : Nat) : Bool :=
  check (2^(A-70)) reduction (binade false A) (productClose false A) &&
  check (2^(A-70)) reduction (binade true A) (productClose true A)

/-- The binades from `2^-28` to `2^6`. -/
theorem products : (List.range 34).all (fun i => productOk (133+i)) = true := by decide +kernel

theorem product_signed (neg : Bool) {x : W} (fx : finite x) {A : Nat} (hA : 100 ≤ A)
    (ok : check (2^(A-70)) reduction (binade neg A) (productClose neg A) = true)
    (lo : 2^(A-1) ≤ (cond neg (-(val x)) (val x))*2^11)
    (hi : (cond neg (-(val x)) (val x))*2^11 ≤ 2^A) :
    let R := run reduction [x]
    Pair (get R 7) (get R 9) ∧ Within (rv (get R 7)*unit) ((2^(A+2) : Nat) : Rat) ∧
      Within ((rv (get R 7) + rv (get R 9) - rv x*((rate : Rat)/2^100))*unit)
        ((7*2^(A-47) : Nat) : Rat) := by
  have hP : (2:Nat)^A = 4*2^(A-2) := by rw [show A = 2+(A-2) by omega, Nat.pow_add]; simp
  have hP1 : (2:Nat)^(A-1) = 2*2^(A-2) := by rw [show A-1 = 1+(A-2) by omega, Nat.pow_add]
  have cA : ((2:Int)^A) = ((2^A : Nat) : Int) := by push_cast; rfl
  have cA1 : ((2:Int)^(A-1)) = ((2^(A-1) : Nat) : Int) := by push_cast; rfl
  rw [cA, hP] at hi
  rw [cA1, hP1] at lo
  have hx : (val x * 2^11 - (cond neg (-1) 1)*(3*(2^(A-2) : Nat))).natAbs ≤ 2^(A-2) := by
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at lo hi ⊢ <;> omega
  have hx := natAbs_rat hx
  have P0 : (0:Rat) < ((2^(A-2) : Nat) : Rat) := by
    exact_mod_cast (Nat.pow_pos (by decide) : 0 < 2^(A-2))
  unfold productClose at ok
  unfold binade at ok
  generalize hPn : 2^(A-2) = P at *
  clear hP hP1 cA cA1 lo hi
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => rv x*unit/(P:Rat) - 3*(cond neg (-1) 1)
    | _ => 0
  have bnd : Bounded ρ₀ := by
    intro i
    match i with
    | 0 =>
      simp only [ρ₀, scaled]
      generalize val x * 2^11 = v at *
      have e : (P:Rat)*((v:Rat)/P) = v := by grind
      unfold Within at *
      constructor <;> apply Rat.le_of_mul_le_mul_left _ P0 <;> cases neg <;>
        simp only [Bool.cond_true, Bool.cond_false] at hx ⊢ <;> push_cast at hx <;> grind
    | i+1 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [x]) (2^(A-70)) reduction _ bnd (by
      intro ρ _ agree
      have e0 : ρ 0 = rv x*unit/(P:Rat) - 3*(cond neg (-1) 1) := agree 0 (by simp)
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fx, ?_⟩
        change Holds ρ (cond neg ⟨[(P, 1)], [(3*P, 0)], 0⟩ ⟨[(3*P, 0), (P, 1)], [], 0⟩) (rv x)
        have e : (P:Rat)*(rv x*unit/P) = rv x*unit := by grind
        cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at e0 ⊢ <;>
          simp only [Holds, poly, sum, m0, e0, mono_zero] <;> push_cast <;>
          exact within_of_eq (by grind) 0
      | i+1 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) ok
  have old : get (run reduction [x]) 0 = get [x] 0 := get_run reduction (l := [x]) (by simp)
  have h := steps_run (p := reduction) (l := [x]) (by rw [show [x].length = 1 from rfl]; decide)
  rw [show [x].length = 1 from rfl] at h
  have g0 := (f.2 0).2
  rw [old] at g0
  clear old ok
  dsimp only
  generalize run reduction [x] = R at *
  simp only [reduction, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h
  have h7 : fadd (get R 3) (get R 6) = get R 7 := by simp only [h]
  have h8 : fsub (get R 7) (get R 3) = get R 8 := by simp only [h]
  have h9 : fsub (get R 6) (get R 8) = get R 9 := by simp only [h]
  clear h
  simp only [forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨⟨order, size⟩, last⟩ := last
  have ord := order_of_models bρ (f.2 3).2 (f.2 6).2 neg order
  have a7 : EFT.Lane.add (get R 3) (get R 6) = get R 7 := h7
  have a8 : EFT.Lane.sub (get R 7) (get R 3) = get R 8 := h8
  have a9 : EFT.Lane.sub (get R 6) (get R 8) = get R 9 := h9
  have pair := fastTwoSum_pair (f.2 3).1 (f.2 6).1 ord.1 ord.2
    (by rw [a7]; exact (f.2 7).1) (by rw [a7, a8]; exact (f.2 8).1)
    (by rw [a7, a8, a9]; exact (f.2 9).1)
  rw [a7, a8, a9] at pair
  have bound := (size_sound bρ (f.2 7).2).mono (Rat.natCast_le_natCast.mpr size)
  refine ⟨⟨(f.2 7).1, (f.2 9).1, pair.2⟩, bound, ?_⟩
  have value : rv (get R 7) + rv (get R 9) = rv (get R 3) + rv (get R 6) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ (2^(A-70)) (ideal_sound bρ (2^(A-70)) f (o := .add 3 6) rfl)
  have hr : Holds ρ ⟨[(rate*2^60, 0)], [], 0⟩ ((rate:Rat)/2^100) := by
    simp only [Holds, poly, sum, mono_zero]
    unfold unit; push_cast
    exact within_of_eq (by grind) 0
  have target := trimmed_sound bρ (2^(A-70)) (mul_sound bρ (2^(A-70)) g0 hr)
  have diff := (size_sound bρ (add_sound ideal (neg_sound target))).mono
    (Rat.natCast_le_natCast.mpr last)
  change Within ((rv (get R 3) + rv (get R 6) + -(rv x*((rate:Rat)/2^100)))*unit) _ at diff
  rw [value, Rat.sub_eq_add_neg]
  exact diff

/-- The product for `2^-27 ≤ |x| ≤ 2^(e-1)`. -/
theorem product_spec {x : W} {e : Nat} (fx : finite x) (big : 2^122 ≤ (val x).natAbs) (top : e ≤ 7)
    (size : (val x).natAbs ≤ 2^(148+e)) :
    Pair (product x).hi (product x).lo ∧ (val (product x).hi).natAbs ≤ 2^157 ∧
      Within (rv (product x).hi + rv (product x).lo - rv x*((rate:Rat)/2^100)) (7*2^e/2^48) := by
  have ne : (val x).natAbs - 1 ≠ 0 := by omega
  have l1 := Nat.log2_self_le ne
  have l2 : (val x).natAbs - 1 < _ := Nat.lt_log2_self
  generalize ((val x).natAbs - 1).log2 = L at *
  have L1 : 121 ≤ L := by
    have := Nat.lt_of_le_of_lt (show 2^121 ≤ (val x).natAbs - 1 by omega) l2
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp this
    omega
  have L2 : L < 148+e := by
    refine (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt l1 ?_)
    omega
  have ok := List.all_eq_true.mp products (L-121) (List.mem_range.mpr (by omega))
  rw [show 133+(L-121) = L+12 by omega, productOk, Bool.and_eq_true] at ok
  have p1 : (2:Int)^(L+12-1) = ((2^L : Nat) : Int)*2^11 := by
    rw [show L+12-1 = L+11 by omega, Int.pow_add]; push_cast; rfl
  have p2 : (2:Int)^(L+12) = ((2^(L+1) : Nat) : Int)*2^11 := by
    rw [show L+12 = L+1+11 by omega, Int.pow_add]; push_cast; rfl
  have r : Pair (product x).hi (product x).lo ∧ Within (rv (product x).hi*unit) ((2^(L+12+2) : Nat) : Rat) ∧
      Within ((rv (product x).hi + rv (product x).lo - rv x*((rate : Rat)/2^100))*unit)
        ((7*2^(L+12-47) : Nat) : Rat) := by
    by_cases s : val x < 0
    · exact product_signed true fx (by omega) ok.2
        (by rw [p1, Bool.cond_true]; omega) (by rw [p2, Bool.cond_true]; omega)
    · exact product_signed false fx (by omega) ok.1
        (by rw [p1, Bool.cond_false]; omega) (by rw [p2, Bool.cond_false]; omega)
  have up := unit_pos
  refine ⟨r.1, ?_, ?_⟩
  · apply bound_rv
    have h := r.2.1.mono (Rat.natCast_le_natCast.mpr
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show L+12+2 ≤ 168 by omega)))
    rw [show ((2^168 : Nat) : Rat) = 2^157/2^149*unit by decide +kernel] at h
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  · have h := r.2.2.mono (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 7
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show L+12-47 ≤ e+112 by omega))))
    have c : ((7*2^(e+112) : Nat) : Rat) = 7*2^e/2^48*unit := by
      rw [Nat.pow_add]; push_cast; unfold unit; grind
    rw [c] at h
    generalize (7*2^e/2^48 : Rat) = g at *
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

/-- **The core of `exp10f` on words.** -/
theorem core_words {x : W} {e : Nat} (fx : finite x) (big : 2^122 ≤ (val x).natAbs) (top : e ≤ 7)
    (size : (val x).natAbs ≤ 2^(148+e)) :
    Power (rv x*((rate:Rat)/2^100)) (7*2^e/2^48) (power (product x)) (scaleOf (product x)) := by
  obtain ⟨p, big, near⟩ := product_spec fx big top size
  obtain ⟨pair, n, r, T, h1, h2, h3, h4⟩ := power_spec p big
  refine ⟨pair, n, r, T, h1, h2, ?_, h4⟩
  generalize (7*2^e/2^48 : Rat) = g at *
  unfold Within at *
  constructor <;> grind

end AsIf.Exp10
