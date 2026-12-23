import AsIf.MathCore.Expm1Tail

/-! The analysis of `Expm1Tail.lean` for a polynomial in the negated argument, as the series of `tanh` alternates. -/

namespace AsIf.Hyp
open Real32 Model Model.Model Program EFT EFT.Lane MathCore Grid
open AsIf.Exp (Pair horner horner_sound order_of_models)
open AsIf.Exp2 (series)

/-- The sum of registers `i` and `j`, before the last rounding, is within `gap/2^160` of the
polynomial with coefficients `C/2^100` in the negated argument, or of the negated polynomial if `m` holds. Its order
makes the rounding error a word. Register `a` is at most `top/2^160`. -/
noncomputable def closeNeg (T gap top i j a : Nat) (C : List Nat) (m : Bool) (ms : List Model) : Bool :=
  Nat.blt (at' ms j).size (cond m (at' ms i).neg' (at' ms i)).least && Nat.ble (at' ms a).size top &&
  forceModel ((ideal T ms (.add i j)).trimmed T) fun V =>
  forceModel ((horner T ((at' ms 0).add (at' ms 1)).neg' C).trimmed T) fun S =>
  Nat.ble (V.add (cond m S S.neg')).size gap

theorem tail_neg {E e T gap top i j a b c : Nat} {m : Bool} {p : List Op} {C : List Nat} {h l : W} (fh : finite h)
    (fl : finite l) (hh : Within (rv h) (2^E/2^160)) (hl : Within (rv l) (2^e/2^160))
    (ok : check T p (start E e) (closeNeg T gap top i j a C m) = true)
    (ha : fadd (get (run p [h, l]) i) (get (run p [h, l]) j) = get (run p [h, l]) a)
    (hb : fsub (get (run p [h, l]) a) (get (run p [h, l]) i) = get (run p [h, l]) b)
    (hc : fsub (get (run p [h, l]) j) (get (run p [h, l]) b) = get (run p [h, l]) c) :
    Pair (get (run p [h, l]) a) (get (run p [h, l]) c) ∧
      Within (rv (get (run p [h, l]) a)) ((top : Rat)/2^160) ∧
      Within (rv (get (run p [h, l]) a) + rv (get (run p [h, l]) c) -
        cond m (-series C (-(rv h + rv l))) (series C (-(rv h + rv l))))
        ((gap : Rat)/2^160) := by
  have pw (n : Nat) : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have pE := pw E
  have pe := pw e
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => 2^160/2^E*rv h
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
      have e0 : ρ 0 = 2^160/2^E*rv h := agree 0 (by simp [start])
      have e1 : ρ 1 = 2^160/2^e*rv l := agree 1 (by simp [start])
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(2^E, 1)], [], 0⟩ (rv h)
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
  simp only [closeNeg, forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨⟨order, bound⟩, last⟩ := last
  have ord := order_of_models bρ (f.2 i).2 (f.2 j).2 m order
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
  have target := trimmed_sound bρ T (horner_sound bρ T (neg_sound (add_sound g0 g1)) C)
  rw [value, Rat.sub_eq_add_neg]
  cases m with
  | false =>
    have diff := (size_sound bρ (add_sound ideal (neg_sound target))).mono (Rat.natCast_le_natCast.mpr last)
    change Within ((rv (get R i) + rv (get R j) + -series C (-(rv h + rv l)))*unit) _ at diff
    exact down diff
  | true =>
    have diff := (size_sound bρ (add_sound ideal target)).mono (Rat.natCast_le_natCast.mpr last)
    change Within ((rv (get R i) + rv (get R j) + series C (-(rv h + rv l)))*unit) _ at diff
    rw [cond_t, Rat.neg_neg]
    exact down diff

end AsIf.Hyp
