import AsIf.MathCore.Exp2Core
import AsIf.Float.Exact32

/-! What the error analysis of `exp2f` says about words. -/

namespace AsIf.Exp2
open Real32 Model Model.Model Program EFT.Lane MathCore

/-- A polynomial with coefficients in units of `2^-100`. -/
def series : List Nat → Rat → Rat
  | [], _ => 0
  | c::l, x => (c:Rat)/2^100 + x*series l x

theorem mono_low (ρ : Nat → Rat) {i : Nat} (h : i < 64) : mono ρ i = power (ρ 0) i := by
  unfold mono symbols
  rw [monoFrom, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, monoFrom_zero, Rat.mul_one]

theorem sum_terms (ρ : Nat → Rat) (l : List Nat) (i : Nat) (h : i + l.length ≤ 9) :
    sum ρ (terms i l) = unit * power (ρ 0 / 2^7) i * series l (ρ 0 / 2^7) := by
  induction l generalizing i with
  | nil => simp [terms, sum, series]
  | cons c l ih =>
    rw [List.length_cons] at h
    simp only [terms, sum, series, ih (i+1) (by omega), mono_low ρ (show i < 64 by omega), power]
    have scale : ((2^(60-7*i) : Nat) : Rat) * power (ρ 0) i = 2^60 * power (ρ 0 / 2^7) i := by
      have : ∀ i ≤ 8, ∀ x : Rat, ((2^(60-7*i) : Nat) : Rat) * power x i = 2^60 * power (x/2^7) i := by
        intro i hi x
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
          simp only [power]; push_cast; grind
      exact this i (by omega) _
    push_cast at scale ⊢
    unfold unit
    generalize power (ρ 0 / 2^7) i = p at *
    generalize series l (ρ 0 / 2^7) = q at *
    grind

theorem near {r hi lo : W} (fr : finite r) (hr : Within (rv r) (1/2^7)) (fh : finite hi)
    (hh : 1 ≤ rv hi ∧ rv hi ≤ 2) (fl : finite lo) (hl : Within (rv lo) (1/2^24)) :
    let R := run program [r, hi, lo]
    finite (get R 83) ∧ finite (get R 85) ∧ fadd (get R 83) (get R 85) = get R 83 ∧
      Within (rv (get R 83) + rv (get R 85) - (rv hi + rv lo)*series coeffs (rv r)) (1/2^44) := by
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => 2^7*rv r
    | 1 => 2*rv hi - 3
    | 2 => 2^24*rv lo
    | _ => 0
  have b : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 1 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 2 => simp only [ρ₀, Within] at *; constructor <;> grind
    | i+3 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [r, hi, lo]) (2^90) program
    (close (2^90) (2^116)) b (by
      intro ρ _ agree
      have e0 : ρ 0 = 2^7*rv r := agree 0 (by simp [start])
      have e1 : ρ 1 = 2*rv hi - 3 := agree 1 (by simp [start])
      have e2 : ρ 2 = 2^24*rv lo := agree 2 (by simp [start])
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      have m2 : mono ρ (64^2) = ρ 2 := mono_symbol (k := 2) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fr, ?_⟩
        change Holds ρ ⟨[(2^153, 1)], [], 0⟩ (rv r)
        simp only [Holds, poly, sum, m0, e0]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(3*2^159, 0), (2^159, 64)], [], 0⟩ (rv hi)
        simp only [Holds, poly, sum, m1, e1, mono_zero]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 2 =>
        refine ⟨fl, ?_⟩
        change Holds ρ ⟨[(2^136, 64^2)], [], 0⟩ (rv lo)
        simp only [Holds, poly, sum, m2, e2]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | i+3 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) analysis
  have old (i : Nat) (lt : i < 3) : get (run program [r, hi, lo]) i = get [r, hi, lo] i :=
    get_run program (l := [r, hi, lo]) lt
  have h := steps_run (p := program) (l := [r, hi, lo])
    (by rw [show [r, hi, lo].length = 3 from rfl]; decide)
  rw [show [r, hi, lo].length = 3 from rfl] at h
  have e0 : ρ 0 = 2^7*rv r := agree 0 (by simp [start])
  have g1 := (f.2 1).2
  have g2 := (f.2 2).2
  rw [old 1 (by decide)] at g1
  rw [old 2 (by decide)] at g2
  clear old
  dsimp only
  generalize run program [r, hi, lo] = R at *
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h
  have h83 : fadd (get R 79) (get R 82) = get R 83 := by simp only [h]
  have h84 : fsub (get R 83) (get R 79) = get R 84 := by simp only [h]
  have h85 : fsub (get R 82) (get R 84) = get R 85 := by simp only [h]
  clear h
  simp only [close, forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨order, last⟩ := last
  have up := unit_pos
  have big := Model.least_sound bρ (f.2 79).2 (Nat.lt_of_le_of_lt (Nat.zero_le _) order)
  have tail := size_sound bρ (f.2 82).2
  have order : (((at' ms 82).size : Nat) : Rat) < ((at' ms 79).least : Nat) := by
    exact_mod_cast order
  have less : -(rv (get R 79)*unit) < rv (get R 82)*unit ∧ rv (get R 82)*unit < rv (get R 79)*unit := by
    unfold Within at tail
    constructor <;> grind
  have less : -(val (get R 79)) < val (get R 82) ∧ val (get R 82) < val (get R 79) := by
    have p : (0:Rat) < unit/2^149 := by decide +kernel
    unfold rv at less
    constructor <;> apply Rat.intCast_lt_intCast.mp <;> apply Rat.lt_of_mul_lt_mul_right _
      (Rat.le_of_lt p) <;> push_cast <;> grind
  have a83 : EFT.Lane.add (get R 79) (get R 82) = get R 83 := h83
  have a84 : EFT.Lane.sub (get R 83) (get R 79) = get R 84 := h84
  have a85 : EFT.Lane.sub (get R 82) (get R 84) = get R 85 := h85
  have pair := fastTwoSum_pair (f.2 79).1 (f.2 82).1 (by omega) (by omega)
    (by rw [a83]; exact (f.2 83).1) (by rw [a83, a84]; exact (f.2 84).1)
    (by rw [a83, a84, a85]; exact (f.2 85).1)
  rw [a83, a84, a85] at pair
  refine ⟨(f.2 83).1, (f.2 85).1, pair.2, ?_⟩
  have value : rv (get R 83) + rv (get R 85) = rv (get R 79) + rv (get R 82) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ (2^90) (ideal_sound bρ (2^90) f (o := Exp2.last) rfl)
  have poly : Holds ρ ⟨terms 0 coeffs, [], 0⟩ (series coeffs (rv r)) := by
    simp only [Holds, Model.poly, sum]
    rw [sum_terms ρ coeffs 0 (by decide), e0]
    apply within_of_eq
    rw [show 2^7*rv r/2^7 = rv r by grind]
    simp only [power]
    grind
  have target := trimmed_sound bρ (2^90) (mul_sound bρ (2^90) (add_sound g1 g2) poly)
  have diff := size_sound bρ (add_sound ideal (neg_sound target))
  have last : ((_ : Nat) : Rat) ≤ (2^116 : Nat) := Rat.natCast_le_natCast.mpr last
  have diff := diff.mono last
  change Within ((rv (get R 79) + rv (get R 82) + -((rv hi + rv lo)*series coeffs (rv r)))*unit) _ at diff
  rw [value]
  have c : ((2^116 : Nat) : Rat) = 1/2^44*unit := by decide +kernel
  rw [c] at diff
  unfold Within at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

end AsIf.Exp2
