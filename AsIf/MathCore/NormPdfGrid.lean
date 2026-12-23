import AsIf.MathCore.ExpNegSqGrid

/-!
The inputs `m/2^g` of `exp(-x^2/2)/√(2π) = exp(-x^2/2 - log √(2π))`. In units of `2^-80` the exponent is the
integer `expo (79-2g) m`, with `log √(2π)` rounded to `L80`. The runs are those of `AsIf.ExpNegSq`, with a wider
separation from the midpoints: the product with `1/√(2π)` adds to the error.
-/

namespace AsIf.NormPdf
open Packed Poly Sweep Cell
open AsIf.Exp (LN taylor gapOf)
open AsIf.ExpNegSq (comp eval_comp compI compI_eq Run endOf dropBelow dropBelow_eq Good clear_good once_good)

/-- `log √(2π)`, in units of `2^-160`. -/
def L160 : Int := 1343030170885087510448470147058815951359205965824

/-- `log √(2π)`, in units of `2^-80`. -/
def L80 : Int := 1110928519429924121253053

/-- The exponent of the input `m`, in units of `2^-80`, for `E = 79-2g`. -/
def expo (E m : Nat) : Int := -((m^2*2^E : Nat) : Int) - L80

/-- The exponent of the input `a+n`, less the centre of cell `c`, as a polynomial in `n`. -/
def quad (E a : Nat) (c : Int) : List Int :=
  [-((a^2*2^E : Nat) : Int) - L80 - (2*c+1)*LN, -((2*a*2^E : Nat) : Int), -((2^E : Nat) : Int)]

theorem eval_quad (E a : Nat) (c : Int) (n : Nat) :
    eval (quad E a c) n = expo E (a+n) - (2*c+1)*LN := by
  simp only [quad, eval, expo]
  push_cast
  generalize (2:Int)^E = P
  grind

theorem expo_anti {E a b : Nat} (h : a ≤ b) : expo E b ≤ expo E a := by
  unfold expo
  have : a^2*2^E ≤ b^2*2^E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  omega

/-- The pieces `[a, b)` of cell `c`, with the polynomial `p` of the distance from `a`. -/
def piece (r : Run) (a b : Nat) (c : Int) (p : List Int) : Cell :=
  { start := a - r.lo, size := b - a, a := (Exp2.entry (2*(c%32).toNat+1) : Int), c := 1, s := 0, p := p,
    v := gapOf (c/32) - r.t, D := Exp2.entry (2*(c%32).toNat+1)*((104 + 21*2^r.e)*2^398) }

/-- Both ends of the piece `[a, b)` lie in cell `c`. -/
def inside (E a b : Nat) (c : Int) : Bool :=
  decide (expo E a < 2*(c+1)*LN) && decide (2*c*LN ≤ expo E (b-1))

/-- The pieces from `a` on, with the skipped inputs `sk`. -/
noncomputable def go (r : Run) (test : List Nat → Cell → Bool) : Nat → List (Nat × Int) → List Nat → Bool
  | _, [], _ => true
  | a, (b, c)::l, sk => Nat.ble a b && (Nat.beq a b || (inside (79-2*r.g) a b c &&
      compI taylor (quad (79-2*r.g) a c) fun p => test sk (piece r a b c p))) &&
      dropBelow (b - r.lo) sk fun sk => go r test b l sk

/-- **The check of a run.** -/
noncomputable def swept (r : Run) : Bool :=
  Nat.ble (2*r.g) 79 && Nat.ble r.t 524 &&
  cond r.one
    (Cell.powers (wide r.k r.t 11) 11 r.k fun S => go r (fun sk x => x.clearOnce S r.k r.t 11 sk) r.lo r.cells r.skip)
    (forceMoments (moments (width r.k r.t) r.k) fun m => go r (fun sk x => x.clear m r.k r.t sk) r.lo r.cells r.skip)

/-- The exponent of `m` lies in cell `c`, and the polynomial of the cell is far from the midpoints. -/
def Far (e E m : Nat) : Prop :=
  ∃ c : Int, 2*c*LN ≤ expo E m ∧ expo E m < 2*(c+1)*LN ∧ ∀ z : Int, z % 2 = 1 →
    Exp2.entry (2*(c%32).toNat+1)*((104 + 21*2^e)*2^398) ≤
      ((Exp2.entry (2*(c%32).toNat+1) : Int)*eval taylor (expo E m - (2*c+1)*LN) - z*2^gapOf (c/32)).natAbs

theorem go_sound {r : Run} {test : List Nat → Cell → Bool} (good : Good r.t test) (ht : r.t ≤ 524) :
    ∀ {a : Nat} {l : List (Nat × Int)} {sk : List Nat}, go r test a l sk = true → r.lo ≤ a →
      ∀ {m : Nat}, a ≤ m → m < endOf a l → m - r.lo ∉ sk → Far r.e (79-2*r.g) m := by
  intro a l
  induction l generalizing a with
  | nil => intro _ _ _ _ _ hi; simp [endOf] at hi; omega
  | cons bc l ih =>
    obtain ⟨b, c⟩ := bc
    intro sk h ra m lo hi hs
    simp only [go, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨ab, pc⟩, rest⟩ := h
    obtain ⟨s, es, sub⟩ := dropBelow_eq (b - r.lo) sk fun sk => go r test b l sk
    rw [es] at rest
    by_cases mb : m < b
    · rcases pc with eq | ⟨ins, h⟩
      · omega
      simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at ins
      rw [compI_eq] at h
      refine ⟨c, Int.le_trans ins.2 (expo_anti (by omega)), Int.lt_of_le_of_lt (expo_anti lo) ins.1,
        fun z hz => ?_⟩
      have k := good h (n := m - a) (by simp only [piece]; omega)
        (by simp only [piece]; rwa [show a - r.lo + (m - a) = m - r.lo by omega]) hz
      simp only [piece] at k
      rw [eval_comp, Int.one_mul, Int.add_zero, eval_quad, show a + (m - a) = m by omega,
        show gapOf (c/32) - r.t + r.t = gapOf (c/32) by unfold gapOf; omega] at k
      exact k
    · exact ih rest (by omega) (by omega) (by simpa [endOf] using hi) fun m' => hs (sub _ m')

/-- **What a run proves.** Every input of the run that is not skipped is far from the midpoints. -/
theorem far {r : Run} (h : swept r = true) {m : Nat} (lo : r.lo ≤ m) (hi : m < r.hi)
    (hs : m - r.lo ∉ r.skip) : Far r.e (79-2*r.g) m := by
  simp only [swept, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨-, ht⟩, h⟩ := h
  cases o : r.one
  · rw [o, Bool.cond_false, forceMoments_eq] at h
    exact go_sound (clear_good (moments_of _ _)) ht h (Nat.le_refl _) lo hi hs
  · rw [o, Bool.cond_true, Cell.powers_eq] at h
    exact go_sound once_good ht h (Nat.le_refl _) lo hi hs

end AsIf.NormPdf
