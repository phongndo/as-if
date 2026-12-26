import AsIfReal.GuardMean
import AsIfReal.ShiftQuestions
import Mathlib.Tactic.DeriveFintype

/-!
Mean cost for the merged shift questions, with independent fair choices
on the fifteen active sites. Two pairs always occur together. Conditioning
on one member of each pair leaves four equally weighted layers of thirteen
fair choices, with the corresponding pair results clamped to false when
the conditioned site is checked.

The lower bound applies to all identifying protocols. The control tuple
below counts which coordinates the answer determines. It puts no
restriction on the queries a protocol uses.
-/

namespace AsIfReal.ShiftLayer

open ShiftQuestions Finset
open GuardMean (answer cost clamp extra)

inductive Bit where
  | cube | normal | large | window | trig
  | sub | positive | pair | negative | high | odd | zero | sinc
  deriving Fintype, DecidableEq

abbrev Word := Bit → Bool
abbrev Aux := Bool × Bool

def root : Bit → Query
  | .cube => .cube
  | .normal => .normal
  | .large => .large
  | .window => .window
  | .trig => .trig
  | .sub => .sub
  | .positive => .positive
  | .pair => .pair
  | .negative => .negative
  | .high => .high
  | .odd => .odd
  | .zero => .zero
  | .sinc => .sinc

/-- One independent choice per site except for the second members of
the two pairs. The remaining two independent choices are in Aux. -/
def site : Bit → Nat
  | .cube => 43
  | .normal => 90
  | .large => 85
  | .window => 96
  | .trig => 10
  | .sub => 88
  | .positive => 149
  | .pair => 160
  | .negative => 153
  | .high => 11
  | .odd => 37
  | .zero => 87
  | .sinc => 124

def free (a : Aux) : Finset Bit :=
  univ.filter fun i => (match i with
    | .large => a.1
    | .pair => a.2
    | _ => true) = true

def pack (w : Nat → Bool) := ((w 101, w 171), fun i => w (site i))

theorem all_choices (a : Aux) (x : Word) : ∃ w, pack w = (a,x) := by
  refine ⟨fun i => match i with
    | 101 => a.1
    | 171 => a.2
    | 43 => x .cube
    | 90 => x .normal
    | 85 => x .large
    | 96 => x .window
    | 10 => x .trig
    | 88 => x .sub
    | 149 => x .positive
    | 160 => x .pair
    | 153 => x .negative
    | 11 => x .high
    | 37 => x .odd
    | 87 => x .zero
    | 124 => x .sinc
    | _ => false, ?_⟩
  exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

/-- An equivalent question table on the thirteen variables. -/
def atoms : Query → Finset Bit
  | .empty => ∅
  | .cube => {.cube}
  | .zero => {.zero}
  | .sub => {.cube, .sub}
  | .normal => {.cube, .normal}
  | .large => {.large}
  | .high => {.large, .high}
  | .window => {.large, .window}
  | .trig => {.large, .window, .trig}
  | .trigHigh => {.large, .window, .trig, .high}
  | .odd => {.large, .window, .trig, .odd}
  | .oddHigh => {.large, .window, .trig, .odd, .high}
  | .sinc => {.sinc}
  | .sincCube => {.cube, .sinc}
  | .sincWindow => {.large, .window, .sinc}
  | .sincTrig => {.large, .window, .trig, .sinc}
  | .sincHigh => {.large, .window, .trig, .high, .sinc}
  | .positive => {.cube, .positive}
  | .negative => {.cube, .normal, .negative}
  | .pair => {.cube, .pair}
  | .pairNormal => {.cube, .normal, .pair}

theorem faithful (w : Nat → Bool) (q : Query) :
    GuardMean.passes atoms q (clamp (free (pack w).1) (pack w).2) = passes w q := by
  rw [Bool.eq_iff_iff]
  have on (i : Bit) : i ∈ free (pack w).1 ↔
      (match i with | .large => w 101 | .pair => w 171 | _ => true) = true := by
    unfold free
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨mem_univ i, h⟩⟩
  cases q <;> simp [GuardMean.passes, atoms, clamp, on, passes, mask] <;>
    simp [pack, site] <;> tauto

theorem principal : GuardMean.Principal atoms root := by
  unfold GuardMean.Principal
  decide +kernel

/-- Only these five bits can affect how many coordinates are exposed. -/
abbrev Control := Bool × Bool × Bool × Bool × Bool
abbrev Others := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def selectBits (x : Word) : Control := (x .cube, x .normal, x .large, x .window, x .trig)

private def regroup : Control × Others ≃ Word where
  toFun := fun ⟨(c,n,l,w,t),(s,p,r,m,h,o,z,b)⟩ i => match i with
    | .cube => c
    | .normal => n
    | .large => l
    | .window => w
    | .trig => t
    | .sub => s
    | .positive => p
    | .pair => r
    | .negative => m
    | .high => h
    | .odd => o
    | .zero => z
    | .sinc => b
  invFun := fun x => (selectBits x,
    (x .sub, x .positive, x .pair, x .negative, x .high, x .odd, x .zero, x .sinc))
  left_inv := fun _ => rfl
  right_inv := fun _ => funext fun i => by cases i <;> rfl

def restrict (a : Aux) (v : Control) : Control :=
  (v.1, v.2.1, a.1 && v.2.2.1, v.2.2.2)

private theorem control (a : Aux) (v : Control) (r : Others) :
    selectBits (clamp (free a) (regroup (v,r))) = restrict a v := by
  simp [selectBits, clamp, free, regroup, restrict]

def total (f : Word → Nat) : Nat :=
  ∑ a : Aux, ∑ x : Word, f (clamp (free a) x)

def smallSum (f : Control → Nat) : Nat :=
  (∑ a : Aux, ∑ v : Control, f (restrict a v)) * 256

theorem sum_five (f : Control → Nat) :
    total (fun x => f (selectBits x)) = smallSum f := by
  unfold total smallSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp regroup, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [control, sum_const, card_univ, Nat.nsmul_eq_mul]
  rw [Nat.mul_comm, show Fintype.card Others = 256 by
    simp only [Others, Fintype.card_prod, Fintype.card_bool]]

private def active (v : Control) : Bit → Bool
  | .cube | .large | .zero | .sinc => true
  | .sub | .positive | .pair | .normal => v.1
  | .negative => v.1 && v.2.1
  | .high | .window => v.2.2.1
  | .trig => v.2.2.1 && v.2.2.2.1
  | .odd => v.2.2.1 && v.2.2.2.1 && v.2.2.2.2

def exposedCount (v : Control) : Nat :=
  4 + (if v.1 then 4 + v.2.1.toNat else 0) +
    (if v.2.2.1 then 2 + (if v.2.2.2.1 then 1 + v.2.2.2.2.toNat else 0) else 0)

private theorem count (x : Word) :
    (GuardMean.exposed atoms root x).card = exposedCount (selectBits x) := by
  have eq : GuardMean.exposed atoms root x = univ.filter (fun i => active (selectBits x) i) := by
    ext i
    let before : Bit → Finset Bit
      | .cube | .large | .zero | .sinc => ∅
      | .normal | .positive | .sub | .pair => {.cube}
      | .negative => {.cube, .normal}
      | .high | .window => {.large}
      | .trig => {.large, .window}
      | .odd => {.large, .window, .trig}
    have eq : (atoms (root i)).erase i = before i := by cases i <;> decide +kernel
    simp only [GuardMean.exposed, mem_filter, mem_univ, true_and, eq]
    cases i <;> simp [before, active, selectBits, and_assoc]
  have all : ∀ v : Control, (univ.filter (fun i => active v i)).card = exposedCount v := by
    decide +kernel
  rw [eq]
  exact all _

variable {Y : Type}

def Identifies (t : GuardMean.Tree Query Y) :=
  ∀ x y, answer atoms t x = answer atoms t y →
    ∀ q, GuardMean.passes atoms q x = GuardMean.passes atoms q y

def price (d : Nat) :=
  smallSum fun v => exposedCount v + extra (exposedCount v - d)

theorem mean_lower (t : GuardMean.Tree Query Y) (ok : Identifies t)
    (d : Nat) (cap : ∀ x, cost atoms t x ≤ d) :
    price d ≤ total (cost atoms t) := by
  have recovers := GuardMean.determined atoms root principal t (fun x y h i => ok x y h (root i))
  unfold price
  rw [← sum_five]
  unfold total
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [count] using
    GuardMean.lower atoms (free a) t _ recovers d (fun x => cap _)

theorem unrestricted (t : GuardMean.Tree Query Y) (ok : Identifies t) :
    227328 ≤ total (cost atoms t) := by
  obtain ⟨x,_,d⟩ := univ.exists_max_image (cost atoms t)
    ⟨fun _ => false, mem_univ _⟩
  refine le_trans ?_ (mean_lower t ok (cost atoms t x) (fun y => d y (mem_univ y)))
  have e : smallSum exposedCount = 227328 := by decide +kernel
  rw [← e]
  exact Nat.mul_le_mul_right _ (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun v _ => Nat.le_add_right _ _)

theorem bounds : price 11 = 230400 ∧ price 12 = 227840 ∧ price 13 = 227328 := by
  decide +kernel

end AsIfReal.ShiftLayer
