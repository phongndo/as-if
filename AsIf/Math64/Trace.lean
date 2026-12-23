import AsIf.Float64.Program
import AsIf.Math64.Source.Base

/-!
A straight-line C function and its list of operations compute the same registers.
`steps_run` turns a run into one equation per operation, in the words of `C.lean`.
Rewriting the C definition with these equations from right to left folds it, from the
innermost call outwards, into registers.
-/

namespace AsIf.Math64
open Float64.Program

def width : Op → Nat
  | .twoProd _ _ | .twoSum _ _ | .fastTwoSum _ _ => 2
  | _ => 1

/-- The operands of an operation come before register `n`. -/
def ready (n : Nat) : Op → Bool
  | .const _ => true
  | .neg a => Nat.blt a n
  | .add a b | .sub a b | .mul a b | .scale a b | .div a b | .twoProd a b | .twoSum a b
  | .fastTwoSum a b =>
    Nat.blt a n && Nat.blt b n
  | .fused a b c => Nat.blt a n && Nat.blt b n && Nat.blt c n

def ordered : List Op → Nat → Bool
  | [], _ => true
  | o::p, n => ready n o && ordered p (n + width o)

/-- Register `n` holds the result of the operation. -/
def Step (R : List W64) (n : Nat) : Op → Prop
  | .const _ => True
  | .neg a => dneg (reg R a) = reg R n
  | .add a b => dadd (reg R a) (reg R b) = reg R n
  | .sub a b => dsub (reg R a) (reg R b) = reg R n
  | .mul a b | .scale a b => dmul (reg R a) (reg R b) = reg R n
  | .fused a b c => dfma (reg R a) (reg R b) (reg R c) = reg R n
  | .div a b => ddiv (reg R a) (reg R b) = reg R n
  | .twoProd a b => asif_m64_two_prod (reg R a) (reg R b) = ⟨reg R n, reg R (n+1)⟩
  | .twoSum a b => asif_m64_two_sum (reg R a) (reg R b) = ⟨reg R n, reg R (n+1)⟩
  | .fastTwoSum a b => asif_m64_fast_two_sum (reg R a) (reg R b) = ⟨reg R n, reg R (n+1)⟩

/-- The registers that hold constants. They are substituted into the other equations. -/
def Consts (R : List W64) : List Op → Nat → Prop
  | [], _ => True
  | .const w :: p, n => reg R n = w ∧ Consts R p (n+1)
  | o::p, n => Consts R p (n + width o)

def Steps (R : List W64) : List Op → Nat → Prop
  | [], _ => True
  | o::p, n => Step R n o ∧ Steps R p (n + width o)

theorem step_run {l : List W64} {o : Op} {p : List Op} (ok : ready l.length o = true) :
    Step (run p (l ++ exec l o)) l.length o := by
  have old {a : Nat} (h : Nat.blt a l.length = true) : reg (run p (l ++ exec l o)) a = reg l a := by
    have h := Nat.blt_eq.mp h
    rw [reg_run p (by rw [List.length_append]; omega)]
    simp only [reg, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  have new {k : Nat} (h : k < (exec l o).length) :
      reg (run p (l ++ exec l o)) (l.length + k) = reg (exec l o) k := by
    rw [reg_run p (by rw [List.length_append]; omega)]
    simp only [reg, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have first := new (k := 0) (by cases o <;> simp [exec])
  rw [Nat.add_zero] at first
  cases o with
  | const w => trivial
  | neg a =>
    simp only [Step, first, old ok]; rfl
  | add a b | sub a b | mul a b | scale a b | div a b =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [Step, first, old ok.1, old ok.2]; rfl
  | fused a b c =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [Step, first, old ok.1.1, old ok.1.2, old ok.2]; rfl
  | twoProd a b | twoSum a b | fastTwoSum a b =>
    simp only [ready, Bool.and_eq_true] at ok
    have second := new (k := 1) (by simp [exec])
    simp only [Step, first, second, old ok.1, old ok.2]; rfl

theorem exec_length (l : List W64) (o : Op) : (exec l o).length = width o := by
  cases o <;> rfl

theorem steps_run {p : List Op} {l : List W64} (ok : ordered p l.length = true) :
    Steps (run p l) p l.length := by
  induction p generalizing l with
  | nil => trivial
  | cons o p ih =>
    simp only [ordered, Bool.and_eq_true] at ok
    refine ⟨step_run ok.1, ?_⟩
    have := ih (l := l ++ exec l o) (by rw [List.length_append, exec_length]; exact ok.2)
    rwa [List.length_append, exec_length] at this

theorem consts_run {p : List Op} {l : List W64} : Consts (run p l) p l.length := by
  induction p generalizing l with
  | nil => trivial
  | cons o p ih =>
    have := ih (l := l ++ exec l o)
    rw [List.length_append, exec_length] at this
    cases o with
    | const w =>
      refine ⟨?_, this⟩
      change reg (run p (l ++ [w])) l.length = w
      rw [reg_run p (by simp)]
      simp [reg]
    | _ => exact this

/-- **The equations of a run**, with a name for its registers. For a function with two inputs:
```
obtain ⟨R, hR⟩ : ∃ R, run program [a, b] = R := ⟨_, rfl⟩
obtain ⟨h, c, old⟩ := trace (n := 2) hR rfl (by decide)
have h0 : a = reg R 0 := old 0 (by decide)
have h1 : b = reg R 1 := old 1 (by decide)
```
Then `simp only [program, Consts, ...] at c`, `simp only [program, Steps, Step, width, c] at h` and
`simp only [definition, h]`, as in `AsIf.Float64.Example`. -/
theorem trace {p : List Op} {l R : List W64} {n : Nat} (run : run p l = R) (len : l.length = n)
    (ok : ordered p n = true) :
    Steps R p n ∧ Consts R p n ∧ ∀ i < n, reg l i = reg R i := by
  subst run len
  exact ⟨steps_run ok, consts_run, fun i lt => (reg_run p lt).symm⟩

end AsIf.Math64
