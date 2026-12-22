import AsIf.Float.Program
import AsIf.MathCore.Source

/-!
A straight-line C function and its list of operations compute the same registers.
`steps_run` turns a run into one equation per operation, in the words of `C.lean`.
Rewriting the C definition with these equations from right to left folds it, from the
innermost call outwards, into registers.
-/

namespace AsIf.MathCore
open Program EFT.Lane

def width : Op → Nat
  | .twoProd _ _ | .twoSum _ _ => 2
  | _ => 1

/-- The operands of an operation come before register `n`. -/
def ready (n : Nat) : Op → Bool
  | .const _ => true
  | .neg a => Nat.blt a n
  | .add a b | .sub a b | .mul a b | .div a b | .twoProd a b | .twoSum a b =>
    Nat.blt a n && Nat.blt b n
  | .fused a b c => Nat.blt a n && Nat.blt b n && Nat.blt c n

def ordered : List Op → Nat → Bool
  | [], _ => true
  | o::p, n => ready n o && ordered p (n + width o)

/-- Register `n` holds the result of the operation. -/
def Step (R : List W) (n : Nat) : Op → Prop
  | .const _ => True
  | .neg a => fneg (get R a) = get R n
  | .add a b => fadd (get R a) (get R b) = get R n
  | .sub a b => fsub (get R a) (get R b) = get R n
  | .mul a b => fmul (get R a) (get R b) = get R n
  | .fused a b c => fmaf (get R a) (get R b) (get R c) = get R n
  | .div a b => fdiv (get R a) (get R b) = get R n
  | .twoProd a b => asif_df_2prod (get R a) (get R b) = ⟨get R n, get R (n+1)⟩
  | .twoSum a b => asif_df_2sum (get R a) (get R b) = ⟨get R n, get R (n+1)⟩

/-- The registers that hold constants. They are substituted into the other equations. -/
def Consts (R : List W) : List Op → Nat → Prop
  | [], _ => True
  | .const w :: p, n => get R n = w ∧ Consts R p (n+1)
  | o::p, n => Consts R p (n + width o)

def Steps (R : List W) : List Op → Nat → Prop
  | [], _ => True
  | o::p, n => Step R n o ∧ Steps R p (n + width o)

theorem step_run {l : List W} {o : Op} {p : List Op} (ok : ready l.length o = true) :
    Step (run p (l ++ exec l o)) l.length o := by
  have old {a : Nat} (h : Nat.blt a l.length = true) : get (run p (l ++ exec l o)) a = get l a := by
    have h := Nat.blt_eq.mp h
    rw [get_run p (by rw [List.length_append]; omega)]
    simp only [Program.get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  have new {k : Nat} (h : k < (exec l o).length) :
      get (run p (l ++ exec l o)) (l.length + k) = get (exec l o) k := by
    rw [get_run p (by rw [List.length_append]; omega)]
    simp only [Program.get, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have first := new (k := 0) (by cases o <;> simp [exec])
  rw [Nat.add_zero] at first
  cases o with
  | const w => trivial
  | neg a =>
    simp only [Step, first, old ok]; rfl
  | add a b | sub a b | mul a b | div a b =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [Step, first, old ok.1, old ok.2]; rfl
  | fused a b c =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [Step, first, old ok.1.1, old ok.1.2, old ok.2]; rfl
  | twoProd a b | twoSum a b =>
    simp only [ready, Bool.and_eq_true] at ok
    have second := new (k := 1) (by simp [exec])
    simp only [Step, first, second, old ok.1, old ok.2]; rfl

theorem exec_length (l : List W) (o : Op) : (exec l o).length = width o := by
  cases o <;> rfl

theorem steps_run {p : List Op} {l : List W} (ok : ordered p l.length = true) :
    Steps (run p l) p l.length := by
  induction p generalizing l with
  | nil => trivial
  | cons o p ih =>
    simp only [ordered, Bool.and_eq_true] at ok
    refine ⟨step_run ok.1, ?_⟩
    have := ih (l := l ++ exec l o) (by rw [List.length_append, exec_length]; exact ok.2)
    rwa [List.length_append, exec_length] at this

theorem consts_run {p : List Op} {l : List W} : Consts (run p l) p l.length := by
  induction p generalizing l with
  | nil => trivial
  | cons o p ih =>
    have := ih (l := l ++ exec l o)
    rw [List.length_append, exec_length] at this
    cases o with
    | const w =>
      refine ⟨?_, this⟩
      change get (run p (l ++ [w])) l.length = w
      rw [get_run p (by simp)]
      simp [Program.get]
    | _ => exact this

end AsIf.MathCore
