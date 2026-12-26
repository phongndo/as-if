import AsIf.RISCV.ISA
import AsIf.AArch64.ISA

/-!
The straight-line evaluators fold the entire decoded list and treat a return
as an identity step. Check that stopping at the first return consumes the
whole list and produces the same model state. Neither model follows the
return address into the caller.
-/

namespace LeafReturns

variable {I S : Type} [DecidableEq I]

/-- Running out of instructions before a return is failure. -/
def halt (step : S → I → S) (ret : I) (s : S) : List I → Option S
  | [] => none
  | i :: rest => if i = ret then some s else halt step ret (step s i) rest

private def lastOnly (ret : I) : List I → Bool
  | [] => false
  | i :: rest => if i = ret then rest.isEmpty else lastOnly ret rest

private theorem split (ret : I) (ops : List I) (ok : lastOnly ret ops = true) :
    ∃ body, ops = body ++ [ret] ∧ ret ∉ body := by
  induction ops with
  | nil => cases ok
  | cons i rest ih =>
    by_cases hi : i = ret
    · subst i
      simp [lastOnly] at ok
      exact ⟨[], by simp [ok]⟩
    · simp [lastOnly, hi] at ok
      obtain ⟨body, rfl, absent⟩ := ih ok
      exact ⟨i :: body, by simp [Ne.symm hi, absent]⟩

private theorem sound (step : S → I → S) (ret : I) (idle : ∀ s, step s ret = s)
    (decoded : Option (List I)) (ok : decoded.any (lastOnly ret) = true) :
    ∃ body, decoded = some (body ++ [ret]) ∧ ret ∉ body ∧
      ∀ s, halt step ret s (body ++ [ret]) = some ((body ++ [ret]).foldl step s) := by
  cases decoded with
  | none => cases ok
  | some ops =>
    obtain ⟨body, rfl, absent⟩ := split ret ops ok
    refine ⟨body, rfl, absent, ?_⟩
    clear ok
    induction body with
    | nil => simp [halt, idle]
    | cons i tail ih =>
      simp only [List.mem_cons, not_or] at absent
      intro s
      simpa only [List.cons_append, List.foldl_cons, halt, ite_eq_right (Ne.symm absent.1)]
        using ih absent.2 (step s i)

namespace RISCV
open AsIf.RISCV.ISA

def Finishes (bs : List Byte) : Prop :=
  ∃ body, decodeBytes bs = some (body ++ [.ret]) ∧ Instr.ret ∉ body ∧
    ∀ s, halt step .ret s (body ++ [.ret]) = some (eval s (body ++ [.ret]))

def check (bs : List Byte) : Bool := (decodeBytes bs).any (lastOnly .ret)

theorem prove (bs : List Byte) (h : check bs = true) : Finishes bs :=
  sound step .ret (fun _ => rfl) (decodeBytes bs) h

-- addi t0, zero, 1 and the compressed return.
example : Finishes [0x93, 0x02, 0x10, 0, 0x82, 0x80] := prove _ (by decide +kernel)
example : check [0x82, 0x80, 0x93, 0x02, 0x10, 0] = false := by decide +kernel
example : check [0x82, 0x80, 0x93, 0x02, 0x10, 0, 0x82, 0x80] = false := by decide +kernel
example : check [0x93, 0x02, 0x10, 0] = false := by decide +kernel

end RISCV

namespace AArch64
open AsIf.AArch64.ISA

def Finishes (bs : List Byte) : Prop :=
  ∃ body, decodeBytes bs = some (body ++ [.ret]) ∧ Instr.ret ∉ body ∧
    ∀ s, halt step .ret s (body ++ [.ret]) = some (eval s (body ++ [.ret]))

def check (bs : List Byte) : Bool := (decodeBytes bs).any (lastOnly .ret)

theorem prove (bs : List Byte) (h : check bs = true) : Finishes bs :=
  sound step .ret (fun _ => rfl) (decodeBytes bs) h

-- movi v0.4s, #0 and ret.
example : Finishes [0, 4, 0, 0x4f, 0xc0, 3, 0x5f, 0xd6] := prove _ (by decide +kernel)
example : check [0xc0, 3, 0x5f, 0xd6, 0, 4, 0, 0x4f] = false := by decide +kernel
example : check [0xc0, 3, 0x5f, 0xd6, 0, 4, 0, 0x4f, 0xc0, 3, 0x5f, 0xd6] = false :=
  by decide +kernel
example : check [0, 4, 0, 0x4f] = false := by decide +kernel

end AArch64
end LeafReturns
