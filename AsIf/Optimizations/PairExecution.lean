import AsIf.X86.PairKernel
import AsIf.AArch64.ISA
import AsIf.RISCV.VectorLength

/-!
Execution contracts for a binary operation returning two binary32 words
per lane. Preserve each ISA model's distinct framing conditions. The RVV
lemma lifts a result for maximal VL to every legal choice, provided
the rest of the block cannot reconfigure VL.
-/

namespace AsIf.PairExecution

abbrev Op := BitVec 32 → BitVec 32 → BitVec 32
abbrev Contract := BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Prop

section AVX
open X86 X86.ISA

def AVX512 (code : Code) (rel : Contract) : Prop :=
  ∀ {p : Permissions} {s : Machine}
    (_ : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (_ : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (_ : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (_ : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (_ : p.stack (s.reg rsp).toNat)
    (_ : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (_ : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (_ : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat),
    ∃ t, ISA.Run p code 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let x := readD s.mem ((s.reg rdx).toNat + 4*i.val)
        let y := readD s.mem ((s.reg rcx).toNat + 4*i.val)
        rel x y
          (readD t.mem ((s.reg rdi).toNat + 4*i.val))
          (readD t.mem ((s.reg rsi).toNat + 4*i.val)))

end AVX

section ARM
open AArch64.ISA

def NEON (bytes : List Byte) (rel : Contract) : Prop :=
  ∀ (s : State) (n : Nat)
    (_ : n < 2 ^ 64)
    (_ : s.x 4 = BitVec.ofNat 64 n)
    (_ : (s.x 0).toNat + 16 * n < 2 ^ 64)
    (_ : (s.x 1).toNat + 16 * n < 2 ^ 64)
    (_ : (s.x 2).toNat + 16 * n < 2 ^ 64)
    (_ : (s.x 3).toNat + 16 * n < 2 ^ 64)
    (_ : (s.x 0).toNat + 16 * n ≤ (s.x 1).toNat ∨ (s.x 1).toNat + 16 * n ≤ (s.x 0).toNat)
    (_ : (s.x 0).toNat + 16 * n ≤ (s.x 2).toNat ∨ (s.x 2).toNat + 16 * n ≤ (s.x 0).toNat)
    (_ : (s.x 0).toNat + 16 * n ≤ (s.x 3).toNat ∨ (s.x 3).toNat + 16 * n ≤ (s.x 0).toNat)
    (_ : (s.x 1).toNat + 16 * n ≤ (s.x 2).toNat ∨ (s.x 2).toNat + 16 * n ≤ (s.x 1).toNat)
    (_ : (s.x 1).toNat + 16 * n ≤ (s.x 3).toNat ∨ (s.x 3).toNat + 16 * n ≤ (s.x 1).toNat),
    ∃ sFinal,
      Run bytes 0 s sFinal ∧
      (∀ r : XReg, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → sFinal.x r = s.x r) ∧
      (∀ k < n, ∀ i : Fin 4,
        let x := loadVec4 s.mem ((s.x 2).toNat + 16*k) i
        let y := loadVec4 s.mem ((s.x 3).toNat + 16*k) i
        rel x y
          (loadVec4 sFinal.mem ((s.x 0).toNat + 16*k) i)
          (loadVec4 sFinal.mem ((s.x 1).toNat + 16*k) i)) ∧
      (∀ p,
        (p < (s.x 0).toNat ∨ (s.x 0).toNat + 16*n ≤ p) →
        (p < (s.x 1).toNat ∨ (s.x 1).toNat + 16*n ≤ p) →
        sFinal.mem p = s.mem p)

end ARM

section Vector
open RISCV.ISA RISCV.VectorLength

def Separate (s : State) (k : Nat) :=
  (s.readX 10).toNat + 4*k ≤ (s.readX 11).toNat ∨
  (s.readX 11).toNat + 4*k ≤ (s.readX 10).toNat

def RVV (bytes : List Byte) (ops : List Instr) (rel : Contract) : Prop :=
  ∀ (s : State) (k : Nat) (_ : Allowed (s.readX 14).toNat s.vlmax k) (_ : Separate s k),
    decodeBytes bytes = some ops ∧
    let t := run s k ops
    let ps := (s.readX 10).toNat
    let pe := (s.readX 11).toNat
    (∀ r : Reg, r ≠ 5 → t.readX r = s.readX r) ∧
    (∀ i < k,
      let x := readD s.mem ((s.readX 12).toNat + 4*i)
      let y := readD s.mem ((s.readX 13).toNat + 4*i)
      rel x y (readD t.mem (ps+4*i)) (readD t.mem (pe+4*i))) ∧
    (∀ p, (p < ps ∨ ps+4*k ≤ p) → (p < pe ∨ pe+4*k ≤ p) → t.mem p = s.mem p)

def Maximal (ops : List Instr) (high low : Op) : Prop :=
  ∀ s : State, Separate s (min (s.readX 14).toNat s.vlmax) →
    let t := eval s ops
    let k := min (s.readX 14).toNat s.vlmax
    let ps := (s.readX 10).toNat
    let pe := (s.readX 11).toNat
    let a := (s.readX 12).toNat
    let b := (s.readX 13).toNat
    (∀ r : Reg, r ≠ 5 → t.readX r = s.readX r) ∧
    (∀ i < k, readD t.mem (ps+4*i) = high (readD s.mem (a+4*i)) (readD s.mem (b+4*i))) ∧
    (∀ i < k, readD t.mem (pe+4*i) = low (readD s.mem (a+4*i)) (readD s.mem (b+4*i))) ∧
    (∀ p, (p < ps ∨ ps+4*k ≤ p) → (p < pe ∨ pe+4*k ≤ p) → t.mem p = s.mem p)

theorem lift {bytes : List Byte} {ops : List Instr} {high low : Op} {rel : Contract}
    (decode : decodeBytes bytes = some ops)
    (head : ops = .vsetvliE32M1 5 14 :: ops.tail)
    (rest : ops.tail.all fixed)
    (maximal : Maximal ops high low)
    (spec : ∀ x y, rel x y (high x y) (low x y)) :
    RVV bytes ops rel := by
  intro s k hk disjoint
  have same : run s k ops = { eval { s with vlmax := k } ops with vlmax := s.vlmax } := by
    rw [head]
    exact capacity s 5 14 ops.tail (by decide) hk rest
  let u : State := {s with vlmax := k}
  have len : min (u.readX 14).toNat u.vlmax = k := Nat.min_eq_right hk.2.2.1
  have body := maximal u (by rw [len]; exact disjoint)
  dsimp only at body ⊢
  rw [len] at body
  rw [same]
  obtain ⟨regs,hi,lo,frame⟩ := body
  refine ⟨decode,regs,?_,frame⟩
  intro i bound
  change rel _ _ (readD (eval u ops).mem _) (readD (eval u ops).mem _)
  erw [hi i bound,lo i bound]
  exact spec _ _

end Vector
end AsIf.PairExecution
