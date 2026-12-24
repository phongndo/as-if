import AsIf.Machine.Contract
import AsIf.Machine.Memory

/-!
The hypotheses of the contracts can be met: for every program whose chunks do not overlap there is a
machine with the program in memory, a stack, and any values in the other registers. So a theorem
that starts with `Ready` is about something.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- The chunks are inside of the first `size` bytes and do not overlap. The kernel checks it. -/
def separate (size : Nat) : List Chunk → Bool
  | [] => true
  | c::cs => Nat.ble (c.off + c.size) size &&
      (cs.all fun d => Nat.ble (c.off + c.size) d.off || Nat.ble (d.off + d.size) c.off) &&
      separate size cs

/-- The byte `a` of the program. -/
def imageByte : List Chunk → Nat → Nat
  | [], _ => 0
  | c::cs, a => cond (Nat.ble c.off a && Nat.blt a (c.off + c.size)) (c.byte a) (imageByte cs a)

theorem imageByte_eq {size : Nat} : ∀ {P : List Chunk}, separate size P = true → ∀ c ∈ P, ∀ a,
    c.off ≤ a → a < c.off + c.size → imageByte P a = c.byte a
  | c::cs, h, d, m, a, l, u => by
    simp only [separate, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    cases m with
    | head =>
      have : (Nat.ble c.off a && Nat.blt a (c.off + c.size)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
      simp only [imageByte, this, Bool.cond_true]
    | tail _ m =>
      have o := h.1.2 d m
      have : (Nat.ble c.off a && Nat.blt a (c.off + c.size)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
      simp only [imageByte, this, Bool.cond_false]
      exact imageByte_eq h.2 d m a l u

theorem separate_room {size : Nat} : ∀ {P : List Chunk}, separate size P = true → ∀ c ∈ P,
    c.off + c.size ≤ size
  | c::cs, h, d, m => by
    simp only [separate, Bool.and_eq_true, Nat.ble_eq] at h
    cases m with
    | head => exact h.1.1
    | tail _ m => exact separate_room h.2 d m

theorem byte_lt (c : Chunk) (i : Nat) : c.byte i < 256 := Nat.mod_lt _ (by decide)

/-- The machine at the first instruction of the function at `entry`: the program is at `0x100000`,
and the stack pointer is `16 * top + A.mod`, above all the program. -/
theorem exists_ready (A : Abi) (P : List Chunk) (size entry frame top : Nat) (mode : W64 → Bool)
    (ctl : W64) (regs : Nat → W64) (hP : separate size P = true) (hm : mode ctl = true)
    (hf : 0x100000 + size + frame ≤ 16 * top) (ht : 16 * top < 2^40) (mod : A.mod < 16) (unit : A.unit = 16) :
    ∃ E s, E.mode = mode ∧ s.pc = E.base + BitVec.ofNat 64 entry ∧ Ready A P E frame s ∧
      ∀ r, r ≠ A.sp → s.reg r = regs r := by
  refine ⟨{
      base := 0x100000#64, size := size, mode := mode, nan1 := fun _ _ a => a,
      nan2 := fun _ _ a _ => a, nan3 := fun _ _ a _ _ => a, junk := fun _ _ => 0#64,
      ext := fun _ _ _ => False }, {
      reg := fun r => if r = A.sp then BitVec.ofNat 64 (16 * top + A.mod) else regs r
      mem := fun a => BitVec.ofNat 8 (imageByte P (a - 0x100000))
      rd := fun _ => true, wr := fun a => decide (0x100000 + size ≤ a)
      pc := 0x100000#64 + BitVec.ofNat 64 entry, ctl := ctl, tick := 0 }, rfl, rfl, ?_, ?_⟩
  · have sp : (BitVec.ofNat 64 (16 * top + A.mod)).toNat = 16 * top + A.mod := by
      rw [BitVec.toNat_ofNat]; omega
    have base : (0x100000#64).toNat = 0x100000 := rfl
    exact {
      program := fun c m => {
        size := separate_room hP c m
        room := fun _ => by have := separate_room hP c m; dsimp only; rw [base]; omega
        rd := fun _ _ _ => rfl
        wr := fun i _ u => by
          have := separate_room hP c m
          dsimp only; rw [base, decide_eq_false_iff_not]; omega
        byte := fun i l u => by
          dsimp only
          rw [base, Nat.add_sub_cancel_left, imageByte_eq hP c m i l u, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (byte_lt c i) }
      mode := hm
      align := by simp only [ite_true, sp, unit]; omega
      room := by simp only [ite_true, sp]; omega
      stack := fun a l _ => by
        simp only [ite_true, sp] at l
        exact decide_eq_true (by omega)
      sub := fun _ _ => rfl
      back := fun _ => allowed_iff.2 ⟨by simp only [ite_true, sp]; omega, fun _ _ => rfl⟩ }
  · intro r h
    simp only [ite_eq_right h]

end AsIf.Machine
