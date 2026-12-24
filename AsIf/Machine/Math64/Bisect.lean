import AsIf.Machine.Word

/-!
The loop of `asif_m64_rsqrt_search` and `asif_m64_hypot_search`: 54 steps, each of which adds a bit
to a number if a test still holds. `Going` is the invariant for a counter that goes down from 54.
-/

namespace AsIf.Machine.Bisect

open AsIf.Math64

/-- The state after `k` steps with the test `p`: the number and the next bit. -/
def search (p : W64 → Bool) (k : Nat) : W64 × W64 :=
  loop (fun _ (s : W64 × W64) => (cond (p (s.1 + s.2)) (s.1 + s.2) s.1, s.2 >>> 1)) k
    (0#64, 0x20000000000000#64)

/-- What holds at the head of the loop: `54 - n` steps are done. -/
def Going (p : W64 → Bool) (y b n : W64) : Prop :=
  0 < n.toNat ∧ n.toNat ≤ 54 ∧ search p (54 - n.toNat) = (y, b)

theorem search_next {p : W64 → Bool} {y b : W64} {k : Nat} (h : search p k = (y, b)) :
    search p (k+1) = (cond (p (y + b)) (y + b) y, b >>> 1) := by
  unfold search at h ⊢
  rw [loop, h]

theorem going_first (p : W64 → Bool) : Going p 0#64 0x20000000000000#64 54#64 :=
  ⟨by decide, by decide, by unfold search; rfl⟩

attribute [local irreducible] search

variable {p : W64 → Bool} {y b n y' : W64}

theorem pred_toNat (h : 0 < n.toNat) : (n + 0xffffffffffffffff#64).toNat = n.toNat - 1 := by
  have := n.isLt
  rw [BitVec.toNat_add, show (0xffffffffffffffff#64).toNat = 2^64 - 1 from rfl]
  omega

theorem going_less (h : Going p y b n) : (n + 0xffffffffffffffff#64).toNat < n.toNat := by
  have := pred_toNat h.1
  have := h.1
  omega

theorem going_next (h : Going p y b n) (hy : y' = cond (p (y + b)) (y + b) y) {k : Nat}
    (hk : 54 - n.toNat + 1 = k) : search p k = (y', b >>> 1) := by
  have e := search_next h.2.2
  rw [hk, ← hy] at e
  exact e

/-- One step of the loop. -/
theorem going_step (h : Going p y b n) (z : n + 0xffffffffffffffff#64 ≠ 0#64)
    (hy : y' = cond (p (y + b)) (y + b) y) :
    Going p y' (b >>> 1) (n + 0xffffffffffffffff#64) := by
  have e := pred_toNat h.1
  have z' : (n + 0xffffffffffffffff#64).toNat ≠ 0 := fun c => z (BitVec.eq_of_toNat_eq c)
  have h0 := h.1
  have h1 := h.2.1
  exact ⟨by omega, by omega, going_next h hy (by omega)⟩

/-- The last step. -/
theorem going_last (h : Going p y b n) (z : n + 0xffffffffffffffff#64 = 0#64)
    (hy : y' = cond (p (y + b)) (y + b) y) : (search p 54).1 = y' := by
  have e := pred_toNat h.1
  rw [z, BitVec.toNat_ofNat, Nat.zero_mod] at e
  have h0 := h.1
  rw [going_next h hy (show 54 - n.toNat + 1 = 54 by omega)]

/-! ### The operations of the two programs -/

theorem beq_bit (c : Bool) : (bit64 c == 0#64) = !c := by cases c <;> rfl

/-- The odd number between twice the old number and twice the new one. -/
theorem twice_pred (y b : W64) :
    Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64 = 2#64 * (y + b) - 1#64 := by
  show (b + y) <<< ((1#64).toNat % 64) + _ = _
  rw [show (1#64).toNat % 64 = 1 from rfl, BitVec.add_comm b y]
  generalize y + b = x
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (0xffffffffffffffff#64).toNat = 2^64 - 1 from rfl,
    show (1#64).toNat = 1 from rfl, show (2#64).toNat = 2 from rfl]
  omega

/-- x86 compares the new counter with zero. -/
theorem count_x86 (x : W64) : ((Bi.eq.eval x 0#64 == 0#64) = false → x = 0#64) ∧
    ((Bi.eq.eval x 0#64 == 0#64) = true → x ≠ 0#64) := by
  rw [show Bi.eq.eval x 0#64 = bit64 (x == 0#64) from rfl, beq_bit, Bool.not_eq_false',
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  exact ⟨id, id⟩

/-- AArch64 compares the old counter with one. -/
theorem count_arm (n : W64) :
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = false → n + 0xffffffffffffffff#64 ≠ 0#64) ∧
    ((Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 == 0#64) = true → n + 0xffffffffffffffff#64 = 0#64) := by
  have one : n = 1#64 ↔ n + 0xffffffffffffffff#64 = 0#64 := by
    have h := n.isLt
    have e : (n + 0xffffffffffffffff#64).toNat = (n.toNat + (2^64-1)) % 2^64 :=
      BitVec.toNat_add _ _
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, e, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl]
    omega
  rw [show Bi.eq.eval (Bi.eq.eval n 1#64) 0#64 = bit64 (bit64 (n == 1#64) == 0#64) from rfl, beq_bit,
    beq_bit, Bool.not_not, beq_eq_false_iff_ne, beq_iff_eq, Ne, one]
  exact ⟨id, id⟩

end AsIf.Machine.Bisect
