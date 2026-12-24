import AsIf.Machine.Fuel
import AsIf.Machine.Glue
import AsIf.Math64.TrigSide

/-!
The searches that compare a value with a midpoint: try `n` limbs with `side`, then `2n`, and return
the lowest bit of the first result that is not 0. `Going` is the invariant of that loop on both
machines. `asif_m64_more` stops the program at `2^54` limbs, so the loop always ends.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.Math64.TrigSide

namespace Doubling

/-- The search from `n` limbs on ends with the result `r`. -/
def Going (side : Nat → W) (r : W) (n : W64) : Prop :=
  0 < n.toNat ∧ n.toNat < 2^55 ∧ ∃ fuel, doubling side fuel n.toNat = some r

variable {side : Nat → W} {r : W} {n : W64}

theorem Going.first {yk : W} {fuel : Nat} (h : doubling side fuel (yk.toNat/64 + 5) = some r)
    (e : n.toNat = yk.toNat/64 + 5) : Going side r n := by
  have := yk.isLt
  exact ⟨by omega, by omega, fuel, e ▸ h⟩

/-- The start, for a search `f` that ends: its result is the limit that the contract has. -/
theorem Going.of_ends {f : Nat → Option W} {yk : W} (h : Ends f) (m : Mono f)
    (same : ∀ fuel, f fuel = doubling side fuel (yk.toNat/64 + 5)) (e : n.toNat = yk.toNat/64 + 5) :
    Going side (limit f) n := by
  obtain ⟨fuel, r⟩ := h.limit m
  exact Going.first ((same fuel).symm.trans r) e

/-- The result of `side` for `n` limbs decides. -/
theorem Going.stop (g : Going side r n) (h : side n.toNat ≠ 0#32) : side n.toNat &&& 1#32 = r := by
  obtain ⟨-, -, fuel, e⟩ := g
  cases fuel with
  | zero => cases e
  | succ fuel =>
    unfold doubling searchM at e
    simp only [bne_iff_ne.mpr h, Bool.cond_true] at e
    exact Option.some.inj e

/-- The next step has twice as many limbs, and is nearer to the end. -/
theorem Going.more (g : Going side r n) (h : side n.toNat = 0#32) (lt : n.toNat < 2^54) :
    Going side r (n + n) ∧ 2^55 - (n + n).toNat < 2^55 - n.toNat := by
  obtain ⟨n0, -, fuel, e⟩ := g
  have t : (n + n).toNat = 2*n.toNat := by rw [BitVec.toNat_add]; omega
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  cases fuel with
  | zero => cases e
  | succ fuel =>
    unfold doubling searchM at e
    have b : (side n.toNat != 0#32) = false := by rw [h]; rfl
    simp only [b, Bool.cond_false] at e
    exact ⟨fuel, by rw [t]; exact e⟩

theorem up_zero {s : W} : up s = 0#64 ↔ s = 0#32 :=
  ⟨fun h => by rw [← lo_up s, h]; rfl, fun h => by rw [h]; rfl⟩

/-- `test eax, eax` and `jne` after the call of `side`. -/
theorem x86_again (s : W) : (Bi.xor.eval (Bi.eq.eval (Bi.and.eval ((Un.zext 32).eval (up s))
    ((Un.zext 32).eval (up s))) 0#64) 1#64 == 0#64) = (s == 0#32) := by
  have e : Bi.and.eval ((Un.zext 32).eval (up s)) ((Un.zext 32).eval (up s)) = up s := by
    show up (lo (up s)) &&& up (lo (up s)) = up s
    rw [lo_up, BitVec.and_self]
  rw [e]
  show ((cond (up s == 0#64) 1#64 0#64 ^^^ 1#64 : W64) == 0#64) = _
  by_cases h : s = 0#32
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (fun e => h (up_zero.mp e))]; rfl

/-- `cbnz w0` after the call of `side`. -/
theorem arm_again (s : W) : ((Un.zext 32).eval (up s) == 0#64) = (s == 0#32) := by
  rw [show (Un.zext 32).eval (up s) = up s from congrArg up (lo_up s)]
  by_cases h : s = 0#32
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne fun e => h (up_zero.mp e)]

/-- The bit that is returned. -/
theorem last_bit (s : W) : lo (Bi.and.eval ((Un.zext 32).eval (up s)) 1#64) = s &&& 1#32 := by
  show lo (up (lo (up s)) &&& up 1#32) = _
  rw [lo_up, up_and, lo_up]

/-- The first number of limbs, as both machines compute it with 32-bit instructions. -/
theorem first_size (yk : W64) : ((Un.zext 32).eval
    (Bi.shr.eval ((Un.zext 32).eval yk) 6#64 + 5#64)).toNat = (lo yk).toNat/64 + 5 := by
  show (up (lo (up (lo yk) >>> 6 + 5#64))).toNat = _
  have := (lo yk).isLt
  rw [toNat_up]
  unfold lo at this ⊢
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_up,
    Nat.shiftRight_eq_div_pow, show (5#64).toNat = 5 from rfl]
  omega

end Doubling

end AsIf.Machine
