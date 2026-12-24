import AsIf.Machine.Math64.LnSide
import AsIf.Machine.Math64.TanSide

/-!
The search of `asif_m64_ln_side`: try `ln_try` with 7 limbs, then with twice as many, until its
result is not 0. The answer is whether that result is 1. `Going` is the invariant of the loop, as in
`Doubling.lean`, for a side of 64 bits.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

namespace LnSearch

/-- The search of `asif_m64_ln_side`, for any `side`. -/
def search (side : Nat → W64) (fuel start : Nat) : Option W :=
  searchM (fun n => cond (side n != 0#64) (some (some (bit (side n == 1#64)))) (some none))
    (fun n => 2*n) fuel start

theorem ln_side_eq (fuel : Nat) (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64)
    (ez : W) : asif_m64_ln_side fuel minus y s mb eb mz ez =
      search (asif_m64_ln_try minus y s mb eb mz ez) fuel 7 := rfl

/-- The search from `n` limbs on ends with the result `r`. -/
def Going (side : Nat → W64) (r : W) (n : W64) : Prop :=
  7 ≤ n.toNat ∧ n.toNat < 2^55 ∧ ∃ fuel, search side fuel n.toNat = some r

variable {side : Nat → W64} {r : W} {n : W64}

theorem Going.of_ends {f : Nat → Option W} (h : Ends f) (m : Mono f)
    (same : ∀ fuel, f fuel = search side fuel 7) : Going side (limit f) 7#64 := by
  obtain ⟨fuel, r⟩ := h.limit m
  exact ⟨by decide, by decide, fuel, (same fuel).symm.trans r⟩

/-- A result that is not 0 decides. -/
theorem Going.stop (g : Going side r n) (h : side n.toNat ≠ 0#64) :
    bit (side n.toNat == 1#64) = r := by
  obtain ⟨-, -, fuel, e⟩ := g
  cases fuel with
  | zero => cases e
  | succ fuel =>
    unfold search searchM at e
    simp only [bne_iff_ne.mpr h, Bool.cond_true] at e
    exact Option.some.inj e

/-- The next step has twice as many limbs, and is nearer to the end. -/
theorem Going.more (g : Going side r n) (h : side n.toNat = 0#64) (lt : n.toNat < 2^54) :
    Going side r (n + n) ∧ 2^55 - (n + n).toNat < 2^55 - n.toNat := by
  obtain ⟨n0, -, fuel, e⟩ := g
  have t : (n + n).toNat = 2*n.toNat := by rw [BitVec.toNat_add]; omega
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  cases fuel with
  | zero => cases e
  | succ fuel =>
    unfold search searchM at e
    have b : (side n.toNat != 0#64) = false := by rw [h]; rfl
    simp only [b, Bool.cond_false] at e
    exact ⟨fuel, by rw [t]; exact e⟩

/-- The side that `asif_m64_ln_side(i, y, s, mb, eb, mz, ez)` asks for. -/
abbrev tried (i y s mb eb mz ez : W64) : Nat → W64 :=
  asif_m64_ln_try (lo i) y (lo s) mb (lo eb) mz (lo ez)

/-- The result of the contract. -/
noncomputable abbrev answer (i y s mb eb mz ez : W64) : W :=
  limit fun n => asif_m64_ln_side n (lo i) y (lo s) mb (lo eb) mz (lo ez)

/-- The arguments of 32 bits in other words. -/
def Same (i s eb ez i' s' eb' ez' : W64) : Prop :=
  lo i' = lo i ∧ lo s' = lo s ∧ lo eb' = lo eb ∧ lo ez' = lo ez

theorem Same.clear (i s eb ez : W64) : Same i s eb ez ((Un.zext 32).eval i)
    ((Un.zext 32).eval s) ((Un.zext 32).eval eb) ((Un.zext 32).eval ez) :=
  ⟨TanSide.lo_clear i, TanSide.lo_clear s, TanSide.lo_clear eb, TanSide.lo_clear ez⟩

theorem tried_on {K : Heap} {i y s mb eb mz ez n i' s' eb' ez' : W64}
    (hb : mb = 0#64 ∨ Mantissa mb) (hz : Mantissa mz) (n7 : 7 ≤ n.toNat) (lt : n.toNat < 2^55)
    (e : Same i s eb ez i' s' eb' ez') : LnTry.pre [i', y, s', mb, eb', mz, ez', n] K ∧
      ∀ v K', LnTry.post [i', y, s', mb, eb', mz, ez', n] K [v] K' →
        v = tried i y s mb eb mz ez n.toNat ∧ K' = K := by
  refine ⟨⟨n7, lt, hb, hz⟩, fun v K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

/-! ### The tests and the answer -/

/-- `test rax, rax` and `jne` after the call of `ln_try`. -/
theorem x86_again (v : W64) :
    (Bi.xor.eval (Bi.eq.eval v 0#64) 1#64 == 0#64) = (v == 0#64) := by
  show ((cond (v == 0#64) 1#64 0#64 ^^^ 1#64 : W64) == 0#64) = _
  cases v == 0#64 <;> rfl

/-- `cbz x0` at the end of the loop goes back to its head. -/
theorem arm_again (v : W64) (b : Bool) :
    (Bi.eq.eval v 0#64 == 0#64) = b ↔ (v == 0#64) = !b := by
  show ((cond (v == 0#64) 1#64 0#64 : W64) == 0#64) = b ↔ _
  cases v == 0#64 <;> cases b <;> decide

/-- `cmp rax, 1` and `sete`. -/
theorem x86_answer (g : Going side r n) (z : (side n.toNat == 0#64) = false) :
    Bi.eq.eval (side n.toNat) 1#64 = up r := by
  rw [← g.stop (beq_eq_false_iff_ne.1 z)]
  show (cond (side n.toNat == 1#64) 1#64 0#64 : W64) = _
  cases side n.toNat == 1#64 <;> rfl

/-- `cmp x0, #1` and `cset eq`. -/
theorem arm_answer (g : Going side r n) (z : (side n.toNat == 0#64) = false) :
    Tr.sel.eval (Bi.eq.eval (Bi.eq.eval (side n.toNat) 1#64) 0#64) 0#64 1#64 = up r := by
  rw [x86_answer g z, ← g.stop (beq_eq_false_iff_ne.1 z)]
  cases side n.toNat == 1#64 <;> rfl

end LnSearch

end AsIf.Machine
