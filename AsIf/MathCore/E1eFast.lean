import AsIf.MathCore.E1Fast
import AsIf.MathCore.E1eCover

/-! Fast programs for the listed inputs of `e1ef`. -/

namespace AsIf.E1e
open MathCore EFT EFT.Lane Grid
open Program (forceNat forceNat_eq)
open Lam (Is B code code_is wordOk addK addK_sound dfMulK dfMulK_sound expK expK_sound)
open E1 (zero_is wordK wordK_sound scaleK scaleK_sound leK leK_sound gtK gtK_sound)

variable {X : Nat} {x : W} {k : W → Bool}

noncomputable def lowK (x : W) (X : Nat) (k : W → Bool) : Bool :=
  leK x X fun gh gl => expK X B fun eh el q => dfMulK gh gl eh el fun h l => scaleK h l q k

noncomputable def highK (x : W) (X : Nat) (k : W → Bool) : Bool := gtK x.toNat X fun h l => addK h l fun z => wordK z k

theorem lowK_sound (hx : Is X x) (x0 : 0 < x.toNat) (x1 : x.toNat ≤ 0x3fa00000) (h : lowK x X k = true) :
    k (low x) = true := by
  obtain ⟨_, _, g, h⟩ := leK_sound hx x0 x1 h
  obtain ⟨_, _, _, e, hq, h⟩ := expK_sound (u := ⟨x, 0x00000000#32⟩) ⟨hx, zero_is⟩ h
  obtain ⟨_, _, t, h⟩ := dfMulK_sound g e h
  exact scaleK_sound t hq h

theorem highK_sound (hx : Is X x) (fx : x.toNat < 0x7f800000) (h : highK x X k = true) : k (high x) = true := by
  obtain ⟨_, _, t, h⟩ := gtK_sound hx fx h
  obtain ⟨_, z, h⟩ := addK_sound t.hi t.lo h
  exact wordK_sound z h

/-- The result of `x` is the word with the code `w`. From `2^25` on the C program is short. -/
noncomputable def fastOk (x : W) (w : Nat) : Bool :=
  cond (hardWords.contains x || Nat.ble 0x4c000000 x.toNat) (Nat.beq (as_if_e1ef_cr x).toNat w)
    (Nat.blt 0 x.toNat && (wordOk x && forceNat (code x) fun X =>
      cond (Nat.ble x.toNat 0x3fa00000) (lowK x X fun r => Nat.beq r.toNat w) (highK x X fun r => Nat.beq r.toNat w)))

theorem fastOk_sound (x : W) (w : Nat) (h : fastOk x w = true) : Nat.beq (as_if_e1ef_cr x).toNat w = true := by
  unfold fastOk at h
  cases c : (hardWords.contains x || Nat.ble 0x4c000000 x.toNat) with
  | true => rw [c, cond_t] at h; exact h
  | false =>
    rw [c, cond_f] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, forceNat_eq] at h
    obtain ⟨x0, ok, h⟩ := h
    have hx := code_is ok
    rw [Bool.or_eq_false_iff] at c
    have x1 : x.toNat < 0x4c000000 := Nat.lt_of_not_le fun l => by
      have := Nat.ble_eq.mpr l
      rw [c.2] at this; exact absurd this (by decide)
    have c := c.1
    rw [ordinary x0 x1 (fun m => by rw [List.contains_iff_mem.mpr m] at c; exact absurd c (by decide))]
    cases t : Nat.ble x.toNat 0x3fa00000 with
    | true => rw [t, cond_t] at h; rw [cond_t]; exact lowK_sound hx x0 (Nat.le_of_ble_eq_true t) h
    | false => rw [t, cond_f] at h; rw [cond_f]; exact highK_sound hx (by omega) h

end AsIf.E1e
