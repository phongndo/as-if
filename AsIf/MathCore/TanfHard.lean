import AsIf.MathCore.TanfRun
import AsIf.MathCore.Compare

/-!
The table of `tanf`: 30 inputs whose tangent the last sum would round to the wrong side.
-/

namespace AsIf.Tanf
open AsIf.MathCore

set_option maxRecDepth 100000
set_option Elab.async false

def keyOf (i : Nat) : W := at1 (at2 ASIF_HARD_TAN (BitVec.ofNat 32 i)) 0#32
def outOf (i : Nat) : W := at1 (at2 ASIF_HARD_TAN (BitVec.ofNat 32 i)) 1#32

/-- The magnitude of the result for a magnitude. -/
def tanMag (ax : W) : W := (tanHit 0#32 ax).getD (tanBody ax)

theorem hits : ((List.range 30).all fun i => and (and (Nat.ble 0x39800000 (keyOf i).toNat) (Nat.blt (keyOf i).toNat 0x7f800000))
    (tanHit 0#32 (keyOf i) == some (outOf i))) = true := by decide +kernel

theorem hards : ((List.range 30).all fun i => hardOk (keyOf i).toNat (outOf i).toNat) = true := by decide +kernel

theorem keys_words : ((List.range 30).map fun i => (keyOf i).toNat) = keys := by decide +kernel

theorem search_sign (s : W) (b : Nat → Bool) (g : Nat → W) (n : Nat) : search (fun k => cond (b k) (some (s ^^^ g k)) none) n =
    (search (fun k => cond (b k) (some (g k)) none) n).map (s ^^^ ·) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [search, search, ih]
    cases search (fun k => cond (b k) (some (g k)) none) n with
    | some r => rfl
    | none => cases b n <;> rfl

theorem hit_eq (s ax : W) : tanHit s ax = cond (filter ax) ((search (fun k => cond (ax == keyOf k) (some (outOf k)) none) 30).map (s ^^^ ·)) none := by
  unfold tanHit
  rw [← search_sign]
  rfl

/-- The sign of the input only changes the sign of the result. -/
theorem sign_out (s ax : W) : (tanHit s ax).getD (tanBody ax ^^^ s) = tanMag ax ^^^ s := by
  unfold tanMag
  rw [hit_eq, hit_eq]
  cases filter ax with
  | false => rfl
  | true =>
    rw [Bool.cond_true, Bool.cond_true]
    cases search (fun k => cond (ax == keyOf k) (some (outOf k)) none) 30 with
    | none => rfl
    | some r => change s ^^^ r = (0#32 ^^^ r) ^^^ s; rw [BitVec.zero_xor, BitVec.xor_comm]

/-- Outside of the table the code computes. -/
theorem miss {ax : W} (h : ∀ i < 30, ax ≠ keyOf i) : tanMag ax = tanBody ax := by
  unfold tanMag
  rw [hit_eq, search_none fun i hi => by rw [beq_eq_false_iff_ne.mpr (h i hi)]; rfl]
  cases filter ax <;> rfl

end AsIf.Tanf
