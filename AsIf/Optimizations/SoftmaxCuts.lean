import AsIf.Optimizations.SoftmaxObservation
import AsIf.MathCore.RsqrtTools

/-!
A shifted logit is nonpositive. To classify an exponential near one,
evaluate the generated definition at adjacent words on each side of
the proposed cut. Antitonicity in the gap extends each distinction
to every input. The real-function proof supplies this hypothesis.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane

abbrev one : W := 0x3f800000
abbrev prevOne : W := 0x3f7fffff

/-- Include either signed zero and the negative infinity produced
by an overflowing subtraction of finite inputs. -/
def Nonpositive (z : W) :=
  z.toNat = 0 ∨ (0x80000000 ≤ z.toNat ∧ z.toNat ≤ 0xff800000)

def shifted (i : Nat) := BitVec.ofNat 32 (0x80000000 + i)

def AntitoneExp : Prop :=
  ∀ {i j : Nat}, i ≤ j → j ≤ 0x7f800000 →
    (as_if_expf_cr (shifted j)).toNat ≤ (as_if_expf_cr (shifted i)).toNat

/-- Greatest gap whose exponential rounds to one or one of its first
j predecessors. Only the first two cuts matter for a serial sum. -/
def cutoff : Nat → Nat
  | 0 => 0x33000000
  | 1 => 0x33c00000
  | 2 => 0x34200000
  | 3 => 0x34600001
  | 4 => 0x34900001
  | 5 => 0x34b00001
  | 6 => 0x34d00002
  | _ => 0x34f00003

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000 in
theorem adjacent_cuts :
    ∀ j : Fin 8, cutoff j.val + 1 < 0x7f800000 ∧
      (as_if_expf_cr (shifted (cutoff j.val))).toNat = one.toNat - j.val ∧
      (as_if_expf_cr (shifted (cutoff j.val + 1))).toNat = one.toNat - (j.val+1) := by
  decide +kernel

theorem exp_zero : as_if_expf_cr 0 = one := by decide +kernel

theorem exp_cuts (law : AntitoneExp) {z : W} (hz : Nonpositive z) :
    (as_if_expf_cr z).toNat ≤ one.toNat ∧
    ∀ j < 8, one.toNat - j ≤ (as_if_expf_cr z).toNat ↔ z.toNat % F.sign ≤ cutoff j := by
  rcases hz with zero | ⟨neg, bounded⟩
  · have eq : z = 0 := BitVec.eq_of_toNat_eq zero
    rw [eq, exp_zero]
    exact ⟨Nat.le_refl _, fun _ _ => iff_of_true (Nat.sub_le ..) (Nat.zero_le _)⟩
  let gap := z.toNat % F.sign
  have small : gap ≤ 0x7f800000 := by unfold gap; rw [F_sign]; omega
  have same : shifted gap = z := by
    apply BitVec.eq_of_toNat_eq
    rw [shifted, BitVec.toNat_ofNat]
    unfold gap; rw [F_sign]; omega
  constructor
  · have h := law (Nat.zero_le _) small
    rwa [same, show as_if_expf_cr (shifted 0) = one by decide +kernel] at h
  intro j hj
  obtain ⟨limit, below, above⟩ := adjacent_cuts ⟨j, hj⟩
  change cutoff j + 1 < _ at limit
  change (as_if_expf_cr (shifted (cutoff j))).toNat = one.toNat - j at below
  change (as_if_expf_cr (shifted (cutoff j+1))).toNat = one.toNat - (j+1) at above
  change _ ↔ gap ≤ cutoff j
  constructor
  · intro large
    apply Nat.le_of_not_gt
    intro lt
    have h := law (show cutoff j + 1 ≤ gap from lt) small
    rw [same, above] at h
    have : one.toNat = 0x3f800000 := rfl
    omega
  · intro le
    have h := law le (by omega)
    rwa [same, below] at h

end AsIf.SoftmaxArgmax
