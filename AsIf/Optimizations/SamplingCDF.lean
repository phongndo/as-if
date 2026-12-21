import AsIf.Float.Nearest
import AsIf.Optimizations.Sampling

/-!
A dyadic uniform variate k / 2^24 is exact, but multiplying by a
floating-point total can round. The sampler then uses a strict '<'
against an already rounded prefix. Compute the exact cut on k with
integer arithmetic, including ties to the predecessor.
-/

namespace AsIf.Sampling.CDF
open Format Grid

def draws := 2^24
def units (a : Nat) := value binary32.n a
def target (total k : Nat) := Grid.round binary32 draws (k * units total)

/-- Prefix i+1 is a positive finite encoding. At the midpoint the
upper bin owns the tie if it is even, i.e. when i is odd. -/
def cutAt (total i : Nat) :=
  let a := draws * (units i + units (i+1))
  let b := 2 * units total
  (a + (if i%2 = 0 then 1 else 0) + (b-1)) / b

def cut (total : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cutAt total i

theorem before {total i : Nat} (h : 0 < units total)
    (hi : i < binary32.inf) (k : Nat) :
    target total k < i+1 ↔ k < cutAt total i := by
  have r := (round_correct binary32 (by decide : 0 < draws) (k * units total)).2 i hi
  change i < target total k ↔
    Above (draws * units i) (draws * units (i+1)) i (k * units total) at r
  have e := not_congr r
  have t : 0 < 2 * units total := by omega
  simp only [cutAt]
  rw [Nat.lt_succ_iff, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le t, Nat.succ_mul, Nat.mul_left_comm k 2,
      Nat.mul_add]
  unfold Above at e
  split <;> omega

theorem exact_cut {total a : Nat} (h : 0 < units total)
    (ha : a < binary32.inf) (k : Nat) :
    target total k < a ↔ k < cut total a := by
  cases a with
  | zero => simp [cut]
  | succ i => exact before h (by omega) k

/-- A scan of rounded prefixes returns exactly the same rank after
replacing each strict floating-point test with the integer cut. If
no threshold fires, the last candidate is the fallback at rank length. -/
def rank (test : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: rest => if test a then 0 else 1 + rank test rest

theorem equivalent {total : Nat} (h : 0 < units total) (k : Nat)
    (prefixes : List Nat) (ok : ∀ a ∈ prefixes, a < binary32.inf) :
    rank (fun a => decide (target total k < a)) prefixes =
    rank (fun a => decide (k < cut total a)) prefixes := by
  induction prefixes with
  | nil => rfl
  | cons a rest ih =>
    simp only [rank, decide_eq_true_eq, exact_cut h (ok a (.head _)),
      ih (fun b hb => ok b (.tail _ hb))]

/-- Two inputs to the CDF step with exact sum 3/4. Rounding the
product alone changes the decision at the indicated grid point. -/
theorem product_boundary :
    let a := 0x3f200000 -- 5/8
    let c := 0x3f400000 -- 6/8
    let k := 13981013
    k * units c < draws * units a ∧ target c k = a ∧ cut c a = k := by
  decide +kernel

open IEEE754

theorem uniform_encoding {k : Nat} (hk : k < draws) :
    ∃ a < binary32.inf, units a = k * 2^125 := by
  by_cases hz : k = 0
  · subst k
    exact ⟨0, by decide, by decide⟩
  obtain ⟨w, hw, ew⟩ := QuantDot.nat_le_2_24_exact_binary32 k (Nat.le_of_lt hk)
  have big : binary32.n + 24 * binary32.n ≤ w := by
    apply Nat.le_of_not_gt
    intro lt
    have h := increasing binary32.nt lt
    rw [ew] at h
    have tough : value binary32.n (binary32.n + 24 * binary32.n) < 2^binary32.q := by
      decide
    have low := Nat.mul_le_mul_right (2^binary32.q) (show 1 ≤ k by omega)
    rw [Nat.one_mul] at low
    exact Nat.not_lt.mpr low (Nat.lt_trans h tough)
  refine ⟨w - 24 * binary32.n, by omega, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^24)
  unfold units
  rw [OnlineSoftmax.value_sub_mul_n binary32.nt big, ew, Nat.mul_assoc, ← Nat.pow_add]
  rfl

def sampleMul := fmul binary32 .rn 0x7fc00000

/-- The hardware sequence converts the integer exactly, multiplies by
2^-24, and multiplies by total. Tie handling in the second product is
part of the observable. -/
theorem multiply {k total : Nat} (hk : k < draws) (ht : total < binary32.inf) :
    let encoded := Grid.round binary32 1 (k * 2^149)
    let u := sampleMul encoded 0x33800000
    units u = k * 2^125 ∧ sampleMul u total = target total k := by
  obtain ⟨i,hi,ei⟩ := QuantDot.nat_le_2_24_exact_binary32 k (Nat.le_of_lt hk)
  obtain ⟨a,ha,ea⟩ := uniform_encoding hk
  have enc : Grid.round binary32 1 (k * 2^149) = i := by
    have e := round_exact binary32 (by decide : 0 < 1) (Nat.le_of_lt hi)
    rw [Nat.one_mul, ei] at e
    exact e
  have exact : sampleMul i 0x33800000 = a := by
    unfold sampleMul
    rw [fmul_nonneg_rn _ _ hi (by decide), ei,
        show value binary32.n 0x33800000 = 2^125 by decide,
        show k * 2^binary32.q * 2^125 = 2^binary32.q * value binary32.n a by
          change _ = _ * units a
          rw [ea]; ac_rfl]
    exact round_exact binary32 (by decide) (Nat.le_of_lt ha)
  dsimp only
  rw [enc, exact]
  refine ⟨ea,?_⟩
  unfold sampleMul target
  rw [fmul_nonneg_rn _ _ ha ht]
  unfold units at ea ⊢
  rw [ea]
  have h : draws * (k * 2^125 * value binary32.n total) =
      2^binary32.q * (k * value binary32.n total) := by
    rw [show 2^binary32.q = draws * 2^125 by decide]
    ac_rfl
  exact Nat.le_antisymm (round_mono binary32 (by decide) (by decide) (Nat.le_of_eq h))
    (round_mono binary32 (by decide) (by decide) (Nat.le_of_eq h.symm))

end AsIf.Sampling.CDF
