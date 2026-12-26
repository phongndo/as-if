import AsIfReal.FloorTotals
import AsIfReal.ReductionSlice

/-!
# How many leading bits must each window retain?

A single prefix length must work at every exponent. Here the adjustment
is made independently *after* extracting a window. A common suffix on
the original table has a different cost, proved in TrigProbes.
-/

namespace AsIfReal.WindowPrecision

open AsIf.BesselJ.Run (bits)
open WindowSlack (window canonical_iff)
open FloorSum (total total_eq_iff)

set_option exponentiation.threshold 600

/-- The output loses high quotient bits as well as low product bits. -/
def Same (Q R C D : ℕ) : Prop :=
  ∀ m : ℤ, 2^23 ≤ m → m ≤ 2^24-1 → window Q R C m = window Q R D m

theorem same_iff {Q R C D : ℕ} (hq : 0 < Q) (limit : Q ≤ 2^62)
    (hr : 2*(2^24-1)+1 < R) (hc : C < Q*R) (hd : D < Q*R) :
    Same Q R C D ↔ total Q C = total Q D := by
  unfold Same
  rw [canonical_iff (by decide +kernel) (by decide +kernel)
      (show 0 < (Q : ℤ) by exact_mod_cast hq) (by omega)
      ⟨Int.natCast_nonneg _, by exact_mod_cast hc⟩
      ⟨Int.natCast_nonneg _, by exact_mod_cast hd⟩,
    total_eq_iff _ _ _ hq limit]
  constructor
  · rintro same m ⟨lo, hi⟩
    exact_mod_cast same m (by omega) (by omega)
  · intro same m lo hi
    have h := same m.toNat ⟨by omega, by omega⟩
    have e := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at e
    rwa [Int.toNat_of_nonneg (by omega)] at e

private theorem between {Q a b c : ℕ} (hq : 0 < Q) (limit : Q ≤ 2^62)
    (l : a ≤ c) (r : c ≤ b) (eq : total Q a = total Q b) :
    total Q c = total Q a := by
  apply (total_eq_iff _ _ _ hq limit).mpr
  intro m hm
  have same := (total_eq_iff _ _ _ hq limit).mp eq m hm
  exact le_antisymm (le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left m r)) same.ge)
    (Nat.div_le_div_right (Nat.mul_le_mul_left m l))

/-- No second Bessel constant, even at a distant point in the period,
can survive all observations at that exponent. -/
def isolated (c : ℕ) : Bool :=
  total (2^32) (c-1) != total (2^32) c && total (2^32) (c+1) != total (2^32) c

theorem isolated_all :
    (List.range 125).all (fun i => isolated (bits (i+130))) = true := by decide +kernel

theorem bessel {i d : ℕ} (hi : i < 125) (hd : d < 2^160) :
    Same (2^32) (2^128) (bits (i+130)) d ↔ d = bits (i+130) := by
  have checked := List.all_eq_true.mp isolated_all i (List.mem_range.mpr hi)
  simp only [isolated, Bool.and_eq_true, bne_iff_ne] at checked
  have hc : bits (i+130) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [same_iff (Q := 2^32) (R := 2^128) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc hd]
  constructor
  · intro eq
    rcases lt_trichotomy d (bits (i+130)) with l | e | r
    · have low := between (c := bits (i+130)-1) (by decide) (by decide)
        (by omega) (by omega) eq.symm
      exact (checked.1 (low.trans eq.symm)).elim
    · exact e
    · have high := between (c := bits (i+130)+1) (by decide) (by decide)
        (by omega) (by omega) eq
      exact (checked.2 high).elim
  · intro eq
    rw [eq]

def trig (i : ℕ) := bits (i+142) / 2^32

def zero (width c : ℕ) := c / 2^width * 2^width

/-- Both endpoint checks run in the kernel. For ten low bits erased,
the original is the high endpoint. For nine arbitrary bits, the high
endpoint sets all nine bits. -/
def test (c : ℕ) : Bool :=
  total (2^62) (zero 10 c) == total (2^62) c &&
  total (2^62) (zero 9 c) == total (2^62) (zero 9 c + 511)

theorem trig_all : (List.range 113).all (fun i => test (trig i)) = true := by decide +kernel

private theorem exact_trig {i d : ℕ} (hd : d < 2^128) :
    Same (2^62) (2^66) (trig i) d ↔ total (2^62) (trig i) = total (2^62) d := by
  have h : bits (i+142) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have c : trig i < 2^128 := by unfold trig; omega
  exact same_iff (by decide) le_rfl (by decide) c hd

theorem trig_zero {i : ℕ} (hi : i < 113) :
    Same (2^62) (2^66) (trig i) (zero 10 (trig i)) := by
  have h := List.all_eq_true.mp trig_all i (List.mem_range.mpr hi)
  simp only [test, Bool.and_eq_true, beq_iff_eq] at h
  have c : bits (i+142) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  exact (exact_trig (by unfold zero trig; omega)).mpr h.1.symm

theorem trig_free {i s : ℕ} (hi : i < 113) (hs : s < 2^9) :
    Same (2^62) (2^66) (trig i) (zero 9 (trig i) + s) := by
  have h := List.all_eq_true.mp trig_all i (List.mem_range.mpr hi)
  simp only [test, Bool.and_eq_true, beq_iff_eq] at h
  have c : bits (i+142) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  apply (exact_trig (by unfold zero trig; omega)).mpr
  apply Eq.trans _ (between (by decide) le_rfl (by omega) (by omega) h.2).symm
  exact between (by decide) le_rfl (by unfold zero; omega) (by unfold zero; omega) h.2

theorem trig_zero_tight :
    ¬ Same (2^62) (2^66) (trig 88) (zero 11 (trig 88)) := by
  rw [exact_trig (by decide +kernel)]
  decide +kernel

theorem trig_free_tight :
    ¬ Same (2^62) (2^66) (trig 92) (zero 10 (trig 92)+1023) := by
  rw [exact_trig (by decide +kernel)]
  decide +kernel

end AsIfReal.WindowPrecision
