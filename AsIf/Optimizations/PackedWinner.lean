import AsIf.Optimizations.Argmax

/-!
Certify an argmax on a complete binary32 score row with one integer
addition. This sufficient condition requires a positive score that
strictly exceeds even the absolute value of every competitor.

`x` holds successive raw words in base 2³², least significant first.
Clear the signs and add 2³¹ minus the proposed peak to each lane.
The sum fits in each lane. A set sign bit identifies a magnitude
at least as large as the proposed peak.
-/

namespace AsIf.Causal.Argmax.Packed

private abbrev B := 2^32
private abbrev S := 2^31

def lane (x i : Nat) := x / B^i % B

def broadcast (n a : Nat) := (B^n - 1) / (B - 1) * a

theorem broadcast_succ (n a : Nat) :
    broadcast (n+1) a = B * broadcast n a + a := by
  have h : (B^(n+1)-1)/(B-1) = B*((B^n-1)/(B-1))+1 := by
    have div : B - 1 ∣ B^n - 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨q,hq⟩ := ih
        refine ⟨B*q+1, ?_⟩
        have : 0 < B^n := Nat.pow_pos (by decide)
        rw [Nat.pow_succ, Nat.mul_comm (B^n)]
        simp only [B] at *
        omega
    obtain ⟨q,hq⟩ := div
    have : 0 < B^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm (B^n)]
    simp only [B] at *
    omega
  rw [broadcast, h, broadcast, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

def flags (x n v : Nat) :=
  ((x &&& broadcast n (S-1)) + broadcast n (S-v)) &&& broadcast n S

private theorem peel (x n v : Nat) :
    flags x (n+1) v % B = (x % S + (S-v)) &&& S ∧
    flags x (n+1) v / B = flags (x/B) n v := by
  have split (a : Nat) (ha : a < B) :
      broadcast (n+1) a % B = a ∧ broadcast (n+1) a / B = broadcast n a := by
    rw [broadcast_succ, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < B),
      Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  have ⟨s₀,s₁⟩ := split S (by decide)
  have ⟨m₀,m₁⟩ := split (S-1) (by decide)
  let y := x &&& broadcast (n+1) (S-1)
  have yr : y % B = x % S := by
    unfold y
    rw [Nat.and_mod_two_pow, m₀, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : S ∣ B)]
  have yq : y / B = (x/B) &&& broadcast n (S-1) := by
    unfold y
    rw [Nat.and_div_two_pow, m₁]
  have low : x%S + (S-v) < B := by unfold S B; omega
  have sum : y + broadcast (n+1) (S-v) =
      B * (y/B + broadcast n (S-v)) + (x%S + (S-v)) := by
    have := Nat.div_add_mod y B
    rw [broadcast_succ]
    rw [Nat.mul_add, ← yr]
    omega
  unfold flags
  constructor
  · rw [Nat.and_mod_two_pow, s₀, sum, Nat.mul_add_mod, Nat.mod_eq_of_lt low]
  · rw [Nat.and_div_two_pow, s₁, sum, Nat.mul_add_div (by decide : 0 < B),
      Nat.div_eq_of_lt low, Nat.add_zero, yq]

theorem flags_lane {j n : Nat} (hj : j < n) (x v : Nat) :
    lane (flags x n v) j = (lane x j % S + (S-v)) &&& S := by
  induction j generalizing x n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [lane, Nat.pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (by decide : S ∣ B)]
      exact (peel x n v).1
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold lane
      rw [show B^(j+1) = B * B^j from Nat.pow_succ',
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (peel x n v).2]
      exact ih (n := n) (by omega) (x/B)

private theorem hit {a : Nat} (h : a < B) (zero : a &&& S = 0) : a < S := by
  have top := congrArg (· / S) zero
  rw [Nat.and_div_two_pow, Nat.div_self (by decide : 0 < S),
    Nat.and_one_is_mod, Nat.zero_div] at top
  unfold B S at *
  omega

theorem below {x n v : Nat} (h : flags x n v = 0) {i : Nat} (hi : i < n) :
    lane x i % S < v := by
  have low := flags_lane hi x v
  rw [h, show lane 0 i = 0 by simp [lane]] at low
  have := hit (show lane x i % S + (S-v) < B by unfold B S; omega) low.symm
  unfold S at *
  omega

private theorem missing {i j : Nat} (ne : i ≠ j) : lane (B^i * S) j = 0 := by
  have hb : 1 < B := by decide
  have pos : 0 < B^j := Nat.pow_pos (by decide)
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have h := Nat.pow_le_pow_right (Nat.le_of_lt hb) (show i+1 ≤ j by omega)
    rw [Nat.pow_succ] at h
    have d := Nat.mul_lt_mul_of_pos_left (by decide : S < B) (by exact Nat.pow_pos (by decide : 0 < B) (n := i))
    rw [lane, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le d h), Nat.zero_mod]
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    rw [lane, eq, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ pos, Nat.mul_mod_right]

def check (x n i v : Nat) : Bool :=
  decide (i < n ∧ 0 < v ∧ v < 0x7f800000 ∧ lane x i = v ∧ flags x n v = B^i * S)

example : check 0x3f800000bf00000080000000 3 2 0x3f800000 = true := by decide +kernel
example : check 0x3f8000003f80000080000000 3 2 0x3f800000 = false := by decide +kernel
example : check 0x3f8000007f80000180000000 3 2 0x3f800000 = false := by decide +kernel
example : check 0x3f800000bf80000180000000 3 2 0x3f800000 = false := by decide +kernel

theorem bound {x n i v : Nat} (h : check x n i v) :
    i < n ∧ lane x i = v ∧ v < 0x7f800000 ∧
    ∀ j < n, j ≠ i → lane x j % S < v := by
  obtain ⟨hi,pos,hv,eq,test⟩ := of_decide_eq_true h
  refine ⟨hi, eq, hv, fun j hj ne => ?_⟩
  have z := flags_lane hj x v
  rw [test, missing ne.symm] at z
  have := hit (show lane x j % S + (S-v) < B by unfold S B; omega) z.symm
  unfold S at *
  omega

theorem correct {x n i v : Nat} (h : check x n i v) :
    scan (ranks .binary32 (lane x)) n = i ∧
    lane x i = v ∧ ∀ j < n, lane x j % S < 0x7f800000 := by
  have ⟨hi,eq,hv,all⟩ := bound h
  have lt (j : Nat) (hj : j < n) (ne : j ≠ i) :
      ranks .binary32 (lane x) j < ranks .binary32 (lane x) i := by
    obtain ⟨s,m,hm,hw⟩ := Format.words (f := .binary32)
      (show lane x j < B from Nat.mod_lt _ (by decide))
    have small := all j hj ne
    change lane x j % Format.binary32.sign < v at small
    rw [hw, (Format.packed s hm).1] at small
    have vprec : v ≤ Format.binary32.inf := Nat.le_of_lt hv
    unfold ranks
    rw [hw, eq, Ordered.word_pack _ _ (Nat.le_trans (Nat.le_of_lt small) vprec)]
    change _ < Ordered.word .binary32 (Format.binary32.pack false v)
    rw [Ordered.word_pack _ _ vprec]
    cases s <;> simp only [Ordered.signed, Bool.false_eq_true, ite_false, ite_true] <;> omega
  refine ⟨(certify hi).mpr ?_, eq, ?_⟩
  · intro j hj
    split
    · exact lt j hj (by omega)
    by_cases ne : j = i
    · exact Nat.le_of_eq (congrArg _ ne)
    exact Nat.le_of_lt (lt j hj ne)
  · intro j hj
    by_cases ne : j = i
    · rw [ne, eq, Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide : 0x7f800000 < S))]
      exact hv
    exact Nat.lt_trans (all j hj ne) hv

end AsIf.Causal.Argmax.Packed
