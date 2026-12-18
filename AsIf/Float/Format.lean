import AsIf.Float.Grid

namespace AsIf

/-- Parameters of a sign-magnitude binary interchange format. `inf` is
the positive infinity encoding, `sign` the negative zero encoding, `q`
the negated exponent of the smallest positive subnormal. -/
structure Format where
  n : Nat
  q : Nat
  inf : Nat
  sign : Nat
  precision : 2 ≤ n
  pos : 0 < inf
  nanSpace : inf + 1 < sign
  oneFinite : 2^q ≤ Grid.value n (inf-1)

namespace Format

def binary16 : Format :=
  ⟨1024, 24, 0x7c00, 0x8000, by decide, by decide, by decide, by decide⟩

def bfloat16 : Format :=
  ⟨128, 133, 0x7f80, 0x8000, by decide, by decide, by decide, by decide⟩

def binary32 : Format :=
  ⟨0x800000, 149, 0x7f800000, 0x80000000, by decide, by decide, by decide, by decide⟩

set_option exponentiation.threshold 2048 in
def binary64 : Format :=
  ⟨2^52, 1074, 0x7ff0000000000000, 0x8000000000000000,
   by decide, by decide, by decide, by decide⟩

def last (f : Format) := f.inf - 1

theorem endpoint (f : Format) : f.last + 1 = f.inf :=
  Nat.sub_add_cancel f.pos

theorem nt (f : Format) : 0 < f.n := Nat.lt_of_lt_of_le (by decide) f.precision

theorem room (f : Format) : f.inf < f.sign := Nat.lt_trans (Nat.lt_succ_self _) f.nanSpace

theorem one (f : Format) : 2^f.q ≤ Grid.value f.n f.inf :=
  Nat.le_trans f.oneFinite (Nat.le_of_lt (Grid.increasing f.nt (Nat.sub_lt f.pos (by decide))))

theorem last_pos (f : Format) : 0 < f.last := by
  have h : 2^f.q ≤ Grid.value f.n f.last := f.oneFinite
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq, show Grid.value f.n 0 = 0 by simp [Grid.value]] at h
  exact Nat.not_lt_of_le h (Nat.pow_pos (by decide))

def pack (f : Format) (negative : Bool) (mag : Nat) :=
  if negative then f.sign + mag else mag

theorem packed {f : Format} {m : Nat} (s : Bool) (h : m < f.sign) :
    f.pack s m % f.sign = m ∧ decide (f.sign ≤ f.pack s m) = s := by
  cases s <;> simp [pack, Nat.mod_eq_of_lt h, Nat.not_le.mpr h]

theorem words {f : Format} {b : Nat} (h : b < 2 * f.sign) :
    ∃ s m, m < f.sign ∧ b = f.pack s m := by
  by_cases hs : b < f.sign
  · exact ⟨false, b, hs, rfl⟩
  · exact ⟨true, b - f.sign, by omega, by simp [pack]; omega⟩

/-- Projection adequate for comparing a nonnegative result. NaN payloads
and the two zero signs are invisible. Negative nonzero numbers (including
−∞) compare below every valid square root. -/
inductive Class where
  | nan
  | negative
  | nonneg (code : Nat)
  deriving DecidableEq, Repr

def classify (f : Format) (bits : Nat) : Class :=
  let m := bits % f.sign
  if m > f.inf then .nan
  else if bits ≥ f.sign ∧ m ≠ 0 then .negative
  else .nonneg m

theorem classify_pack {f : Format} {m : Nat} (s : Bool) (h : m < f.sign) :
    f.classify (f.pack s m) =
      if m > f.inf then .nan else if s ∧ m ≠ 0 then .negative else .nonneg m := by
  have ⟨hm, hs⟩ := packed s h
  have equiv : f.sign ≤ f.pack s m ↔ s = true :=
    decide_eq_true_iff.symm.trans (by rw [hs])
  simp only [classify, hm, equiv]

theorem classified {f : Format} {bits k : Nat} (h : f.classify bits = .nonneg k) :
    k ≤ f.inf := by
  simp only [classify] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h; omega

/-- −∞ has rank 0; either zero has rank `inf`; +∞ has rank `2*inf`.
The unordered class has no rank. -/
def rank (f : Format) (bits : Nat) : Option Nat :=
  match f.classify bits with
  | .nan => none
  | .negative => some (f.inf - bits % f.sign)
  | .nonneg m => some (f.inf + m)

theorem rank_bound (f : Format) (bits r : Nat) (hr : f.rank bits = some r) :
    r ≤ 2 * f.inf := by
  unfold rank at hr
  cases h : f.classify bits <;> rw [h] at hr
  · contradiction
  · cases hr; omega
  · have := classified h
    cases hr; omega

theorem negative_rank {f : Format} {bits : Nat} (h : f.classify bits = .negative) :
    f.inf - bits % f.sign ≤ f.last := by
  unfold last
  simp only [classify] at h
  split at h
  · contradiction
  · split at h
    · omega
    · contradiction

end Format

/-- LLVM FCmp predicate bits: low to high = equal, greater, less, unordered. -/
inductive Relation where
  | eq | gt | lt | uno
  deriving DecidableEq, Repr

def Relation.test (p : BitVec 4) : Relation → Bool
  | .eq => p.getLsbD 0
  | .gt => p.getLsbD 1
  | .lt => p.getLsbD 2
  | .uno => p.getLsbD 3

end AsIf
