import AsIf.Optimizations.SoftmaxSum

/-!
An arbitrary parenthesization can exceed the serial accumulator's bound.
For a subtree of n nonnegative weights at most one, use the upper bound
n · max(2^23, n) / 2^23. Small subtrees use exact integer endpoints.
At a larger fork, the sum in the child with more leaves is itself a
rounding candidate. The error is at most the other child's sum.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024

/-- Every leaf occurs once, in list order. Each internal node rounds one
binary32 addition. The two children may have different depths. -/
inductive Tree : List W → W → Prop where
  | leaf (w : W) : Tree [w] w
  | fork {xs ys : List W} {x y : W} (left : Tree xs x) (right : Tree ys y) :
      Tree (xs ++ ys) (fadd x y)

/-- Upper bound in units of the least positive subnormal, 2^-149. -/
private def envelope (n : Nat) := n * max (2^23) n * 2^126

private theorem linear {n : Nat} (h : n ≤ 2^23) : envelope n = n * 2^149 := by
  rw [envelope, Nat.max_eq_left h, Nat.mul_assoc, ← Nat.pow_add]

private theorem linear_le (n : Nat) : n * 2^149 ≤ envelope n := by
  rw [show (2:Nat)^149 = 2^23 * 2^126 by decide, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (Nat.le_max_left ..))

private theorem quadratic {r s : Nat} (large : 2^23 ≤ r) (le : s ≤ r) :
    envelope r + 2 * envelope s ≤ envelope (r+s) := by
  have cross := Nat.mul_le_mul_left s (Nat.max_le.mpr ⟨large, le⟩)
  have h : r*r + 2*(s * max (2^23) s) ≤ (r+s)*(r+s) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r s]
    omega
  unfold envelope
  rw [Nat.max_eq_right large, Nat.max_eq_right (show 2^23 ≤ r+s by omega),
    ← Nat.mul_assoc 2, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h

private theorem top_code {n i : Nat} (size : n ≤ 2^64) (h : value F.n i ≤ envelope n) :
    i ≤ 0x74000000 := by
  have m : max (2^23) n ≤ 2^64 := Nat.max_le.mpr ⟨by decide, size⟩
  have upper := Nat.mul_le_mul_right (2^126) (Nat.mul_le_mul size m)
  exact value_le.mp (Nat.le_trans h (Nat.le_trans upper (by decide +kernel)))

/-- Every integer through 2^24 is an exact comparison point. -/
private theorem exact_count {n : Nat} (small : n ≤ 2^24) :
    value F.n (round F 1 (n * 2^149)) = n * 2^149 := by
  obtain ⟨i, hi, eq⟩ := fits_of (x := ((n * 2^149 : Nat) : Int)) n 149
    (Int.natAbs_natCast _) small (by decide)
  rw [Int.natAbs_natCast] at eq
  have h := round_exact F (by decide : 0 < 1) (Nat.le_of_lt hi)
  rw [Nat.one_mul, eq] at h
  rw [h, eq]

private theorem operand_le {i z : Nat} (hi : i < F.inf) (le : value F.n i ≤ z) :
    i ≤ round F 1 z := by
  have h := round_exact F (by decide : 0 < 1) (Nat.le_of_lt hi)
  rw [Nat.one_mul] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) (round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ le))

/-- Compare against the left operand. The grid includes the virtual
successor of the largest finite value, so this estimate can prove finiteness. -/
private theorem operand_upper {i : Nat} (hi : i < F.inf) (y : Nat) :
    value F.n (round F 1 (value F.n i + y)) ≤ value F.n i + 2*y := by
  by_cases same : i = round F 1 (value F.n i + y)
  · rw [← same]
    omega
  have near := round_optimal F (by decide : 0 < 1) (value F.n i + y) i
    (Nat.le_of_lt hi) same
  simp only [Nat.one_mul, distance] at near
  omega

private theorem fork_upper {r s i j : Nat} (le : s ≤ r) (hi : i < F.inf)
    (left : value F.n i ≤ envelope r) (right : value F.n j ≤ envelope s) :
    value F.n (round F 1 (value F.n i + value F.n j)) ≤ envelope (r+s) := by
  rcases Nat.le_total r (2^23) with small | large
  · have raw := Nat.add_le_add left right
    rw [linear small, linear (Nat.le_trans le small), ← Nat.add_mul] at raw
    have rounded := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left _ raw)
    have bound := value_le.mpr rounded
    rw [exact_count (n := r+s) (by omega)] at bound
    exact Nat.le_trans bound (linear_le _)
  · exact Nat.le_trans (operand_upper hi _)
      (Nat.le_trans (Nat.add_le_add left (Nat.mul_le_mul_left 2 right)) (quadratic large le))

variable {ws : List W} {d : W}

private theorem tree_estimate (h : Tree ws d) (small : ∀ w ∈ ws, w.toNat ≤ one.toNat)
    (size : ws.length ≤ 2^64) :
    value F.n d.toNat ≤ envelope ws.length ∧ ∀ w ∈ ws, w.toNat ≤ d.toNat := by
  induction h with
  | leaf w =>
    refine ⟨Nat.le_trans (value_le.mpr (small w (by simp))) ?_, by simp⟩
    exact (by decide +kernel : value F.n one.toNat ≤ envelope 1)
  | @fork xs ys x y _ _ left right =>
    rw [List.length_append] at size ⊢
    have sx : xs.length ≤ 2^64 := by omega
    have sy : ys.length ≤ 2^64 := by omega
    obtain ⟨ux, lx⟩ := left (fun w hw => small w (List.mem_append_left _ hw)) sx
    obtain ⟨uy, ly⟩ := right (fun w hw => small w (List.mem_append_right _ hw)) sy
    have fx := Nat.lt_of_le_of_lt (top_code sx ux) (by decide : 0x74000000 < F.inf)
    have fy := Nat.lt_of_le_of_lt (top_code sy uy) (by decide : 0x74000000 < F.inf)
    rw [add_nonnegative fx fy]
    constructor
    · rcases Nat.le_total ys.length xs.length with le | le
      · exact fork_upper le fx ux uy
      · rw [Nat.add_comm (value F.n x.toNat), Nat.add_comm xs.length]
        exact fork_upper le fy uy ux
    · intro w hw
      rcases List.mem_append.mp hw with hx | hy
      · exact Nat.le_trans (lx w hx) (operand_le fx (Nat.le_add_right ..))
      · exact Nat.le_trans (ly w hy) (operand_le fy (Nat.le_add_left ..))

/-- At most 2^64 binary32 words in [0,1] with clear sign bits sum to at
most 2^105 under any tree. No peak or strictly positive leaf is required. -/
theorem tree_upper (h : Tree ws d) (small : ∀ w ∈ ws, w.toNat ≤ one.toNat)
    (size : ws.length ≤ 2^64) : d.toNat ≤ 0x74000000 :=
  top_code size (tree_estimate h small size).1

/-- With a peak present the denominator lies in the range of the
two-candidate selector for every parenthesization. -/
theorem tree_bounds (h : Tree ws d) (small : ∀ w ∈ ws, w.toNat ≤ one.toNat)
    (peak : one ∈ ws) (size : ws.length ≤ 2^64) :
    Denominator d ∧ d.toNat ≤ 0x7e800000 := by
  have upper := tree_upper h small size
  have lower := (tree_estimate h small size).2 one peak
  exact ⟨⟨lower, Nat.lt_of_le_of_lt upper (by decide)⟩, Nat.le_trans upper (by decide)⟩

end AsIf.SoftmaxArgmax
