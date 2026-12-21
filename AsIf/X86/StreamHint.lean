/-!
Bounds and line geometry for a regular read-ahead stream.

Addresses are natural byte offsets into a single contiguous buffer.
A hint names a line. Any effect on cache contents or performance is
outside this model.
-/

namespace AsIf.X86.StreamHint

/-- Four consecutive rows, each containing `groups` records of 36 bytes.
The matrix still contains `rows` rows including this tile. -/
def offset (rows groups j k : Nat) : Nat :=
  (if rows ≥ 12 then 8 * (36 * groups) else 0) + 144 * j + k

theorem inside {rows groups j k : Nat} (tile : 4 ≤ rows) (pos : j < groups) (hk : k < 144) :
    offset rows groups j k < rows * (36 * groups) := by
  unfold offset
  split
  · next h =>
    have := Nat.mul_le_mul_right (36 * groups) h
    omega
  · have := Nat.mul_le_mul_right (36 * groups) tile
    omega

theorem no_wrap {rows groups j k limit : Nat} (tile : 4 ≤ rows) (pos : j < groups)
    (hk : k < 144) (fits : rows * (36 * groups) ≤ limit) :
    offset rows groups j k < limit := Nat.lt_of_lt_of_le (inside tile pos hk) fits

def line (size p : Nat) := p / size

/-- Every alignment and every pair of successive hints name distinct
lines in increasing address order. -/
def Distinct (size stride a b : Nat) : Prop :=
  ∀ base, line size (base + a) < line size (base + b) ∧
          line size (base + b) < line size (base + stride + a)

private theorem gap {size a b : Nat} (positive : 0 < size) :
    (∀ base, line size (base + a) < line size (base + b)) ↔ a + size ≤ b := by
  unfold line
  have change (x : Nat) : (x + size) / size = x / size + 1 := Nat.add_div_right x positive
  constructor
  · intro h
    let n := a / size + 1
    have hn : a ≤ size * n := by
      rw [show n = a / size + 1 from rfl, Nat.mul_add, Nat.mul_one]
      have := Nat.mod_lt a positive
      have := Nat.mod_add_div a size
      omega
    let base := size * n - a
    have eq : base + a = size * n := Nat.sub_add_cancel hn
    have he := h base
    rw [eq, Nat.mul_div_cancel_left _ positive] at he
    have low : size * (n + 1) ≤ base + b := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le positive).mp he
    rw [Nat.mul_add, Nat.mul_one] at low
    omega
  · intro h base
    have m := Nat.div_le_div_right (c := size) (show base + a + size ≤ base + b by omega)
    rw [change] at m
    exact m

/-- Sharp for any two offsets repeated at a fixed stride. -/
theorem distinct_iff {size stride a b : Nat} (positive : 0 < size) :
    Distinct size stride a b ↔ a + size ≤ b ∧ b + size ≤ stride + a := by
  simp only [Distinct, Nat.add_assoc, forall_and]
  rw [gap positive, gap positive]

theorem range (b : Nat) : Distinct 64 144 0 b ↔ 64 ≤ b ∧ b ≤ 80 := by
  rw [distinct_iff (by decide)]
  omega

theorem two : Distinct 64 144 0 64 := (range 64).mpr (by decide)

/-- With 64-byte alignment the pair at 0 and 64 touches precisely
the first eight lines of each 576-byte chunk. -/
theorem pattern (b j : Nat) (k : Fin 2) :
    line 64 (64*b + 144*j + 64*k.val) =
      b + 9*(j / 4) + 2*(j % 4) + k.val := by
  unfold line
  omega

theorem missed (b j : Nat) (k : Fin 2) :
    (line 64 (64*b + 144*j + 64*k.val) - b) % 9 ≠ 8 := by
  rw [pattern, Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show 2 * (j % 4) + k.val < 9 by omega)]
  omega

/-- A third hint at 128 reaches the missing ninth line when j mod 4 = 3. -/
theorem ninth (b r : Nat) :
    line 64 (64*b + 144*(4*r + 3) + 128) = b + 9*r + 8 := by
  unfold line
  omega


theorem first_eight (b r : Nat) (t : Fin 8) :
    ∃ j : Fin 4, ∃ k : Fin 2, line 64 (64*b + 144*(4*r + j.val) + 64*k.val) =
      b + 9*r + t.val := by
  refine ⟨⟨t.val / 2, by omega⟩, ⟨t.val % 2, by omega⟩, ?_⟩
  unfold line
  dsimp
  omega

/-- No two fixed byte offsets within each 144-byte record can
cover all nine lines of an aligned four-record chunk. -/
theorem two_not_full (a b : Fin 144) :
    ∃ i : Fin 9, ∀ j : Fin 4,
      line 64 (144*j.val + a.val) ≠ i.val ∧ line 64 (144*j.val + b.val) ≠ i.val := by
  let group (n : Nat) : Nat := n / 16
  have bucket (k : Fin 144) : group k.val < 9 := by unfold group; omega
  let occupied (k : Fin 144) (j : Nat) : Nat := (9*j + group k.val) / 4
  have eq (k : Fin 144) (j : Nat) : line 64 (144*j + k.val) = occupied k j := by
    unfold line occupied group
    omega
  simp only [eq]
  suffices h : ∀ x y : Fin 9, ∃ i : Fin 9, ∀ j : Fin 4,
      (9*j.val + x.val) / 4 ≠ i.val ∧ (9*j.val + y.val) / 4 ≠ i.val by
    exact h ⟨_, bucket a⟩ ⟨_, bucket b⟩
  decide

/-- Exactly one extra hint per four iterations suffices on an aligned
buffer. The other three third hints only name the next pair's first
line. The last partial chunk needs its own end condition. -/
theorem extra_iff (b j : Nat) :
    line 64 (64*b + 144*j + 128) ≠ line 64 (64*b + 144*(j+1)) ↔ j % 4 = 3 := by
  unfold line
  have cases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases cases with h|h|h|h <;> omega

/-- Three hints per iteration cover the aligned tile. -/
theorem three_full (b r : Nat) (i : Fin 9) :
    ∃ j : Fin 4, ∃ k : Fin 3, line 64 (64*b + 144*(4*r + j.val) + 64*k.val) =
      b + 9*r + i.val := by
  by_cases h : i.val < 8
  · obtain ⟨j, k, hit⟩ := first_eight b r ⟨_, h⟩
    exact ⟨j, ⟨k.val, by omega⟩, hit⟩
  · obtain e : i.val = 8 := by omega
    rw [e]
    exact ⟨3, 2, ninth b r⟩

end AsIf.X86.StreamHint
