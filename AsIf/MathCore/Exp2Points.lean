import AsIf.MathCore.Exp2Table
import AsIf.MathCore.Eval
import AsIf.MathCore.Cut

/-!
The inputs that the sweep of `exp2f` skips. The kernel runs the arithmetic on each of
them. The unrounded result lies between the same midpoints as the exact polynomial,
except for the 14 inputs that the C function looks up in a table.
-/

namespace AsIf.Exp2
open Poly Program MathCore EFT EFT.Lane

/-- The word for `r = ±m/2^g`. -/
def argument (neg : Bool) (g m : Nat) : W := store (signed neg (m*2^(149-g))) false

/-- `P` lies between two neighboring odd multiples of `H`, by more than `d`, and `V` lies
between the same two. `V` may be equal to one of them if a tie to even goes the right way. -/
def between (P V H d : Int) : Bool :=
  let c := (P + H) / (2*H)
  decide ((2*c-1)*H + d < P) && decide (P + d < (2*c+1)*H) &&
    (decide ((2*c-1)*H < V) || (decide ((2*c-1)*H = V) && decide (c % 2 = 0))) &&
    (decide (V < (2*c+1)*H) || (decide (V = (2*c+1)*H) && decide (c % 2 = 0)))

theorem between_sound {P V H d : Int} (hH : 0 < H) (h : between P V H d = true) {z : Int}
    (hz : z % 2 = 1) : Agree P V H d z := by
  simp only [between, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize (P + H) / (2*H) = c at h
  obtain ⟨⟨⟨a, b⟩, l⟩, u⟩ := h
  unfold Agree
  rcases Int.lt_trichotomy z (2*c-1) with lt | rfl | gt
  · have := Int.mul_le_mul_of_nonneg_right (show z+1 ≤ 2*c-1 by omega) (Int.le_of_lt hH)
    rw [Int.add_mul, Int.one_mul] at this
    left; omega
  · rcases l with l | ⟨l, e⟩
    · left; exact ⟨l, a⟩
    · right; right; exact ⟨l.symm, .inl ⟨by omega, a⟩⟩
  rcases Int.lt_trichotomy z (2*c+1) with lt | rfl | gt
  · omega
  · rcases u with u | ⟨u, e⟩
    · right; left; exact ⟨u, b⟩
    · right; right; exact ⟨u, .inr ⟨by omega, b⟩⟩
  · have := Int.mul_le_mul_of_nonneg_right (show 2*c+1+1 ≤ z by omega) (Int.le_of_lt hH)
    rw [Int.add_mul (2*c+1), Int.one_mul] at this
    right; left; omega

/-- The reduced arguments of the table of hard cases, with their cells. -/
def hardPairs : List (Nat × W) := [
  (0, 0x33b8aa3b#32), (0, 0x37e338eb#32), (0, 0x383ecb1d#32), (0, 0x3a0b4316#32),
  (0, 0x3b429d37#32), (0, 0x3b53aa14#32), (1, 0xbbfaaca6#32), (6, 0x3b9abe20#32),
  (0, 0xb338aa3c#32), (0, 0xb4fdea14#32), (0, 0xb5160a52#32), (0, 0xb63b8cf0#32),
  (0, 0xb8d3d026#32), (62, 0x3ac56c90#32)]

noncomputable def pointOk (u : Run) (n : Nat) : Bool :=
  Nat.blt 0 (u.m0+n) &&
  forceWord (argument u.neg u.g (u.m0+n)) fun r =>
  hardPairs.contains (u.j, r) ||
  runFast 83 85 program [ASIF_EXP2_LO.getD u.j 0, ASIF_EXP2_HI.getD u.j 0, r] 3 fun h l =>
  forceInt (eval (line u.j u.neg u.g) (u.m0+n : Nat)) fun P =>
  between P ((val h + val l)*((2^(51+8*u.g) : Nat) : Int)) ((2^(200+8*u.g - half u) : Nat) : Int)
    ((2^(120+8*u.g) : Nat) : Int)

noncomputable def pointsOk (l : List Run) : Bool := l.all fun u => u.skip.all (pointOk u)

/-! The kernel keeps every number of a computation until its theorem is checked, so a theorem
covers a few runs only. -/

/-- The `i`-th group of `n` runs. -/
def part (l : List Run) (n i : Nat) : List Run := (l.drop (n*i)).take n

theorem of_parts {l : List Run} {n c : Nat} (len : l.length ≤ n*c) {p : Run → Prop}
    (h : ∀ i < c, ∀ u ∈ part l n i, p u) {u : Run} (hu : u ∈ l) : p u := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [z, Nat.zero_mul] at len; omega
    · exact z
  have d := Nat.div_add_mod k n
  have m := Nat.mod_lt k n0
  refine h (k/n) ((Nat.div_lt_iff_lt_mul n0).mpr (by rw [Nat.mul_comm]; omega)) _ ?_
  unfold part
  refine List.mem_of_getElem (i := k % n) (h := by simp; omega) ?_
  simp [d]

/-! Subnormal results have midpoints at other multiples of the grid than the odd ones, but
their arguments are multiples of `2^-17`. Move the polynomial by half a unit, so that the
sweep avoids every multiple. -/

def lowRun (j : Nat) (neg : Bool) : Run := ⟨j, neg, 17, 0, 9, if j == 0 then [0] else []⟩

def lowLine (j : Nat) (neg : Bool) : List Int :=
  Poly.add [((2^(336 - half (lowRun j neg)) : Nat) : Int)] (line j neg 17)

/-- Eight cells at a time. -/
noncomputable def lowClear (i : Nat) : Bool :=
  Sweep.forceMoments (Packed.moments 118 7) fun s => (List.range 8).all fun k =>
    Sweep.forceNat (8*i+k) fun j =>
    [false, true].all fun neg => Sweep.sweep s 118 7 (265 - half (lowRun j neg)) 71 (margin 17) 9
      (lowLine j neg) (lowRun j neg).skip

end AsIf.Exp2
