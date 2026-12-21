import AsIf.Optimizations.AnchorFMA
import AsIf.Optimizations.HypotExact
import AsIf.Optimizations.OrderDistance
import AsIf.Optimizations.OrderedMean
import AsIf.X86.ISA.FloatOps

/-!
A binary32 square, widened after rounding, followed by binary64
accumulation and division, then binary32 narrowing. This is a different
contract from the serial binary32 FMA square fold in AnchorFMA.
-/

namespace AsIf.Optimizations.SquareMean
open Format IEEE754 OrderedMean
open OrderDistance (Sum)
open X86.ISA.FloatOps (f32ToF64Nat)

/-- Round the product *before* widening, including overflow to +∞. -/
def term (x : Nat) : Nat := f32ToF64Nat (fmul .binary32 .rn 0 x x)

theorem rounded_square {f : Format} {x : Nat} (h : x % f.sign < f.inf) :
    fmul f .rn 0 x x = Grid.round f (2 ^ f.q) (AnchorFMA.square f x) := by
  have hz (a : Nat) : Fused.negative (↑a) false = false := by simp [Fused.negative]
  rw [fmul, AnchorFMA.read_square h]
  simp only [writeMode, hz, Format.pack, Bool.false_eq_true, ↓reduceIte,
    roundMag, Int.natAbs_natCast]

theorem term_bound {x : Nat} (h : x % binary32.sign ≤ binary32.inf) :
    term x ≤ binary64.inf := by
  have hs : fmul .binary32 .rn 0 x x ≤ binary32.inf := by
    rcases Nat.eq_or_lt_of_le h with he | hf
    · cases b : decide (binary32.sign ≤ x) <;>
        simp [fmul, Fused.read, he, b, Fused.Exact.mul, writeMode, Format.pack]
    rw [rounded_square hf]
    exact (Grid.round_correct _ (Nat.pow_pos (by decide)) _).1
  have ht := Nat.lt_of_le_of_lt hs binary32.room
  simp only [term, f32ToF64Nat, Nat.mod_eq_of_lt ht, Nat.not_le.mpr ht,
    Nat.not_lt.mpr hs, decide_false, Format.pack, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Nat.le_refl _
  split
  · exact Nat.zero_le _
  exact (Grid.round_correct _ (by decide : 0 < 1) _).1

/-- The value in the instruction model agrees exactly with the scale
change from the binary32 subnormal unit to the binary64 unit. -/
theorem exact_widen {w : Nat} (hw : w < binary32.inf) :
    f32ToF64Nat w < binary64.inf ∧
    Grid.value binary64.n (f32ToF64Nat w) =
      Grid.value binary32.n w * 2 ^ HypotExact.f32ToF64Shift := by
  have hs := Nat.lt_trans hw binary32.room
  obtain ⟨v, hv, eq, val⟩ := HypotExact.widen_f32_exact hw
  rcases Nat.eq_zero_or_pos w with rfl | pos
  · simp [f32ToF64Nat, binary64.pos, Nat.ne_of_lt binary32.pos,
      Nat.not_le.mpr hs, Grid.value, Format.pack]
  simp only [f32ToF64Nat, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs,
    Nat.not_lt.mpr (Nat.le_of_lt hw), Nat.ne_of_lt hw, Nat.ne_of_gt pos,
    Format.pack, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold HypotExact.f32ToF64Shift at eq
  rw [eq]
  exact ⟨hv, val⟩

def reference (xs : List Nat) : Nat :=
  mean (count xs.length) ((xs.map term).foldl (fadd binary64 .rn 0) 0)

def speculate (xs : List Nat) (t : Nat) : Nat :=
  let d := xs.length - 1
  let den := count xs.length
  let lo := mean den (t - d)
  let hi := mean den (min (t + d) binary64.inf)
  if lo = hi then lo else reference xs

variable {xs ys : List Nat} {t : Nat}

/-- The high endpoint can be formed with a single unsigned addition
before clamping at positive infinity. -/
theorem endpoint_fits (tree : Sum binary64 ys t) (hn : xs.length ≤ 2^53) :
    t + (xs.length - 1) < 2^64 := by
  have h : t ≤ 0x7ff0000000000000 := tree.bound
  omega

/-- The speculative tree may have any order and shape. It must consume
each widened rounded square once. Signed inputs, zeros, subnormals and
infinities are allowed. NaNs, flags, traps and timing are outside this
equality of result words. -/
theorem correct (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf)
    (hn : 0 < xs.length) (limit : xs.length ≤ 2^53)
    (perm : (xs.map term).Perm ys) (tree : Sum binary64 ys t) :
    speculate xs t = reference xs := by
  have serial := OrderDistance.serial (f := binary64) (xs := xs.map term) (by
    intro w hw
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hw
    exact term_bound (input x mem))
  obtain ⟨le, ge⟩ := OrderDistance.distance serial tree perm
  rw [List.length_map] at le ge
  obtain ⟨pos, fin, _⟩ := count_exact hn limit
  unfold speculate
  dsimp only
  split
  · rename_i eq
    exact (endpoint pos fin serial.bound le ge eq).symm
  · rfl

private theorem zero_add {x : Nat} (h : x ≤ binary64.inf) :
    fadd binary64 .rn 0 0 x = x := by
  rw [OrderDistance.add_eq (Nat.zero_le _) h, show Grid.value binary64.n 0 = 0 by
    simp [Grid.value], Nat.zero_add, ← Nat.one_mul (Grid.value binary64.n x),
    Grid.round_exact binary64 (by decide) h]

private theorem commute {x y : Nat} (ax : x ≤ binary64.inf) (ay : y ≤ binary64.inf) :
    fadd binary64 .rn 0 (fadd binary64 .rn 0 0 x) y =
      fadd binary64 .rn 0 (fadd binary64 .rn 0 0 y) x := by
  rw [zero_add ax, zero_add ay, OrderDistance.add_eq ax ay, OrderDistance.add_eq ay ax]
  exact congrArg (Grid.round binary64 1) (Nat.add_comm _ _)

/-- One term has no alternative order. Two terms commute, including
infinite squares. Hence an order-sensitive input needs at least three. -/
theorem pair {x y : Nat} (hx : x % binary32.sign ≤ binary32.inf)
    (hy : y % binary32.sign ≤ binary32.inf) :
    reference [x,y] = reference [y,x] := by
  exact congrArg (mean (count 2)) (commute (term_bound hx) (term_bound hy))

def scale (m : Nat) := fdiv binary32 .rn 0 0x3f800000
  (fsqrt binary32 .rn 0 (fadd binary32 .rn 0 m 0x358637bd))

set_option exponentiation.threshold 3072 in
/-- Same squares, distinct narrowed means and normalization scales.
The epsilon is binary32 10⁻⁶. -/
theorem triplet :
    reference [0x3f800000,0x3a5b6186,0x323504f4] = 0x3eaaaab3 ∧
    reference [0x3a5b6186,0x323504f4,0x3f800000] = 0x3eaaaab2 ∧
    scale 0x3eaaaab3 = 0x3fddb3bb ∧ scale 0x3eaaaab2 = 0x3fddb3bd := by
  decide +kernel

end AsIf.Optimizations.SquareMean
