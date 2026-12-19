import AsIf.Float.Direct
import AsIf.Float.Root
import AsIf.X86.Activation
import AsIf.Optimizations.PackedWinner

/-!
The CPU RMSNorm in the pinned ggml build squares in binary32, widens
the rounded squares and accumulates left-to-right in binary64. The
division by the length is binary64. The remaining operations are in
binary32 and normalization precedes multiplication by the weight.

The sum here is a magnitude code. `left_correct` checks it against
binary32 multiply, widening and binary64 add for bounded finite inputs
when the final sum is finite. `mean_eq` specializes the division and
conversion back to binary32 to the 576-element rows in the capture.
-/

namespace AsIf.Mean

set_option exponentiation.threshold 2048

open Grid
open X86.Dot (addRN)
open X86.Dot.Act (add mul)

abbrev f := Format.binary32
abbrev g := Format.binary64

def unit32 (x : Nat) := value f.n (x % f.sign)
def unit64 (x : Nat) := value g.n x

def square (x : Nat) := round f (2^149) (unit32 x * unit32 x)
def term (x : Nat) := unit32 (square x) * 2^925

def step (s x : Nat) := round g 1 (unit64 s + term x)

def left (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => step (left x n) (x n)

def mean (n s : Nat) := round f (2^925) (unit64 (round g n (unit64 s)))

def root32 (x : Nat) := root f.n f.q x f.last

def inverse (n s eps : Nat) :=
  Division.divide f 0xffc00000 0x3f800000 (root32 (add eps (mean n s)))

def normalize (v scale weight : Nat) := mul (mul v scale) weight

private theorem positive (x : Nat) : Fused.negative (↑x) false = false := by
  simp [Fused.negative, show ¬((x : Int) < 0) by omega]

private theorem read_nonneg {format : Format} {x : Nat} (h : x < format.inf) :
    Fused.read format x = .finite (value format.n x) false := by
  have range := Nat.lt_trans h format.room
  simp [Fused.read, Nat.mod_eq_of_lt range, Nat.not_lt.mpr (Nat.le_of_lt h),
    Nat.ne_of_lt h, Nat.not_le.mpr range]

private theorem write_nonneg (format : Format) (nan x : Nat) :
    Fused.write format .nearest nan (.finite x false) = round format (2^format.q) x := by
  simp only [Fused.write, positive, Int.natAbs_natCast]
  rfl

theorem square_eq {x : Nat} (bits : x < 2*f.sign) (finite : x%f.sign < f.inf) :
    square x = mul x x := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words bits
  rw [(Format.packed s hm).1] at finite
  simp only [square, unit32, (Format.packed s hm).1, mul, Division.mul,
    Fused.read_pack s hm, Nat.not_lt.mpr (Nat.le_of_lt finite), Nat.ne_of_lt finite, ↓reduceIte,
    Fused.Exact.mul, Bool.xor_self]
  have eq : (if s then -↑(value f.n m) else ↑(value f.n m) : Int) *
      (if s then -↑(value f.n m) else ↑(value f.n m)) = ↑(value f.n m * value f.n m) := by
    cases s <;> simp [Int.neg_mul, Int.mul_neg]
  rw [eq, write_nonneg]
  rfl

theorem term_eq {x : Nat} (bits : x < 2*f.sign) (finite : x%f.sign < f.inf)
    (fits : square x < f.inf) :
    Fused.read g (Odd.widen Division.single.toExtension 0xfff8000000000000 (mul x x)) =
      .finite (term x) false := by
  rw [Odd.read_widen _ (by decide), ← square_eq bits finite]
  rw [read_nonneg fits, Fused.Exact.scale, ← Int.natCast_mul, term, unit32,
    Nat.mod_eq_of_lt (Nat.lt_trans fits f.room)]
  rfl

private theorem add_nonneg (format : Format) (x y nan : Nat) :
    Fused.write format .nearest nan
      (((Fused.Exact.finite x false).add .nearest (.finite y false)).scale format.q) =
    round format 1 (x+y) := by
  simp only [Fused.Exact.add, positive, Fused.Exact.scale, Bool.and_false,
    ← Int.natCast_add, ← Int.natCast_mul]
  change Fused.write format .nearest nan (.finite (↑((x+y)*2^format.q)) false) = _
  rw [write_nonneg]
  have pos : 0 < 2^format.q := Nat.pow_pos (by decide)
  apply Nat.le_antisymm
  · exact round_mono format pos (by decide : 0 < 1)
      (by rw [Nat.one_mul, Nat.mul_comm]; exact Nat.le_refl _)
  · exact round_mono format (by decide : 0 < 1) pos
      (by rw [Nat.one_mul, Nat.mul_comm]; exact Nat.le_refl _)

theorem step_eq {s x : Nat} (start : s < g.inf) (bits : x < 2*f.sign)
    (finite : x%f.sign < f.inf) (fits : square x < f.inf) :
    step s x = addRN g s (Odd.widen Division.single.toExtension 0xfff8000000000000 (mul x x)) := by
  rw [addRN, term_eq bits finite fits, read_nonneg start, add_nonneg]
  rfl

def accumulator (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => addRN g (accumulator x n)
      (Odd.widen Division.single.toExtension 0xfff8000000000000 (mul (x n) (x n)))

private theorem nondecreasing (x : Nat → Nat) (n : Nat) :
    left x n ≤ left x (n+1) := by
  have h : left x n ≤ g.inf := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (round_correct g (by decide : 0 < 1) _).1
  rw [left, step]
  have h₁ := round_exact g (by decide : 0 < 1) h
  apply Nat.le_trans (Nat.le_of_eq h₁.symm)
  exact round_mono g (by decide : 0 < 1) (by decide : 0 < 1)
    (by simp only [Nat.one_mul, unit64]; exact Nat.le_add_right ..)

/-- It suffices to bound the last accumulator and the input magnitudes.
The admitted binary32 inputs include subnormals and both signed zeros. -/
theorem left_correct {x : Nat → Nat} {n : Nat}
    (h : ∀ i < n, x i < 2*f.sign ∧ x i % f.sign < 0x5f800000) (finite : left x n < g.inf) :
    accumulator x n = left x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have start := Nat.lt_of_le_of_lt (nondecreasing x n) finite
    obtain ⟨bits, small⟩ := h n (Nat.lt_succ_self _)
    have bound : unit32 (x n) ≤ value f.n 0x5f7fffff := monotone f.nt (by omega)
    have fits : square (x n) < f.inf := by
      refine Nat.lt_of_le_of_lt ?_ (by decide +kernel : square 0x5f7fffff < f.inf)
      exact round_mono f (by decide : 0 < 2^149) (by decide : 0 < 2^149)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul bound bound))
    rw [accumulator, ih (fun i hi => h i (by omega)) start, left,
      step_eq start bits (Nat.lt_trans small (by decide)) fits]

def quotient (s : Nat) := Division.divide g 0xfff8000000000000 s 0x4082000000000000

theorem quotient_eq {s : Nat} (h : s < g.inf) :
    quotient s = round g 576 (unit64 s) := by
  have small : s < g.sign := Nat.lt_trans h g.room
  have mag : 0x4082000000000000 % g.sign = 0x4082000000000000 := by decide
  have value576 : value g.n 0x4082000000000000 = 576 * 2^g.q := by decide +kernel
  have pos : 0 < 2^g.q := Nat.pow_pos (by decide)
  have hp : 0 < 576 * 2^g.q := Nat.mul_pos (by decide) pos
  have finite : 0x4082000000000000 < g.inf := by decide
  simp only [quotient, Division.divide, Nat.mod_eq_of_lt small, mag,
    Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_lt.mpr (Nat.le_of_lt finite),
    Nat.ne_of_lt h, Nat.ne_of_lt finite, Nat.not_le.mpr small,
    Nat.not_le.mpr (Nat.lt_trans finite g.room), show (0x4082000000000000 : Nat) ≠ 0 by decide,
    decide_false, Bool.xor_false, false_or, and_false, ite_false, Format.pack,
    Bool.false_eq_true, value576, unit64]
  have eq : 576 * (value g.n s * 2^g.q) = 576 * 2^g.q * value g.n s := by
    rw [Nat.mul_assoc, Nat.mul_comm (value g.n s)]
  exact Nat.le_antisymm (round_mono g hp (by decide : 0 < 576) (Nat.le_of_eq eq))
    (round_mono g (by decide : 0 < 576) hp (Nat.le_of_eq eq.symm))

private theorem shrink {x : Nat} (h : x ≤ g.last) :
    Odd.shrink Division.single.toExtension 0xffc00000 x = round f (2^925) (unit64 x) := by
  have p := Odd.shrink_pack Division.single.toExtension 0xffc00000 false h
  simp only [Format.pack, Bool.false_eq_true, ite_false,
    show Division.single.toExtension.gap = 925 by decide] at p
  exact p

theorem mean_eq {s : Nat} (h : s < g.inf) :
    Odd.shrink Division.single.toExtension 0xffc00000 (quotient s) = mean 576 s := by
  have finite : round g 576 (unit64 s) ≤ s := by
    apply Nat.le_trans _ (Nat.le_of_eq (round_exact g (by decide : 0 < 1) (Nat.le_of_lt h)))
    exact round_mono g (by decide : 0 < 576) (by decide : 0 < 1) (by
      simp only [unit64, Nat.one_mul]; omega)
  rw [quotient_eq h]
  exact shrink (show round g 576 (unit64 s) ≤ g.last by unfold Format.last; omega)

theorem root_correct {x : Nat} (h : x < f.inf) : RootRNE f.n f.q x (root32 x) :=
  (Grid.root_correct (q := f.q) f.precision (show x ≤ f.last by unfold Format.last; omega)
    (by rw [f.endpoint]; exact f.one)).2

def directTerm (x : Nat) :=
  unit32 (Grid.direct f 23 (2^149) (unit32 x * unit32 x)) * 2^925

def directStep (s x : Nat) := Grid.direct g 52 1 (unit64 s + directTerm x)

def directLeft (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => directStep (directLeft x n) (x n)

theorem left_eq (x : Nat → Nat) (n : Nat) : left x n = directLeft x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [left, ih, directLeft, directStep, directTerm, direct_correct g (p := 52) rfl (by decide),
      direct_correct f (p := 23) rfl (by decide)]
    rfl

open Causal.Argmax.Packed

theorem packed {row n sum : Nat} (h : flags row n 0x5f800000 = 0)
    (ok : directLeft (lane row) n = sum) (finite : sum < g.inf) :
    accumulator (lane row) n = sum := by
  rw [← left_eq] at ok
  refine Eq.trans (left_correct ?_ (ok ▸ finite)) ok
  intro i hi
  exact ⟨Nat.mod_lt _ (by decide : 0 < 2^32), below h hi⟩

def after (skip correction s weight : Nat) :=
  normalize (add correction skip) (inverse 576 s 0x3727c5ac) weight

def narrow (x : Nat) := BF16.spec (BitVec.ofNat 32 x)

set_option maxHeartbeats 4000000

/-- Last projection coordinate 507 on `[xd`: two last-block sums
place the scaled result two and three FP32 steps from the midpoint. -/
theorem first :
    after 0x4267048d 0x42b28609 0x41266b694e358d19 0x3f5f0000 = 0x40658002 ∧
    after 0x4267048d 0x42b28600 0x41266b691fe94d27 0x3f5f0000 = 0x40657ffd ∧
    narrow 0x40658002 = 0x4066 ∧ narrow 0x40657ffd = 0x4065 := by decide +kernel

/-- Coordinate 377 on `."l`: both scales agree. One scaled word
is an exact BF16 tie with even retained code, the other is one FP32
step past it. -/
theorem second :
    inverse 576 0x41227f16338bbb99 0x3727c5ac = 0x3cfc8a8d ∧
    inverse 576 0x41227f16349884dc 0x3727c5ac = 0x3cfc8a8d ∧
    after 0xc17df798 0xc13d6782 0x41227f16338bbb99 0x3fdf0000 = 0xbfbe8000 ∧
    after 0xc17df798 0xc13d6784 0x41227f16349884dc 0x3fdf0000 = 0xbfbe8001 ∧
    narrow 0xbfbe8000 = 0xbfbe ∧ narrow 0xbfbe8001 = 0xbfbf := by decide +kernel

end AsIf.Mean
