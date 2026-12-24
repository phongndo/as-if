import AsIf.Float64.Claims
import AsIf.Math64.Trace
import AsIf.Math64.Source.AtanCore

/-!
The arctangent of a double-double next to a table number `c = i/128`, for `i ≥ 1`, as a list of
operations. The kernel bounds its error for each `i`: `rows_accepted`. The row 0 needs a bound that
is relative to the argument, and `real/AsIfReal/Math64/AtanCore.lean` has it with the statements
over the real numbers.
-/

namespace AsIf.Math64.AtanCore
open Float64 Float64.Program

set_option exponentiation.threshold 4000
set_option maxRecDepth 10000

/-- The two words of an entry of the table. -/
def hi (j : Nat) : W64 := (ASIF_M64_ATAN.getD j default).getD 0 default
def lo (j : Nat) : W64 := (ASIF_M64_ATAN.getD j default).getD 1 default

/-- `asif_m64_atan_unit` after the choice of the entry `K`, for `c`, `e = 1 + c*c`, the low word `l`
of the argument and `n`, its high word less `c`. -/
def step (l n c e : W64) (K : Sdd) : Sdd :=
  let p := asif_m64_two_prod c n
  let s := asif_m64_fast_two_sum e p.hi
  let d : Sdd := ⟨s.hi, dadd s.lo (dfma c l p.lo)⟩
  let t := asif_m64_dd_div ⟨n, l⟩ d
  let z := dmul t.hi t.hi
  let e := dfma z (dfma z 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64)) 0x3fc999999999999a#64
  let w := dmul z (dfma t.hi (dfma z e (dneg 0x3fd5555555555555#64)) (dneg t.lo))
  let r := asif_m64_fast_two_sum K.hi t.hi
  ⟨r.hi, dadd r.lo (dadd K.lo (dadd t.lo w))⟩

/-- Registers 0 to 5 hold `l`, `n`, `c`, `e` and `K`. -/
def program : List Op := [
  .twoProd 2 1, .fastTwoSum 3 6, .fused 2 0 7, .add 9 10, -- 6, 8, 10, 11: the divisor (8, 11)
  .div 1 8, .neg 12, .fused 13 8 1, .add 14 0, .fused 13 11 15, .div 16 8, -- 17: t is (12, 17)
  .mul 12 12, -- 18: z
  .const 0x3fbc71c71c71c71c#64, .const 0x3fc2492492492492#64, .neg 20, .fused 18 19 21, -- 22
  .const 0x3fc999999999999a#64, .fused 18 22 23, -- 24
  .const 0x3fd5555555555555#64, .neg 25, .fused 18 24 26, -- 27
  .neg 17, .fused 12 27 28, .mul 18 29, -- 30: w
  .fastTwoSum 4 12, .add 17 30, .add 5 33, .add 32 34] -- 31, 33, 34, 35: the result (31, 35)

theorem step_run (l n c e : W64) (K : Sdd) : step l n c e K =
    ⟨reg (run program [l, n, c, e, K.hi, K.lo]) 31,
      reg (run program [l, n, c, e, K.hi, K.lo]) 35⟩ := by
  obtain ⟨a, b⟩ := K
  obtain ⟨R, hR⟩ : ∃ R, run program [l, n, c, e, a, b] = R := ⟨_, rfl⟩
  obtain ⟨h, k, old⟩ := trace (n := 6) hR rfl (by decide)
  have h0 : l = reg R 0 := old 0 (by decide)
  have h1 : n = reg R 1 := old 1 (by decide)
  have h2 : c = reg R 2 := old 2 (by decide)
  have h3 : e = reg R 3 := old 3 (by decide)
  have h4 : a = reg R 4 := old 4 (by decide)
  have h5 : b = reg R 5 := old 5 (by decide)
  dsimp only
  rw [hR]
  clear hR old
  subst h0 h1 h2 h3 h4 h5
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at k
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, k] at h
  simp only [step, asif_m64_dd_div, h]

/-- The polynomial `t - t^3/3 + t^5/5 - t^7/7 + t^9/9`, in units of `2^-320`. -/
def coefficients : List Int := [0, 2^320, 0, -(2^320/3), 0, 2^320/5, 0, -(2^320/7), 0, 2^320/9]

/-- The argument is within `2^-8` of `i/128`, and its low word is at most `2^-49`. -/
def box (i : Nat) : List Range := [(0, 2^(320-49)), (0, 2^(320-8)), (i * 2^313, 0),
  ((16384 + i*i) * 2^306, 0), ((val (hi i)).tdiv (2^754), 0), ((val (lo i)).tdiv (2^754), 0)]

/-- The quotient `t = (q - c)/(1 + c q)` for the argument `q = c + n + l`, the sum of the result,
and its low word. -/
def goals : List Claim := [
  (.sub (.mul (.add (.var 12) (.var 17))
      (.add (.const (2^320)) (.mul (.var 2) (.add (.var 2) (.add (.var 1) (.var 0))))))
    (.add (.var 1) (.var 0)), 0, 2^(320-97)),
  (.sub (.add (.var 31) (.var 35)) (.add (.add (.var 4) (.var 5))
    (.poly coefficients (.add (.var 12) (.var 17)))), 0, 17 * 2^(320-80)),
  (.var 35, 0, 2^(320-25))]

def row (i : Nat) : List Range × List Claim := (box i, goals)

/-- The rows 1 to 128. -/
def rows : List (List Range × List Claim) := (List.range 128).map fun i => row (i+1)

/-- Eight rows. A theorem for all rows would take too much memory. -/
abbrev Part (i : Nat) : Prop := table (2^210) program ((rows.drop (8*i)).take 8) = true

theorem part0 : Part 0 := by decide +kernel
theorem part1 : Part 1 := by decide +kernel
theorem part2 : Part 2 := by decide +kernel
theorem part3 : Part 3 := by decide +kernel
theorem part4 : Part 4 := by decide +kernel
theorem part5 : Part 5 := by decide +kernel
theorem part6 : Part 6 := by decide +kernel
theorem part7 : Part 7 := by decide +kernel
theorem part8 : Part 8 := by decide +kernel
theorem part9 : Part 9 := by decide +kernel
theorem part10 : Part 10 := by decide +kernel
theorem part11 : Part 11 := by decide +kernel
theorem part12 : Part 12 := by decide +kernel
theorem part13 : Part 13 := by decide +kernel
theorem part14 : Part 14 := by decide +kernel
theorem part15 : Part 15 := by decide +kernel

/-- **The kernel computation for all entries** but the first. -/
theorem rows_accepted : table (2^210) program rows = true :=
  table_part 8 16 (by decide) (by simp [rows]) fun i hi => match i with
  | 0 => part0
  | 1 => part1
  | 2 => part2
  | 3 => part3
  | 4 => part4
  | 5 => part5
  | 6 => part6
  | 7 => part7
  | 8 => part8
  | 9 => part9
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | n+16 => absurd hi (by omega)

/-- Without the error word of the last sum. -/
def lost : Op → Op
  | .add 32 34 => .add 34 6
  | o => o

theorem rejects_lost_error : table (2^210) (program.map lost) [row 77] = false := by decide +kernel

/-- `1/3` with an error in the fifth digit. -/
def wrong : Op → Op
  | .const 0x3fd5555555555555#64 => .const 0x3fd5555000000000#64
  | o => o

theorem rejects_constant : table (2^210) (program.map wrong) [row 1] = false := by decide +kernel

/-! The factor of `t^3` for `z = t^2`, for the row 0. -/

/-- `-1/3 + z/5 - z^2/7 + z^3/9` in the C code. -/
def factor (z : W64) : W64 :=
  dfma z (dfma z (dfma z 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64)) 0x3fc999999999999a#64)
    (dneg 0x3fd5555555555555#64)

def factorProgram : List Op := [
  .const 0x3fbc71c71c71c71c#64, .const 0x3fc2492492492492#64, .neg 2, .fused 0 1 3, -- 4
  .const 0x3fc999999999999a#64, .fused 0 4 5, -- 6
  .const 0x3fd5555555555555#64, .neg 7, .fused 0 6 8] -- 9

theorem factor_run (z : W64) : factor z = reg (run factorProgram [z]) 9 := by
  obtain ⟨R, hR⟩ : ∃ R, run factorProgram [z] = R := ⟨_, rfl⟩
  obtain ⟨h, k, old⟩ := trace (n := 1) hR rfl (by decide)
  have h0 : z = reg R 0 := old 0 (by decide)
  rw [hR]
  clear hR old
  subst h0
  simp only [factorProgram, Consts, width, Nat.reduceAdd, and_true] at k
  simp only [factorProgram, Steps, Step, width, Nat.reduceAdd, and_true, true_and, k] at h
  simp only [factor, h]

def factors : List Int := [-(2^320/3), 2^320/5, -(2^320/7), 2^320/9]

theorem factor_accepted : analyze (2^210) factorProgram [(0, 2^(320-15))]
    [(.sub (.var 9) (.poly factors (.var 0)), 0, 15 * 2^(320-58))] = true := by decide +kernel

theorem factor_rejects_bound : analyze (2^210) factorProgram [(0, 2^(320-15))]
    [(.sub (.var 9) (.poly factors (.var 0)), 0, 10 * 2^(320-58))] = false := by decide +kernel

end AsIf.Math64.AtanCore
