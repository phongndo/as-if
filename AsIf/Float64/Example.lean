import AsIf.Float64.Claims
import AsIf.Math64.Trace

/-!
The checker at work: `1 + x + x^2/2 + x^3/6 + x^4/24` for a double-double `x` with `|x| ≤ 2^-7`, by
Horner steps in double-double arithmetic.

1. `core` is the function in the words of the C operations, `program` its list of operations, and
   `core_run` says that both compute the same words.
2. `accepts` is the kernel computation: the result is within `2^-105` of the exact polynomial.
3. `rejects_*` show that the check fails for a bound that is too small, for a lost error word and
   for a wrong constant.

`real/AsIfReal/Math64/Program.lean` states the result over the real numbers. The last examples are
a table with exact words, and a quotient with a negative denominator.
-/

namespace AsIf.Float64.Example
open Program Model Math64

set_option exponentiation.threshold 4000

def core (x : Sdd) : Sdd :=
  let p := asif_m64_two_prod x.hi 0x3fa5555555555555
  let l := dfma x.lo 0x3fa5555555555555 p.lo
  let s := asif_m64_fast_two_sum 0x3fc5555555555555 p.hi
  let r : Sdd := ⟨s.hi, dadd s.lo (dadd 0x3c65555555555555 l)⟩
  let p := asif_m64_two_prod x.hi r.hi
  let l := dfma x.hi r.lo (dfma x.lo r.hi p.lo)
  let s := asif_m64_fast_two_sum 0x3fe0000000000000 p.hi
  let r : Sdd := ⟨s.hi, dadd s.lo l⟩
  let p := asif_m64_two_prod x.hi r.hi
  let l := dfma x.hi r.lo (dfma x.lo r.hi p.lo)
  let s := asif_m64_fast_two_sum 0x3ff0000000000000 p.hi
  let r : Sdd := ⟨s.hi, dadd s.lo l⟩
  let p := asif_m64_two_prod x.hi r.hi
  let l := dfma x.hi r.lo (dfma x.lo r.hi p.lo)
  let s := asif_m64_fast_two_sum 0x3ff0000000000000 p.hi
  ⟨s.hi, dadd s.lo l⟩

/-- Registers 0 and 1 hold `x`. Each step multiplies the last pair by `x` and adds a coefficient. -/
def program : List Op := [
  .const 0x3fa5555555555555, -- 2: 1/24
  .const 0x3fc5555555555555, .const 0x3c65555555555555, -- 3, 4: 1/6
  .const 0x3fe0000000000000, .const 0x3ff0000000000000, -- 5, 6: 1/2 and 1
  .twoProd 0 2, .fused 1 2 8, .fastTwoSum 3 7, .add 4 9, .add 11 12, -- 10, 13
  .twoProd 0 10, .fused 1 10 15, .fused 0 13 16, .fastTwoSum 5 14, .add 19 17, -- 18, 20
  .twoProd 0 18, .fused 1 18 22, .fused 0 20 23, .fastTwoSum 6 21, .add 26 24, -- 25, 27
  .twoProd 0 25, .fused 1 25 29, .fused 0 27 30, .fastTwoSum 6 28, .add 33 31] -- 32, 34

theorem core_run (x : Sdd) : core x =
    ⟨reg (run program [x.hi, x.lo]) 32, reg (run program [x.hi, x.lo]) 34⟩ := by
  obtain ⟨a, b⟩ := x
  obtain ⟨R, hR⟩ : ∃ R, run program [a, b] = R := ⟨_, rfl⟩
  obtain ⟨h, c, old⟩ := trace (n := 2) hR rfl (by decide)
  have h0 : a = reg R 0 := old 0 (by decide)
  have h1 : b = reg R 1 := old 1 (by decide)
  dsimp only
  rw [hR]
  clear hR old
  subst h0 h1
  simp only [program, Consts, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [core, h]

/-- The coefficients in units of `2^-320`. That of `x^4` is the word, not `1/24`. -/
def coefficients : List Int := [2^320, 2^320, 2^319, 2^320/6, 0x15555555555555 * 2^263]

/-- `|x.hi| ≤ 2^-7` and `|x.lo| ≤ 2^-59`. -/
def box : List Range := [(0, 2^313), (0, 2^261)]

/-- The result is within `2^-k` of the polynomial at `x.hi + x.lo`. -/
def claim (k : Nat) : Claim :=
  (.sub (.add (.var 32) (.var 34)) (.poly coefficients (.add (.var 0) (.var 1))), 0, 2^(320-k))

theorem accepts : analyze (2^190) program box [claim 105] = true := by decide +kernel

theorem rejects_bound : analyze (2^190) program box [claim 108] = false := by decide +kernel

/-- Without the error word of the last product. -/
def lost : Op → Op
  | .fused 1 25 29 => .mul 1 25
  | o => o

theorem rejects_lost_error : analyze (2^190) (program.map lost) box [claim 105] = false := by
  decide +kernel

/-- The low word of `1/6` with the wrong sign. -/
def wrong : Op → Op
  | .const 0x3c65555555555555 => .const 0xbc65555555555555
  | o => o

theorem rejects_constant : analyze (2^190) (program.map wrong) box [claim 105] = false := by
  decide +kernel

/-! A table: `c + c*x` as a double-double for each word `c` of a list, and `|x| ≤ 2^-7`. -/

def tableProgram : List Op := [.twoProd 0 1, .fastTwoSum 0 2, .add 5 3] -- (4, 6)

/-- The row of a word: the word itself with radius 0, the interval of `x`, and the claim that the
result is within `2^-k` of `c + c*x`. -/
noncomputable def row (k : Nat) (c : Word) : List Range × List Claim :=
  ([((val c).tdiv (2^754), 0), (0, 2^313)],
    [(.sub (.add (.var 4) (.var 6)) (.add (.var 0) (.mul (.var 0) (.var 1))), 0, 2^(320-k))])

/-- The words 1, 1.25, -1.5 and 1.75. -/
def words : List Word :=
  [0x3ff0000000000000, 0x3ff4000000000000, 0xbff8000000000000, 0x3ffc000000000000]

theorem table_accepts : table (2^190) tableProgram (words.map (row 105)) = true := by
  decide +kernel

theorem table_rejects : table (2^190) tableProgram (words.map (row 107)) = false := by
  decide +kernel

/-! A quotient: `q = 1/(-1 - x)`, twice `q`, and the residual `1 + q*(1 + x)` that they leave. -/

def quotientProgram : List Op := [
  .const 0xbff0000000000000, .sub 1 0, .const 0x3ff0000000000000, .div 3 2, -- 4
  .const 0x4000000000000000, .scale 4 5] -- 6

def quotientClaims (k : Nat) : List Claim := [
  (.add (.const (2^320)) (.mul (.var 4) (.add (.const (2^320)) (.var 0))), 0, 2^(320-k)),
  (.sub (.var 6) (.add (.var 4) (.var 4)), 0, 2^200)]

theorem quotient_accepts :
    analyze (2^190) quotientProgram [(0, 2^313)] (quotientClaims 51) = true := by decide +kernel

theorem quotient_rejects :
    analyze (2^190) quotientProgram [(0, 2^313)] (quotientClaims 53) = false := by decide +kernel

end AsIf.Float64.Example
