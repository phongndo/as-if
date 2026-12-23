import AsIf.Float64.Example
import AsIfReal.Math64.Exact

/-!
The straight-line checker of `AsIf.Float64.Program` as a statement about real numbers. The kernel
check is over the rational numbers. Here its inputs and conclusions are in terms of `real64`, and
the value of an expression is a real number. A unit is `2^-320`.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Float64 AsIf.Float64.Program

set_option exponentiation.threshold 4000
set_option maxRecDepth 10000

theorem real64_rv (w : W64) : ((rv w : ℚ) : ℝ) = real64 w := by
  unfold rv real64
  push_cast
  rfl

/-- A bound in units, over the real numbers. -/
theorem within_real {x : ℚ} {c : ℤ} {r : ℕ} :
    In (c, r) x ↔ |(x:ℝ) - c/2^320| ≤ (r:ℝ)/2^320 := by
  have p : (0:ℝ) < 2^320 := by positivity
  have e : |(x:ℝ) - c/2^320| = |((x*Model.unit - c : ℚ) : ℝ)|/2^320 := by
    rw [← abs_of_pos p, ← abs_div, abs_of_pos p]
    unfold Model.unit
    push_cast
    congr 1
    field_simp
  rw [e, div_le_div_iff_of_pos_right p, abs_le]
  unfold In Within
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

/-- A polynomial with coefficients in units, the constant term first. -/
noncomputable def hornerReal : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => c/2^320 + x*hornerReal l x

/-- The value of an expression over the real numbers. -/
noncomputable def exReal (v : ℕ → ℝ) : Ex → ℝ
  | .var i => v i
  | .const c => c/2^320
  | .add a b => exReal v a + exReal v b
  | .sub a b => exReal v a - exReal v b
  | .mul a b => exReal v a * exReal v b
  | .poly l a => hornerReal l (exReal v a)

theorem horner_real (l : List ℤ) (x : ℚ) : ((horner l x : ℚ) : ℝ) = hornerReal l x := by
  induction l with
  | nil => simp [horner, hornerReal]
  | cons c l ih =>
    simp only [horner, hornerReal, ← ih]
    unfold Model.unit
    push_cast
    rfl

theorem ex_real (v : ℕ → ℚ) (e : Ex) : ((e.value v : ℚ) : ℝ) = exReal (fun i => v i) e := by
  induction e with
  | var i => rfl
  | const c => simp only [Ex.value, exReal]; unfold Model.unit; push_cast; rfl
  | add a b ha hb => simp only [Ex.value, exReal, ← ha, ← hb]; push_cast; rfl
  | sub a b ha hb => simp only [Ex.value, exReal, ← ha, ← hb]; push_cast; rfl
  | mul a b ha hb => simp only [Ex.value, exReal, ← ha, ← hb]; push_cast; rfl
  | poly l a ha => simp only [Ex.value, exReal, horner_real, ← ha]

/-- Every input is finite and lies in its interval. -/
def Inputs (box : List Range) (ws : List W64) : Prop :=
  List.Forall₂ (fun b w => finite w ∧ |real64 w - b.1/2^320| ≤ (b.2:ℝ)/2^320) box ws

theorem Inputs.box {box : List Range} {ws : List W64} (h : Inputs box ws) :
    Box box (ws.map rv) ∧ ∀ i, finite (reg ws i) := by
  induction h with
  | nil => exact ⟨trivial, fun i => Float64.finite_zero⟩
  | cons h _ ih =>
    refine ⟨⟨within_real.mpr (by rw [real64_rv]; exact h.2), ih.1⟩, fun i => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact ih.2 i

theorem Inputs.none : Inputs [] [] := .nil

/-- An input of at most `2^-k`. Give `k`, and rewrite a box like `[(0, 2^313)]` to
`[(0, 2^(320-7))]` with `show … from rfl` first. -/
theorem Inputs.small {box : List Range} {ws : List W64} (rest : Inputs box ws) {w : W64} (k : ℕ)
    (hk : k ≤ 320) (f : finite w) (h : |real64 w| ≤ 1/2^k) :
    Inputs ((0, 2^(320-k))::box) (w::ws) := by
  refine .cons ⟨f, ?_⟩ rest
  dsimp only
  rw [Int.cast_zero, zero_div, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  refine h.trans (le_of_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel hk]

/-- One exact word, such as a table entry, has radius 0. It must be a multiple of `2^-320`. -/
theorem Inputs.word {box : List Range} {ws : List W64} (rest : Inputs box ws) {w : W64}
    (f : finite w) (h : (2^754 : ℤ) ∣ Float64.val w) :
    Inputs (((Float64.val w).tdiv (2^754), 0)::box) (w::ws) := by
  refine .cons ⟨f, le_of_eq ?_⟩ rest
  dsimp only
  obtain ⟨c, hc⟩ := h
  have e : (Float64.val w).tdiv (2^754) = c := by
    rw [hc]; exact Int.mul_tdiv_cancel_left c (by positivity)
  rw [e]
  unfold real64
  rw [hc, show 1074 = 754 + 320 from rfl, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_div_mul_left _ _ (by positivity), sub_self, abs_zero, Nat.cast_zero, zero_div]

/-- **The checker over the real numbers.** Every register is finite, and every claim holds. -/
theorem analyze_real {T : ℕ} {p : List Op} {box : List Range} {l : List Claim}
    (ok : analyze T p box l = true) {ws : List W64} (h : Inputs box ws) :
    (∀ i, finite (reg (run p ws) i)) ∧ ∀ q ∈ l,
      |exReal (fun i => real64 (reg (run p ws) i)) q.1 - q.2.1/2^320| ≤ (q.2.2:ℝ)/2^320 := by
  obtain ⟨f, c⟩ := analyze_sound ok h.box.2 h.box.1
  refine ⟨f, fun q mem => ?_⟩
  have := within_real.mp (c q mem)
  rw [ex_real] at this
  simpa only [real64_rv] using this

/-- The same for each row of a table. -/
theorem table_real {T : ℕ} {p : List Op} {rows : List (List Range × List Claim)}
    (ok : table T p rows = true) {r : List Range × List Claim} (mem : r ∈ rows) {ws : List W64}
    (h : Inputs r.1 ws) : (∀ i, finite (reg (run p ws) i)) ∧ ∀ q ∈ r.2,
      |exReal (fun i => real64 (reg (run p ws) i)) q.1 - q.2.1/2^320| ≤ (q.2.2:ℝ)/2^320 :=
  analyze_real (List.all_eq_true.mp ok r mem) h

/-! The example over the real numbers. -/

/-- **A double-double polynomial**: every word is finite, and the value is within `2^-105` of the
exact polynomial with the coefficients of the program. The third one is `1/6` cut to a multiple of
`2^-320`, and the last one the word next to `1/24`. -/
theorem example_real {x : Sdd} (fx : finiteDD x) (h : |real64 x.hi| ≤ 1/2^7)
    (l : |real64 x.lo| ≤ 1/2^59) : finiteDD (Example.core x) ∧
      |realDD (Example.core x) - hornerReal Example.coefficients (realDD x)| ≤ 1/2^105 := by
  have inputs : Inputs Example.box [x.hi, x.lo] := by
    rw [show Example.box = [(0, 2^(320-7)), (0, 2^(320-59))] from rfl]
    exact (Inputs.none.small 59 (by norm_num) fx.2 l).small 7 (by norm_num) fx.1 h
  have r0 := reg_run Example.program (l := [x.hi, x.lo]) (i := 0) (by simp)
  have r1 := reg_run Example.program (l := [x.hi, x.lo]) (i := 1) (by simp)
  obtain ⟨f, c⟩ := analyze_real Example.accepts inputs
  rw [Example.core_run]
  generalize run Example.program [x.hi, x.lo] = R at *
  have c := c _ (List.mem_singleton_self _)
  refine ⟨⟨f 32, f 34⟩, ?_⟩
  unfold realDD
  dsimp only [Example.claim, exReal] at c ⊢
  rw [r0, r1, Int.cast_zero, zero_div, sub_zero] at c
  refine c.trans (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← pow_add]

end AsIfReal.Math64
