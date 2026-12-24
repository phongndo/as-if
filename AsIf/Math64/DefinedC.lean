import AsIf.Math64.C

/-!
The words in which `tests/oracle/lean_defined64.py` states when C defines the operations of a
function. `f_defined x = true` in `Defined` says so for the operations that `f x` executes. The
header of that program has the exact meaning.

The first part has the definitions that a reviewer has to read. The second part proves how the
conditions of loops follow from an invariant.
-/

namespace AsIf.Math64
open Format

set_option exponentiation.threshold 2200

/-! ## Definitions -/

/-- `size_t` holds the result `n` of an operation on sizes. So C computes the same number. -/
def inSize (n : Nat) : Bool := Nat.blt n (2^64)

/-- `asif_m64_more(n)` stops the program. Nothing is executed after that. -/
def stops (n : Nat) : Bool := Nat.blt ((2^64 - 1) / 1024) n

/-- The integer that a conversion of the number `a` gives, which rounds toward zero. -/
def whole (a : W64) : Int := (Float64.val a).tdiv (2^1074)

/-- `a` is no NaN and no infinity. -/
def isFinite (a : W64) : Bool := decide (a.toNat % binary64.sign < binary64.inf)

/-- C defines `(int32_t)a`: the integer part of the number `a` is a value of that type. -/
def fitsI32 (a : W64) : Bool :=
  isFinite a && decide (-2^31 ≤ whole a) && decide (whole a < 2^31)

/-- C defines `(int64_t)a`. -/
def fitsI64 (a : W64) : Bool :=
  isFinite a && decide (-2^63 ≤ whole a) && decide (whole a < 2^63)

/-- Each of the `n` steps of `loop f n s` meets its conditions: `d k` has those of step `k`, for the
state before that step. -/
def loopD {σ : Type} (f : Nat → σ → σ) (d : Nat → σ → Bool) : Nat → σ → Bool
  | 0, _ => true
  | n+1, s => loopD f d n s && d n (loop f n s)

/-- The same for `while (c s) s := f s` and the steps that run within `fuel`: `t` has the conditions
of the test `c`, and `d` those of the body `f`. -/
def whileD {σ : Type} (c t : σ → Bool) (f : σ → σ) (d : σ → Bool) : Nat → σ → Bool
  | 0, _ => true
  | n+1, s => t s && cond (c s) (d s && whileD c t f d n (f s)) true

/-- The same for `for (;; s := next s) if (body s) return r;`. `d` has the conditions of the body.
`move go s` has those of the step from `s` to the next state, and goes on with `go` in that state.
If a loop inside of the body needs more fuel, nothing after it runs within this fuel. -/
def searchD {σ ρ : Type} (body : σ → Option (Option ρ)) (d : σ → Bool)
    (move : (σ → Bool) → σ → Bool) : Nat → σ → Bool
  | 0, _ => true
  | n+1, s => d s && match body s with
    | some none => move (searchD body d move n) s
    | _ => true

/-! ## What the definitions say -/

theorem inSize_iff {n : Nat} : inSize n = true ↔ n < 2^64 := by rw [inSize, Nat.blt_eq]

theorem stops_iff {n : Nat} : stops n = true ↔ 2^54 ≤ n := by
  rw [stops, Nat.blt_eq]
  omega

theorem isFinite_iff {a : W64} : isFinite a = true ↔ Float64.finite a := decide_eq_true_iff

theorem fitsI32_iff {a : W64} :
    fitsI32 a = true ↔ Float64.finite a ∧ -2^31 ≤ whole a ∧ whole a < 2^31 := by
  simp only [fitsI32, Bool.and_eq_true, isFinite_iff, decide_eq_true_eq, and_assoc]

theorem fitsI64_iff {a : W64} :
    fitsI64 a = true ↔ Float64.finite a ∧ -2^63 ≤ whole a ∧ whole a < 2^63 := by
  simp only [fitsI64, Bool.and_eq_true, isFinite_iff, decide_eq_true_eq, and_assoc]

variable {σ ρ : Type} {n m : Nat} {s : σ}

/-- `loopD` is about every step, in the state before it. -/
theorem loopD_iff {f : Nat → σ → σ} {d : Nat → σ → Bool} :
    loopD f d n s = true ↔ ∀ k < n, d k (loop f k s) = true := by
  induction n with
  | zero => simp [loopD]
  | succ n ih =>
    rw [loopD, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, l⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with c | rfl
      · exact h k c
      · exact l
    · exact fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- What fails within `n` steps also fails within more. So it is enough to look at large numbers. -/
theorem whileD_mono {c t : σ → Bool} {f : σ → σ} {d : σ → Bool}
    (h : whileD c t f d m s = true) (le : n ≤ m) : whileD c t f d n s = true := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    unfold whileD at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    cases e : c s
    · rfl
    · simp only [e, Bool.cond_true, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2 (by omega)⟩

/-! ## Loops with an invariant -/

/-- The conditions of a loop, and the invariant after it. -/
theorem loopD_ind {f : Nat → σ → σ} {d : Nat → σ → Bool} (P : Nat → σ → Prop) (start : P 0 s)
    (step : ∀ k < n, ∀ t, P k t → d k t = true ∧ P (k+1) (f k t)) :
    loopD f d n s = true ∧ P n (loop f n s) := by
  induction n with
  | zero => exact ⟨rfl, start⟩
  | succ n ih =>
    obtain ⟨h, p⟩ := ih fun k hk => step k (by omega)
    obtain ⟨g, q⟩ := step n (by omega) _ p
    exact ⟨by rw [loopD, h, g]; rfl, q⟩

/-- The conditions alone, for an invariant that does not depend on the number of the step. -/
theorem loopD_true {f : Nat → σ → σ} {d : Nat → σ → Bool} (P : σ → Prop) (start : P s)
    (step : ∀ k < n, ∀ t, P t → d k t = true ∧ P (f k t)) : loopD f d n s = true :=
  (loopD_ind (fun _ => P) start step).1

/-- What each step keeps holds after the loop. -/
theorem loop_keep {f : Nat → σ → σ} (P : σ → Prop) (start : P s)
    (step : ∀ k < n, ∀ t, P t → P (f k t)) : P (loop f n s) := by
  induction n with
  | zero => exact start
  | succ n ih => exact step n (by omega) _ (ih fun k hk => step k (by omega))

theorem whileD_true {c t : σ → Bool} {f : σ → σ} {d : σ → Bool} (P : σ → Prop) (start : P s)
    (test : ∀ x, P x → t x = true)
    (step : ∀ x, P x → c x = true → d x = true ∧ P (f x)) : whileD c t f d n s = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold whileD
    rw [test s start, Bool.true_and]
    cases e : c s
    · rfl
    · obtain ⟨g, q⟩ := step s start e
      rw [Bool.cond_true, g, ih q]
      rfl

theorem searchD_true {body : σ → Option (Option ρ)} {d : σ → Bool}
    {move : (σ → Bool) → σ → Bool} (P : σ → Prop) (start : P s) (ok : ∀ x, P x → d x = true)
    (step : ∀ go : σ → Bool, (∀ x, P x → go x = true) → ∀ x, P x → move go x = true) :
    searchD body d move n s = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold searchD
    rw [ok s start, Bool.true_and]
    split
    · exact step _ (fun _ h => ih h) s start
    · rfl

end AsIf.Math64
