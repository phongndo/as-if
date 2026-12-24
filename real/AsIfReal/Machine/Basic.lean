import AsIf.Machine.Link
import AsIf.Machine.Math64.Public
import AsIfReal.Math64.Total

/-!
From a contract about machine code to a statement about real numbers.

`AsIf.X86.Machine64` and `AsIf.AArch64.Machine64` prove that the bytes of a function compute its
Lean definition when some number of steps is enough. `AsIfReal.Math64.Total` proves for all words
that some number is enough and what the result is. Together they say: from every state in which the
program is loaded and the function is called with the word `x`, the machine comes back with a word
`y` that is `Correct` for `x`. No compiler and no translator is left in between.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal.Math64

/-- `y` is right for the argument `x`: a NaN for a NaN, `A` for `+inf`, `B` for `-inf`, and `R x y`
for a finite word. The sign and payload of a NaN result are left open, as the machines differ. -/
def Correct (A B : W64) (R : W64 → W64 → Prop) (x y : W64) : Prop :=
  ∃ w, Tag.Same .d y w ∧
    if 0x7ff0000000000000 < Total.mag x then w = Total.nan else if x = Total.inf then w = A
    else if x = Total.minf then w = B else Total.mag x < 0x7ff0000000000000 ∧ R x w

/-- The code at `entry` comes back with a `Correct` result for every word in the register `r`,
or ends in a state with `Ab`. -/
def Rounded (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (c : Call) (r q : Nat)
    (I J : W64) (R : W64 → W64 → Prop) : Prop :=
  ∀ s, s.pc = E.base + BitVec.ofNat 64 c.id → Ready A P E c.frame s →
    Reach A.dec E (fun t => Ab t ∨ Returned A c s t ∧ Correct I J R (s.reg r) (t.reg q)) s

theorem ends {f : ℕ → Option W64} {y : W64} (h : Total.Ends f y) : AsIf.Machine.Ends f :=
  let ⟨n, h⟩ := h; ⟨y, n, h n le_rfl⟩

theorem limit_of {f : ℕ → Option W64} {y : W64} (m : Mono f) (h : Total.Ends f y) :
    limit f = y := let ⟨n, h⟩ := h; limit_eq m (h n le_rfl)

/-- A function with a number of steps. -/
theorem rounded {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {r q : ℕ}
    {f : ℕ → W64 → Option W64} {I J : W64} {R : W64 → W64 → Prop}
    (m : ∀ x, Mono (f · x)) (h : Total.OnWords f I J R)
    (fn : Implements A P E Ab c.id c (Math64.unary f c).pre (Math64.unary f c).f)
    (args : c.args = [(r, .word)]) (res : c.res = [(q, .d, 64)]) :
    Rounded A P E Ab c r q I J R := by
  intro s pc ready
  obtain ⟨y, e, hy⟩ := h (s.reg r)
  refine (fn s [s.reg r] pc ready ?_ (ends e)).mono fun t => ?_
  · rw [args]; exact ⟨rfl, trivial⟩
  · refine Or.imp_right (And.imp_right fun k => ?_)
    rw [res] at k
    refine ⟨y, ?_, hy⟩
    exact (show (Math64.unary f c).f 0 [s.reg r] = y from limit_of (m _) e) ▸ k.1

/-- A function without one. -/
theorem rounded' {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {c : Call} {r q : ℕ}
    {f : W64 → W64} {I J : W64} {R : W64 → W64 → Prop}
    (h : Total.OnWords (fun _ x => some (f x)) I J R)
    (fn : Implements A P E Ab c.id c (Math64.unary' f c).pre (Math64.unary' f c).f)
    (args : c.args = [(r, .word)]) (res : c.res = [(q, .d, 64)]) :
    Rounded A P E Ab c r q I J R := by
  intro s pc ready
  obtain ⟨y, ⟨n, e⟩, hy⟩ := h (s.reg r)
  refine (fn s [s.reg r] pc ready ?_ trivial).mono fun t => ?_
  · rw [args]; exact ⟨rfl, trivial⟩
  · refine Or.imp_right (And.imp_right fun k => ?_)
    rw [res] at k
    refine ⟨y, ?_, hy⟩
    exact (show (Math64.unary' f c).f 0 [s.reg r] = y from Option.some.inj (e n le_rfl)) ▸ k.1

end AsIfReal.Machine
