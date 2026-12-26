import AsIf.Semantics.Observation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Exact cost of fixed length communication with deadlines.

At a stage the encoder reads a symbol and emits a public symbol. It can
remember the entire input prefix and use any function of that prefix.
A final private message may see the complete input. Only final decoding
needs to be exact. This is a bound on the last message, not on working
memory. The two alphabets may change at every stage.
-/

namespace AsIfReal.Causal

open Fintype (card)

structure Stage where
  read : Nat
  emit : Nat
  input_pos : 0 < read
  output_pos : 0 < emit

def Input : List Stage → Type
  | [] => Unit
  | h :: t => Fin h.read × Input t

def Output (M : Type) : List Stage → Type
  | [] => M
  | h :: t => Fin h.emit × Output M t

/-- A holds the prefix known before the first step. The program for the
suffix has the enlarged prefix as its input. No bound on its size. -/
def Encoder (M : Type) : List Stage → Type → Type
  | [], A => A → M
  | h :: t, A => (A × Fin h.read → Fin h.emit) × Encoder M t (A × Fin h.read)

variable {A B M : Type} {steps : List Stage}

def run : (steps : List Stage) → {A : Type} → Encoder M steps A → A × Input steps →
    Output M steps
  | [], _, code, x => code x.1
  | _ :: t, _, code, x =>
    (code.1 (x.1, x.2.1), run t code.2 ((x.1, x.2.1), x.2.2))

def Feasible (steps : List Stage) (A M : Type) : Prop :=
  ∃ code : Encoder M steps A, Function.Injective (run steps code)

theorem sufficient (code : Encoder M steps A) :
    Function.Injective (run steps code) ↔ AsIf.Observation.Sufficient (run steps code) id :=
  ⟨fun inj _ _ h => inj h, fun ok _ _ h => ok _ _ h⟩

/-- Restrict the prefix to a particular fiber, or rename it by an
injective code. Both operations leave the suffix protocol intact. -/
def pre : (steps : List Stage) → {A B : Type} → (B → A) → Encoder M steps A →
    Encoder M steps B
  | [], _, _, f, code => code ∘ f
  | _ :: t, _, _, f, code =>
    (code.1 ∘ Prod.map f id, pre t (Prod.map f id) code.2)

theorem run_pre (f : B → A) (code : Encoder M steps A) (b : B) (x : Input steps) :
    run steps (pre steps f code) (b,x) = run steps code (f b,x) := by
  induction steps generalizing A B with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨u,y⟩ := x
    exact Prod.ext rfl (ih (Prod.map f id) code.2 (b,u) y)

def capacity : List Stage → Nat → Nat
  | [], m => m
  | h :: t, m => h.emit * capacity t m / h.read

/-- Work backwards from the private alphabet. After each emission, the
suffix must distinguish every prefix in the corresponding public class.
Conversely, pack prefixes into pairs of a public symbol and a rank. -/
theorem feasible_iff [Fintype A] [Fintype M] :
    Feasible steps A M ↔ card A ≤ capacity steps (card M) := by
  induction steps generalizing A with
  | nil =>
    constructor
    · rintro ⟨code,ok⟩
      have inj : Function.Injective (fun a => run [] code (a,())) := by
        intro x y h
        exact congrArg Prod.fst (ok h)
      exact Fintype.card_le_of_injective _ inj
    intro enough
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show card A ≤ card M from enough)
    refine ⟨e.toFun, ?_⟩
    rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ h
    exact Prod.ext (e.injective h) rfl
  | cons h t ih =>
    classical
    rw [capacity, Nat.le_div_iff_mul_le h.input_pos, ← Fintype.card_fin h.read,
      ← Fintype.card_prod]
    constructor
    · rintro ⟨⟨pub,code⟩,ok⟩
      let fiber (u : Fin h.emit) := {x : A × Fin h.read // pub x = u}
      have le (u : Fin h.emit) : card (fiber u) ≤ capacity t (card M) := by
        apply ih.mp
        refine ⟨pre t Subtype.val code, ?_⟩
        rintro ⟨⟨⟨a,i⟩,pa⟩,x⟩ ⟨⟨⟨b,j⟩,pb⟩,y⟩ same
        rw [run_pre, run_pre] at same
        have whole : (a,i,x) = (b,j,y) := ok (Prod.ext (pa.trans pb.symm) same)
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj whole |>.imp_right Prod.mk.inj
        rfl
      have sum : (∑ u, card (fiber u)) = card (A × Fin h.read) := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv pub)
      rw [← sum]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun u _ => le u))
    intro enough
    let K := Fin (capacity t (card M))
    have room : card (A × Fin h.read) ≤ card (Fin h.emit × K) := by
      simpa only [K, Fintype.card_prod, Fintype.card_fin] using enough
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
    obtain ⟨code,ok⟩ := (ih (A := K)).mpr (by rw [Fintype.card_fin])
    let rank := fun a => (e a).2
    refine ⟨(fun a => (e a).1, pre t rank code), ?_⟩
    rintro ⟨a,i,x⟩ ⟨b,j,y⟩ same
    change ((e (a,i)).1,run t (pre t rank code) ((a,i),x)) =
      ((e (b,j)).1,run t (pre t rank code) ((b,j),y)) at same
    obtain ⟨pub,rest⟩ := Prod.mk.inj same
    rw [run_pre, run_pre] at rest
    obtain ⟨sameRank,sameTail⟩ := Prod.mk.inj (ok rest)
    have pair : (a,i) = (b,j) := e.injective (Prod.ext pub sameRank)
    exact Prod.ext (Prod.mk.inj pair).1 (Prod.ext (Prod.mk.inj pair).2 sameTail)

/-- Least possible bound on the largest class after one output. -/
def next (h : Stage) (states : Nat) :=
  (states*h.read + (h.emit-1)) / h.emit

theorem next_le (h : Stage) {states k : Nat} :
    next h states ≤ k ↔ states*h.read ≤ h.emit*k := by
  rw [next, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h.output_pos, Nat.succ_mul, Nat.mul_comm k]
  have := h.output_pos
  omega

/-- Iterate forward, rounding at *each* prescribed output. -/
def demand : List Stage → Nat → Nat
  | [], states => states
  | h :: t, states => demand t (next h states)

theorem dual (steps : List Stage) (s m : Nat) :
    s ≤ capacity steps m ↔ demand steps s ≤ m := by
  induction steps generalizing s with
  | nil => rfl
  | cons h t ih =>
    rw [capacity, demand, Nat.le_div_iff_mul_le h.input_pos, ← ih, next_le]

theorem price [Fintype A] [Fintype M] :
    Feasible steps A M ↔ demand steps (card A) ≤ card M :=
  feasible_iff.trans (dual _ _ _)

def join (h : Stage) {s : Nat} (x : Fin s × Fin h.read) : Nat :=
  x.1.val * h.read + x.2.val

/-- One positional digit goes out, the quotient is the next state. -/
def step (h : Stage) {s : Nat} (x : Fin s × Fin h.read) :
    Fin h.emit × Fin (next h s) :=
  let z := join h x
  have lt : z < s*h.read := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right h.read x.1.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left x.2.isLt _
  (⟨z % h.emit, Nat.mod_lt _ h.output_pos⟩, ⟨z / h.emit, by
    rw [Nat.div_lt_iff_lt_mul h.output_pos, Nat.mul_comm]
    exact lt.trans_le ((next_le h).mp le_rfl)⟩)

theorem step_injective (h : Stage) (s : Nat) : Function.Injective (step h (s := s)) := by
  intro x y same
  obtain ⟨low,high⟩ := Prod.mk.inj same
  have combine : join h x = join h y := by
    conv_lhs => rw [← Nat.mod_add_div (join h x) h.emit]
    conv_rhs => rw [← Nat.mod_add_div (join h y) h.emit]
    exact congrArg₂ (· + ·) (congrArg Fin.val low)
      (congrArg (h.emit * ·) (congrArg Fin.val high))
  have fst (p : Fin s × Fin h.read) : join h p / h.read = p.1.val := by
    rw [join, Nat.mul_comm, Nat.mul_add_div h.input_pos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  have snd (p : Fin s × Fin h.read) : join h p % h.read = p.2.val := by
    rw [join, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  exact Prod.ext (Fin.ext (by rw [← fst x, ← fst y, combine]))
    (Fin.ext (by rw [← snd x, ← snd y, combine]))

/-- Attain the bound by a one-pass radix conversion. The receiver
inverts the steps in reverse order, starting at the private message. -/
def stream : (steps : List Stage) → (s : Nat) → Encoder (Fin (demand steps s)) steps (Fin s)
  | [], _ => id
  | h :: t, s =>
    (fun x => (step h x).1,
     pre t (fun x => (step h x).2) (stream t (next h s)))

theorem stream_ok (steps : List Stage) (s : Nat) :
    Function.Injective (run steps (stream steps s)) := by
  induction steps generalizing s with
  | nil =>
    rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ h
    exact Prod.ext (show x = y from h) rfl
  | cons h t ih =>
    let carry := fun p : Fin s × Fin h.read => (step h p).2
    let tail := pre t carry (stream t (next h s))
    rintro ⟨a,i,x⟩ ⟨b,j,y⟩ same
    change ((step h (a,i)).1, run t tail ((a,i),x)) =
      ((step h (b,j)).1, run t tail ((b,j),y)) at same
    obtain ⟨out,rest⟩ := Prod.mk.inj same
    unfold tail at rest
    rw [run_pre, run_pre] at rest
    obtain ⟨sameRank,sameTail⟩ := Prod.mk.inj (ih _ rest)
    have eq : (a,i) = (b,j) := step_injective h s (Prod.ext out sameRank)
    exact Prod.ext (Prod.mk.inj eq).1 (Prod.ext (Prod.mk.inj eq).2 sameTail)

end AsIfReal.Causal
