import AsIf.Semantics.ThresholdMessages
import AsIf.Optimizations.BFOne.Message

/-!
The decoder sees the entire ordinary binary32 FMA. It sends a preview
of that word to the holder of the BF16 addend, who can reply once.
The decoder must then recover the single-rounded BF16 result.

Only the direction that *changes* the ordinary tie decision matters.
It depends on both sign and parity. Grouping the resulting threshold
questions gives all feasible budgets, even when a group straddles signs.
-/

namespace AsIf.BFOne.Message.Preview

open Observation ThresholdMessages X86

variable {k m : Nat}

/-- A single fixed protocol works for every permitted NaN selection.
Each budget counts available symbols, including unused ones. -/
def Feasible (k r : Nat) : Prop :=
  ∃ (preview : DWord → Fin k) (reply : Fin k → Word → Fin r) (decode : DWord → Fin r → Nat),
    ∀ n, Odd.wideNaN n → ∀ a b c,
      let w := rn n a b c
      decode w (reply (preview w) c) = reference n a b c

/-- A key larger than the last relevant band acts like a zero. -/
def key (c : Word) : Option Nat :=
  let g := band (c.toNat%32768)
  if c.toNat%32768 = 0 ∨ 27 ≤ g then none
  else some ((if 32768 ≤ c.toNat then 27 else 0) + g)

def direction (i : Nat) (s : Bool) := if i%2 = 0 then s else !s

def row (i : Nat) (s : Bool) :=
  (if direction i s then 27 else 0) + (i/128 - 18)/9

def index (w : DWord) := w.toNat%0x80000000/65536
def negative (w : DWord) := decide (0x80000000 ≤ w.toNat)

def request (k m : Nat) (pos : 0 < k) (w : DWord) : Fin k :=
  ask k m (row (index w) (negative w)) pos

def reply (m : Nat) (q : Fin k) (c : Word) : Fin (m+1) :=
  send 27 m q (key c)

def substitute (i : Nat) (s change : Bool) :=
  if 18 ≤ i/128 ∧ change then (if direction i s then 32769 else 1) else 0

def recover (pos : 0 < k) (w : DWord) (r : Fin (m+1)) : Nat :=
  let i := index w
  let s := negative w
  let change := answer 27 (row i s) (request k m pos w) r
  narrow (substitute i s change) w.toNat

private theorem changes {i x y : Nat} {c : Word} (evidence : Info c.toNat x y)
    (hi : i < 0x7f80) (hit : code i = x%0x80000000) (s : Bool) :
    (18 ≤ i/128 ∧ test 27 (row i s) (key c)) ↔
    Far i (c.toNat%32768) ∧ decide (32768 ≤ c.toNat) = direction i s := by
  rw [far_iff evidence hi hit]
  unfold key
  dsimp only
  split
  · simp only [test, Option.any_none, Bool.false_eq_true, and_false]
    exact ⟨False.elim, fun ⟨⟨nz, le⟩, _⟩ => by omega⟩
  · cases dir : direction i s <;> by_cases neg : 32768 ≤ c.toNat <;>
      simp [test, row, dir, neg] <;> omega

private theorem repair {i x y : Nat} {c : Word} (evidence : Info c.toNat x y)
    (hi : i < 0x7f80) (hit : code i = x%0x80000000) (s : Bool) :
    let d := substitute i s (test 27 (row i s) (key c))
    bump i (d%32768) (s == decide (32768 ≤ d)) =
      bump i (c.toNat%32768) (s == decide (32768 ≤ c.toNat)) := by
  dsimp only [substitute]
  simp only [changes evidence hi hit s]
  have neutral : ¬ Far i 0 := by simp [Far]
  by_cases far : Far i (c.toNat%32768)
  · have shift := far.2
    have tiny : Far i 1 := ⟨by decide, by have := far.1; omega⟩
    rw [bump, bump, ite_eq_left far]
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with parity | parity <;>
      cases s <;> cases neg : decide (32768 ≤ c.toNat) <;>
      simp [direction, parity, ite_eq_left far] <;>
      first | exact tiny.2 | rw [ite_eq_right neutral]
  · rw [ite_eq_right (show ¬ (Far i (c.toNat%32768) ∧ _) from fun h => far h.1)]
    simp only [bump, ite_eq_right far, Nat.zero_mod, ite_eq_right neutral]

theorem correct (pos : 0 < k) (room : 54 ≤ k*m) {n : DWord}
    (hn : Odd.wideNaN n) (a b c : Word) :
    let w := rn n a b c
    recover pos w (reply m (request k m pos w) c) = reference n a b c := by
  let w := rn n a b c
  refine (narrow_eq (c := c.toNat) ?_).trans (BFOne.correct hn a b c)
  intro i hi hit
  have eq : index w = i := by
    unfold index w
    unfold code at hit
    omega
  have valid : row i (negative w) < 2*27 := by unfold row; split <;> omega
  dsimp only [w] at eq valid
  simp only [request, reply, eq, ThresholdMessages.correct room valid]
  exact repair (info hn a b c) hi hit (negative w)

theorem sufficient (room : 54 ≤ k*m) : Feasible k (m+1) := by
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro eq; rw [eq, Nat.zero_mul] at room; omega)
  exact ⟨request k m pos, reply m, recover pos, fun _ hn => correct pos room hn⟩

end AsIf.BFOne.Message.Preview
