/-!
The scale search of llama.cpp's K-quants for several sub-blocks side by side, one per vector lane, as in
`benchmarks/gguf_quant/lanes.patch`. Arithmetic is a set of arbitrary functions, so the results hold for rounded
operations in every rounding mode, for infinities and for NaN.

* `lanes_eq`: every lane ends with the state of the scalar search over its own block.
* `same_candidate`: so it also picks the same candidate.
* `search_choose`, `none_better`, `first_wins`: which one that is. No candidate has a smaller error, and of several with
  equal errors the first one wins. The start wins against a candidate with an equal error.
* `levels_again`: the levels of the best candidate may be computed again at the end instead of being stored.
* `clamp_round`: the clamp may come before the rounding.

The model does not cover the C around it: loads, the transpose, the choice of the slow path for large values, that
`nearest_int` is such a rounding, nor that a compiler keeps the lanes apart and fuses no product.
-/

namespace AsIf.Optimizations.LaneSearch

variable {α β γ δ σ : Type}

/-- A blend: lane `r` takes `a` where the mask is set -/
def blend (m : Nat → Bool) (a b : Nat → σ) (r : Nat) : σ := if m r then a r else b r

/-- The scalar search. Candidate `c` computes a trial from the block `x` and the state, for example from the best minimum so
far. The state changes only if the trial is better. -/
def search (trial : β → γ → σ → σ) (better : β → γ → σ → Bool) (x : β) : List γ → σ → σ
  | [], s => s
  | c :: cs, s => search trial better x cs (if better x c s then trial x c s else s)

/-- The same candidates for all lanes. Every lane computes its trial, also if the scalar code would skip it. -/
def lanes (trial : β → γ → σ → σ) (better : β → γ → σ → Bool) (x : Nat → β) : List γ → (Nat → σ) → Nat → σ
  | [], s => s
  | c :: cs, s => lanes trial better x cs
      (blend (fun r => better (x r) c (s r)) (fun r => trial (x r) c (s r)) s)

/-- **Every lane ends with the state of the scalar search over its own block**, for any trial and any comparison. -/
theorem lanes_eq (trial : β → γ → σ → σ) (better : β → γ → σ → Bool) (x : Nat → β) (cs : List γ)
    (s : Nat → σ) (r : Nat) : lanes trial better x cs s r = search trial better (x r) cs (s r) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [lanes, ih, search]; rfl

/-- The search that also notes the number of the best candidate. Numbers start at `i`. -/
def noted (trial : β → γ → σ → σ) (x : β) (c : Nat × γ) (s : σ × Option Nat) : σ × Option Nat :=
  (trial x c.2 s.1, some c.1)

/-- **Every lane picks the candidate that the scalar search picks for its block.** -/
theorem same_candidate (trial : β → γ → σ → σ) (better : β → γ → σ → Bool) (x : Nat → β) (cs : List (Nat × γ))
    (s : Nat → σ) (r : Nat) :
    (lanes (noted trial) (fun x c s => better x c.2 s.1) x cs (fun r => (s r, none)) r).2 =
      (search (noted trial) (fun x c s => better x c.2 s.1) (x r) cs (s r, none)).2 := by
  rw [lanes_eq]

section Choice

variable {ε : Type} (lt : ε → ε → Bool)

/-- The decisions alone. The list has the error of each candidate, or `none` for one that has no solution (`D ≤ 0`). The
result is the least error so far and the number of its candidate, or the first arguments if the start wins. -/
def choose : List (Option ε) → ε → Option Nat → Nat → ε × Option Nat
  | [], b, k, _ => (b, k)
  | none :: es, b, k, i => choose es b k (i + 1)
  | some e :: es, b, k, i => if lt e b then choose es e (some i) (i + 1) else choose es b k (i + 1)

/-- The errors that the scalar search computes on its way. They may depend on the best state so far. -/
def errors (trial : β → γ → σ → σ) (solved : β → γ → σ → Bool) (err : β → γ → σ → ε) (best : σ → ε) (x : β) :
    List γ → σ → List (Option ε)
  | [], _ => []
  | c :: cs, s => (if solved x c s then some (err x c s) else none) ::
      errors trial solved err best x cs (if solved x c s && lt (err x c s) (best s) then trial x c s else s)

/-- The search of `make_qkx2_quants` and `make_qkx3_quants` decides as `choose` on the errors that it computes: it takes a
candidate that has a solution and an error below the best, and then keeps this error. -/
theorem search_choose (trial : β → γ → σ → σ) (solved : β → γ → σ → Bool) (err : β → γ → σ → ε) (best : σ → ε)
    (keeps : ∀ x c s, best (trial x c s) = err x c s) (x : β) (cs : List γ) (i : Nat) (s : σ) (k : Option Nat) :
    let better := fun x c s => solved x c s && lt (err x c s) (best s)
    let t := search (noted trial) (fun x c s => better x c.2 s.1) x ((cs.zipIdx i).map fun c => (c.2, c.1)) (s, k)
    (best t.1, t.2) = choose lt (errors lt trial solved err best x cs s) (best s) k i := by
  induction cs generalizing i s k with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.map_cons, search, errors, noted]
    cases h : solved x c s with
    | false => simpa [choose] using ih (i + 1) s k
    | true =>
      cases h' : lt (err x c s) (best s) with
      | false => simpa [choose, h'] using ih (i + 1) s k
      | true => simpa [choose, h', keeps] using ih (i + 1) (trial x c s) (some i)

variable (irrefl : ∀ a, lt a a = false) (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)

include trans in
/-- The least error never grows: it is the start or below it. -/
theorem choose_le (es : List (Option ε)) (b : ε) (k : Option Nat) (i : Nat) :
    (choose lt es b k i).1 = b ∨ lt (choose lt es b k i).1 b = true := by
  induction es generalizing b k i with
  | nil => exact .inl rfl
  | cons e es ih =>
    cases e with
    | none => exact ih b k (i + 1)
    | some e =>
      simp only [choose]
      split
      · next h =>
        rcases ih e (some i) (i + 1) with h' | h'
        · exact .inr (by rw [h']; exact h)
        · exact .inr (trans _ _ _ h' h)
      · exact ih b k (i + 1)

include trans in
/-- Whatever is not below the start is not below the result. -/
theorem not_below (es : List (Option ε)) (b : ε) (k : Option Nat) (i : Nat) (e : ε) (h : lt e b = false) :
    lt e (choose lt es b k i).1 = false := by
  rcases choose_le lt trans es b k i with h' | h'
  · rw [h']; exact h
  · cases h'' : lt e (choose lt es b k i).1 with
    | false => rfl
    | true => rw [trans _ _ _ h'' h'] at h; cases h

include irrefl trans in
/-- **No candidate has an error below the result.** This needs no total order, so NaN is allowed: it is never below. -/
theorem none_better (es : List (Option ε)) (b : ε) (k : Option Nat) (i : Nat) :
    lt b (choose lt es b k i).1 = false ∧ ∀ e, some e ∈ es → lt e (choose lt es b k i).1 = false := by
  induction es generalizing b k i with
  | nil => exact ⟨irrefl b, by simp⟩
  | cons o es ih =>
    refine ⟨not_below lt trans _ b k i b (irrefl b), fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hm
    · simp only [choose]
      split
      · exact not_below lt trans es e (some i) (i + 1) e (irrefl e)
      · next h => exact not_below lt trans es b k (i + 1) e (by simpa using h)
    · cases o with
      | none => exact (ih b k (i + 1)).2 e hm
      | some a =>
        simp only [choose]
        split
        · exact (ih a (some i) (i + 1)).2 e hm
        · exact (ih b k (i + 1)).2 e hm

/-- Two errors are alike if every comparison treats them the same, for example +0 and −0. -/
def Alike (a b : ε) : Prop := ∀ c, lt a c = lt b c

include irrefl trans in
/-- **The first one wins.** Either the start is kept, or the result belongs to candidate `m`, and neither the start nor any
candidate before `m` has an error like it. -/
theorem first_wins (es : List (Option ε)) (b : ε) (k : Option Nat) (i : Nat) :
    choose lt es b k i = (b, k) ∨
    ∃ m e, choose lt es b k i = (e, some (i + m)) ∧ es[m]? = some (some e) ∧ ¬ Alike lt b e ∧
      ∀ j < m, ∀ a, es[j]? = some (some a) → ¬ Alike lt a e := by
  have strict : ∀ a e, lt e a = true → ¬ Alike lt a e := fun a e h l => by
    have := l a
    rw [irrefl a, h] at this
    cases this
  induction es generalizing b k i with
  | nil => exact .inl rfl
  | cons o es ih =>
    have step : ∀ (b' : ε) (k' : Option Nat), lt b' b = true ∨ b' = b →
        (∀ a, o = some a → a = b' ∨ lt a b' = false) →
        (∃ m e, choose lt es b' k' (i + 1) = (e, some (i + 1 + m)) ∧ es[m]? = some (some e) ∧ ¬ Alike lt b' e ∧
          ∀ j < m, ∀ a, es[j]? = some (some a) → ¬ Alike lt a e) →
        ∃ m e, choose lt es b' k' (i + 1) = (e, some (i + m)) ∧ (o :: es)[m]? = some (some e) ∧ ¬ Alike lt b e ∧
          ∀ j < m, ∀ a, (o :: es)[j]? = some (some a) → ¬ Alike lt a e := by
      rintro b' k' hb ho ⟨m, e, h, at_m, other, before⟩
      have below : lt e b' = true := by
        rcases choose_le lt trans es b' k' (i + 1) with h' | h'
        · rw [h] at h'
          simp only at h'
          subst h'
          exact absurd (fun _ => rfl) other
        · rwa [h] at h'
      refine ⟨m + 1, e, by rw [h]; congr 2; omega, by simpa using at_m, ?_, ?_⟩
      · rcases hb with hb | rfl
        · exact strict _ _ (trans _ _ _ below hb)
        · exact strict _ _ below
      · intro j hj a ha
        cases j with
        | zero =>
          rcases ho a (by simpa using ha) with rfl | ho
          · exact strict _ _ below
          · intro l
            rw [← l b', ho] at below
            cases below
        | succ j => exact before j (by omega) a (by simpa using ha)
    cases o with
    | none =>
      simp only [choose]
      rcases ih b k (i + 1) with h | h
      · exact .inl h
      · exact .inr (step b k (.inr rfl) (by simp) h)
    | some a =>
      simp only [choose]
      split
      · next h =>
        rcases ih a (some i) (i + 1) with h' | h'
        · exact .inr ⟨0, a, by rw [h']; rfl, rfl, strict _ _ h, by omega⟩
        · exact .inr (step a (some i) (.inl h) (by simp) h')
      · next h =>
        rcases ih b k (i + 1) with h' | h'
        · exact .inl h'
        · exact .inr (step b k (.inr rfl) (by rintro _ ⟨⟩; exact .inr (by simpa using h)) h')

end Choice

/-- The scalar search stores the levels of the best candidate. `level` gives them from the block and a key (scale and minimum
of that candidate). -/
theorem levels_again (trial : β → γ → σ → σ) (better : β → γ → σ → Bool) (key : γ → σ → α) (level : β → α → δ)
    (x : β) (cs : List γ) (s : σ) (k : α) :
    search (fun x c (t : σ × δ) => (trial x c t.1, level x (key c t.1))) (fun x c t => better x c t.1) x cs (s, level x k) =
      ((search (fun x c (t : σ × α) => (trial x c t.1, key c t.1)) (fun x c t => better x c t.1) x cs (s, k)).1,
        level x (search (fun x c (t : σ × α) => (trial x c t.1, key c t.1)) (fun x c t => better x c t.1) x cs (s, k)).2) := by
  induction cs generalizing s k with
  | nil => rfl
  | cons c cs ih =>
    simp only [search]
    split
    · exact ih _ _
    · exact ih _ _

/-- The clamp may come before the rounding, for a monotone rounding to integers that keeps both limits. -/
theorem clamp_round (round : Rat → Int) (mono : ∀ a b, a ≤ b → round a ≤ round b) {lo hi : Int} (h : lo ≤ hi)
    (hlo : round lo = lo) (hhi : round hi = hi) (v : Rat) :
    round (if v ≤ lo then lo else if (hi : Rat) ≤ v then hi else v) = max lo (min hi (round v)) := by
  split
  · next h1 => have := mono v lo h1; omega
  · next h1 =>
    split
    · next h2 => have := mono hi v h2; omega
    · next h2 =>
      have a := mono lo v (Rat.le_of_lt (Rat.not_le.mp h1))
      have b := mono v hi (Rat.le_of_lt (Rat.not_le.mp h2))
      omega

/-- The planted defect "a tie takes the later candidate": with `≤` the last of two equal errors wins. -/
theorem tie_matters : (choose (fun a b : Nat => decide (a < b)) [some 1, some 1] 2 none 0).2 = some 0 ∧
    (choose (fun a b : Nat => decide (a ≤ b)) [some 1, some 1] 2 none 0).2 = some 1 := by decide

end AsIf.Optimizations.LaneSearch
