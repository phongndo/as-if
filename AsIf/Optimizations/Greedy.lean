import AsIf.Semantics.Causal

/-!
Greedy speculative verification. In every nonempty round the first
token comes from the last committed scores. Only subsequent tokens are
guesses. On a mismatch the correction is the known token of the next
round; after a fully accepted block the same rule supplies the bonus.
There is no unevaluated last token, including on an end-of-generation
marker. The observation is the complete sequence of committed IDs and
scores plus the final cache in every layer.
-/

namespace AsIf.Causal

variable {X K R : Type}

structure Policy (R : Type) where
  choose : R → Nat
  stop : Nat → Bool

structure Block (R : Type) where
  rows : List (Nat × R)
  next : R
  halt : Bool

def Block.push (row : Nat × R) (b : Block R) := {b with rows := row::b.rows}

namespace Policy

def accept (p : Policy R) (prev : R) : List (Nat × R) → Block R
  | [] => ⟨[],prev,false⟩
  | (t,y)::rows =>
    if t = p.choose prev then
      if p.stop t then ⟨[(t,y)],y,true⟩
      else (p.accept y rows).push (t,y)
    else ⟨[],prev,false⟩

theorem kept_prefix (p : Policy R) (prev : R) (rows : List (Nat × R)) :
    (p.accept prev rows).rows <+: rows := by
  induction rows generalizing prev with
  | nil => exact List.prefix_refl _
  | cons row rows ih =>
    obtain ⟨t,y⟩ := row
    simp only [accept]
    split
    · split
      · exact ⟨rows,rfl⟩
      · exact List.cons_prefix_cons.mpr ⟨rfl,ih y⟩
    · exact ⟨_,rfl⟩

theorem pending (p : Policy R) (prev : R) (rows : List (Nat × R)) :
    (p.accept prev rows).next = ((p.accept prev rows).rows.map Prod.snd).getLastD prev := by
  induction rows generalizing prev with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨t,y⟩ := row
    simp only [accept]
    split
    · split
      · rfl
      · simpa only [Block.push, List.map_cons, List.getLastD_cons] using ih y
    · rfl

/-- A rejected token and everything following it are discarded. The
next token is determined by the *last kept* row, even if the last
observed speculative row would pick a different token. -/
theorem boundary (p : Policy R) (prev : R) (rows : List (Nat × R)) :
    let b := p.accept prev rows
    b.halt = false → ∀ t y rest, rows.drop b.rows.length = (t,y)::rest → t ≠ p.choose b.next := by
  induction rows generalizing prev with
  | nil => simp [accept]
  | cons row rows ih =>
    obtain ⟨a,z⟩ := row
    simp only [accept]
    split
    · split
      · simp
      · simp only [Block.push, List.length_cons, List.drop_succ_cons]
        exact ih z
    · simp only [List.length_nil, List.drop_zero, List.cons.injEq, Prod.mk.injEq]
      rintro _ t y rest ⟨⟨rfl,rfl⟩,rfl⟩
      assumption

end Policy

namespace Model

abbrev Result (X K R : Type) := Network X K × List (Nat × R)

def addRows (xs : List (Nat × R)) (r : Result X K R) : Result X K R := (r.1, xs ++ r.2)

/-- One token at a time, with a fresh decision after each token. -/
def serial (m : Model X R) (p : Policy R) : Nat → Network X K → R → Result X K R
  | 0, net, _ => (net, [])
  | n+1, net, prev =>
    let t := p.choose prev
    let (s,y) := m.consume net t
    if p.stop t then (s, [(t,y)])
    else addRows [(t,y)] (m.serial p n s y)

/-- Stage the whole proposal, then roll back every uncommitted cell. -/
def verify (m : Model X R) (p : Policy R) (net : Network X K) (prev : R) (ts : List Nat) :
    Network X K × Block R :=
  let (full,rows) := m.evaluate net ts
  let b := p.accept prev rows
  (trim (ts.length - b.rows.length) full, b)

def remaining (n : Nat) (b : Block R) := if b.halt then 0 else n - b.rows.length

/-- A direct observation at any rollback boundary, including after
rejecting the first guess. No continuation is required to observe it. -/
theorem committed (m : Model X R) (p : Policy R) (net : Network X K) (prev : R)
    (ts : List Nat) :
    let (s,b) := m.verify p net prev ts
    (s,b.rows) = m.teacher net (ts.take b.rows.length) := by
  have h := p.kept_prefix prev (m.evaluate net ts).2
  have fits := h.length_le
  rw [evaluate_length] at fits
  have eq := m.discard net ts _ fits
  rw [← List.prefix_iff_eq_take.mp h] at eq
  exact eq

/-- Even an entirely wrong guess with an arbitrary suffix is safe. This
lemma allows an empty accepted block; progress is proved separately. -/
theorem resume (m : Model X R) (p : Policy R) (net : Network X K) (prev : R)
    (n : Nat) (ts : List Nat) (fits : ts.length ≤ n) :
    let (s,b) := m.verify p net prev ts
    addRows b.rows (m.serial p (remaining n b) s b.next) = m.serial p n net prev := by
  induction ts generalizing n net prev with
  | nil => simp [verify, Policy.accept, remaining, addRows]
  | cons t ts ih =>
    cases n with
    | zero => simp at fits
    | succ n =>
      have short : ts.length ≤ n := by simpa using fits
      by_cases eq : t = p.choose prev
      · subst t
        have tail := ih (m.consume net (p.choose prev)).1 (m.consume net (p.choose prev)).2 n short
        cases done : p.stop (p.choose prev)
        · simp only [verify, evaluate_cons, Policy.accept, ↓reduceIte, done, Bool.false_eq_true,
            Block.push, remaining, List.length_cons, Nat.succ_sub_succ_eq_sub] at tail ⊢
          rw [serial]
          simp only [done, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (addRows [(p.choose prev, (m.consume net (p.choose prev)).2)]) tail
        · simp only [verify, evaluate_cons, Policy.accept, ↓reduceIte, done, remaining,
            List.length_cons, List.length_nil, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, rollback,
            serial, addRows, List.append_nil]
      · have no : (p.accept prev (m.evaluate net (t::ts)).2) = ⟨[], prev, false⟩ := by
          rw [evaluate_cons]
          simp only [Policy.accept, eq, ↓reduceIte]
        simp only [verify, no, remaining, List.length_nil, Nat.sub_zero, rollback, addRows,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, Prod.eta]

theorem progress (m : Model X R) (p : Policy R) (net : Network X K) (prev : R)
    (ts : List Nat) :
    let b := (m.verify p net prev (p.choose prev :: ts)).2
    1 ≤ b.rows.length ∧ b.rows.length ≤ ts.length + 1 := by
  have le := (p.kept_prefix prev (m.evaluate net (p.choose prev :: ts)).2).length_le
  rw [evaluate_length, List.length_cons] at le
  refine ⟨?_,le⟩
  simp only [verify, evaluate_cons, Policy.accept, ↓reduceIte]
  split <;> simp [Block.push]

/-- `fuel` bounds the number of model calls. Drafting sees the history
and the first known token. It has no obligation to be accurate. -/
def speculate (m : Model X R) (p : Policy R) (draft : List Nat → List Nat) :
    Nat → Nat → List Nat → Network X K → R → Result X K R
  | 0, _, _, net, _ => (net, [])
  | _+1, 0, _, net, _ => (net, [])
  | fuel+1, n+1, history, net, prev =>
    let t := p.choose prev
    let ts := t :: (draft (history ++ [t])).take n
    let (s,b) := m.verify p net prev ts
    addRows b.rows (m.speculate p draft fuel (remaining (n+1) b)
      (history ++ b.rows.map Prod.fst) s b.next)

theorem greedy (m : Model X R) (p : Policy R) (draft : List Nat → List Nat)
    (fuel n : Nat) (enough : n ≤ fuel) (history : List Nat) (net : Network X K) (prev : R) :
    m.speculate p draft fuel n history net prev = m.serial p n net prev := by
  induction fuel generalizing n history net prev with
  | zero => rw [show n = 0 by omega]; rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      let ts := (draft (history ++ [p.choose prev])).take n
      have h := m.progress p net prev ts
      let b := (m.verify p net prev (p.choose prev :: ts)).2
      have dec : remaining (n+1) b ≤ fuel := by
        have pos : 1 ≤ b.rows.length := h.1
        unfold remaining
        split <;> omega
      let s := (m.verify p net prev (p.choose prev :: ts)).1
      rw [speculate]
      change addRows b.rows (m.speculate p draft fuel (remaining (n+1) b)
        (history ++ b.rows.map Prod.fst) s b.next) = _
      rw [ih _ dec]
      exact m.resume p net prev (n+1) (p.choose prev::ts) (by simp [ts]; omega)

/-- Start with arbitrary initial caches and scores. Include prompt
processing, every prompt row, every generated row, and the final cache. -/
theorem request (m : Model X R) (p : Policy R) (draft : List Nat → List Nat)
    (n : Nat) (prompt : List Nat) (net : Network X K) (initial : R) :
    (let (s,rows) := m.evaluate net prompt
     addRows rows (m.speculate p draft n n prompt s ((rows.map Prod.snd).getLastD initial))) =
    (let (s,rows) := m.teacher net prompt
     addRows rows (m.serial p n s ((rows.map Prod.snd).getLastD initial))) := by
  simp only [evaluate_teacher, greedy _ _ _ _ _ (Nat.le_refl _)]

end Model
end AsIf.Causal
