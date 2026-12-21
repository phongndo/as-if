import AsIf.Optimizations.HeadTrace

/-!
Knowing the entire sequence of binary32 partial sums, starting with
the first product, saves exactly one raw weight per row in the worst
case. We count queries to individual raw weights after the trace has
been provided. The algorithm receives no other weight summaries.
-/

namespace AsIf.Head.Access
open Trace

abbrev Matrix := Nat → Nat → Nat

/-- The same BF16 query for every row. -/
def x : Nat → Nat
  | 0 => 0x3f90
  | 2 => 0x3f8a
  | _ => 0x3f80

/-- The ordinary instance has a strict rounded leader in row zero. -/
def base : Matrix
  | _, 0 => 0x3f68
  | 0, 1 => 0x3383
  | 0, 2 => 0x3080
  | _, _ => 0x3300

def expected : Matrix
  | _, 0 => 0
  | _, 1 => 0x3f828000
  | 0, _ => 0x3f828001
  | _, _ => 0x3f828000

/-- In a challenger, *any* fraction bit suffices. In the leader,
we choose a specific bit for each column. -/
def bit (i j : Nat) (b : Fin 7) :=
  if i = 0 then (if j = 1 then 0 else if j = 2 then 7 else 8) else b.val

def altered (i j : Nat) (b : Fin 7) : Nat := base i j ^^^ 2 ^ bit i j b

def change (r c : Nat) (b : Fin 7) : Matrix := fun i j =>
  if i = r ∧ j = c then altered r c b else base i j

def Valid (a : Nat) := 86 * 128 ≤ a ∧ a ≤ 0x3f80

def Step (i j a : Nat) :=
  Valid a ∧ next (expected i j) (term a (x j)) = expected i (j+1)

/-- The difference in exact scores, in units of 2^-266.
In units of one binary32 ULP here it is 10 / 16384. -/
def gap := 10 * 2 ^ 229

theorem step (i j : Nat) : Step i j (base i j) := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, _+3 | _+1, 0 | _+1, 1 | _+1, 2 | _+1, _+3 =>
    simp only [Step, Valid, x, expected, base]
    decide +kernel

theorem activation (j : Nat) : Range (x j) := by
  match j with
  | 0 | 1 | 2 | _+3 => simp only [Range, x]; decide

def Shift (i a z : Nat) := if i = 0 then z + gap < a else a + gap < z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem perturb (i j : Nat) (hj : 0 < j) :
    ∀ b : Fin 7, Step i j (altered i j b) ∧
      Shift i (term (base i j) (x j)) (term (altered i j b) (x j)) := by
  match i,j with
  | _, 0 => omega
  | 0, 1 | 0, 2 | 0, _+3 | _+1, 1 | _+1, 2 | _+1, _+3 =>
    simp only [Shift, Step, Valid, altered, bit, x, expected, base, Nat.succ_ne_zero,
      Nat.succ.injEq, ↓reduceIte]
    decide +kernel

def partialSum (w : Matrix) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => next (partialSum w i n) (term (w i n) (x n))

def score (w : Matrix) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => score w i n + term (w i n) (x n)

theorem gap_positive : 0 < gap := by decide

theorem lead (i n : Nat) (hi : 0 < i) (hn : 3 ≤ n) :
    score base 0 n = score base i n + gap := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  cases i with
  | zero => omega
  | succ i =>
    clear hn
    induction k with
    | zero => simp only [score, base]; decide +kernel
    | succ k ih =>
      rw [Nat.add_succ,score,score,ih]
      have h : base 0 (3+k) = base (i+1) (3+k) := by rw [Nat.add_comm]; rfl
      rw [h, Nat.add_right_comm]

theorem trace_eq {w : Matrix} (h : ∀ i j, Step i j (w i j)) :
    partialSum w = expected := by
  funext i j
  induction j with
  | zero => rfl
  | succ j ih => rw [partialSum,ih]; exact (h i j).2

theorem changed (r c : Nat) (hc : 0 < c) (b : Fin 7) (i j : Nat) :
    Step i j (change r c b i j) := by
  unfold change
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact (perturb i j hc b).1
  · exact step i j

theorem strict (i n : Nat) (hi : 0 < i) (hn : 2 ≤ n) :
    store (expected i n) < store (expected 0 n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  cases i with
  | zero => omega
  | succ i => rw [Nat.add_comm 2 k]; change store 0x3f828000 < store 0x3f828001; decide +kernel

private theorem other {i r : Nat} (c n : Nat) (b : Fin 7) (hi : i ≠ r) :
    score (change r c b) i n = score base i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [score, score, ih]; simp [change, hi]

private theorem before (r c n : Nat) (b : Fin 7) (h : n ≤ c) :
    score (change r c b) r n = score base r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : n ≠ c := by omega
    rw [score, score, ih (by omega)]
    simp [change, ne]

theorem swing {r c n : Nat} (hc : 0 < c) (hn : c < n) (b : Fin 7) :
    Shift r (score base r n) (score (change r c b) r n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [score, score]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with h|h
    · subst n
      rw [before _ _ _ _ (Nat.le_refl _)]
      have eq : change r c b r c = altered r c b := by simp [change]
      rw [eq]
      have t := (perturb r c hc b).2
      unfold Shift at t ⊢
      by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte] at t ⊢ <;> omega
    · have eq : change r c b r n = base r n := by simp [change, Nat.ne_of_gt h]
      rw [eq]
      have t := ih h
      unfold Shift at t ⊢
      by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte] at t ⊢ <;> omega

def Optimal (rows width : Nat) (w : Matrix) (a : Nat) :=
  a < rows ∧ ∀ i < rows, score w i width ≤ score w a width

/-- The exact winner on the ordinary input ceases to maximize the
score for any of the individual changes, even if ties are free. -/
theorem different {rows width r c a : Nat} (b : Fin 7) (hr : r < rows)
    (hc : 0 < c) (hc' : c < width) (hw : 3 ≤ width) (hm : 2 ≤ rows)
    (ha : Optimal rows width base a) :
    ¬ Optimal rows width (change r c b) a := by
  have e : a = 0 := by
    apply Classical.byContradiction
    intro h
    have := ha.2 0 (by omega)
    have := lead a width (by omega) hw
    have := gap_positive
    omega
  subst a
  intro bad
  have h := swing (r:=r) hc hc' b
  unfold Shift at h
  by_cases hr' : r = 0
  · subst r
    rw [ite_eq_left rfl] at h
    have t := bad.2 1 (by omega)
    rw [other _ _ _ (by decide)] at t
    have := lead 1 width (by decide) hw
    omega
  · rw [ite_eq_right hr'] at h
    have t := bad.2 r hr
    rw [other _ _ _ (Ne.symm hr')] at t
    have := lead r width (by omega) hw
    omega

/-- A deterministic adaptive query tree. Queries may depend on every
previous answer. The initial tree may depend on every partial sum. -/
inductive Plan (Address Word : Type)
  | done (id : Nat)
  | ask (address : Address) (branch : Word → Plan Address Word)

variable {A W : Type}

def Plan.run (read : A → W) : Plan A W → Nat × List A
  | .done id => (id, [])
  | .ask key branch =>
    let result := run read (branch (read key))
    (result.1, key :: result.2)

theorem Plan.same {read read' : A → W} (p : Plan A W)
    (h : ∀ k ∈ (p.run read).2, read k = read' k) :
    p.run read = p.run read' := by
  induction p with
  | done _ => rfl
  | ask key branch ih =>
    simp only [run, List.mem_cons] at h ⊢
    have eq := h key (Or.inl rfl)
    rw [← eq, ih (read key) (fun k hk => h k (Or.inr hk))]

/-- For convenience even off-matrix probes are allowed. The trace
also includes *all* rows and columns, including the common extension
past the supplied dimensions. These extra observations do not help. -/
def Sound (rows width : Nat) (read : Matrix → A → W) (p : Matrix → Plan A W) :=
  ∀ w : Matrix, (∀ i < rows, ∀ j < width, Valid (w i j)) →
    Optimal rows width w (((p (partialSum w)).run (read w)).1)

theorem required {rows width : Nat} {read : Matrix → A → W} {p : Matrix → Plan A W}
    (s : Sound rows width read p) (hw : 3 ≤ width) (hm : 2 ≤ rows)
    {r c : Nat} (hr : r < rows) (hc : 0 < c) (hc' : c < width) (b : Fin 7)
    (key : A) (otherKeys : ∀ k, k ≠ key → read base k = read (change r c b) k) :
    key ∈ ((p expected).run (read base)).2 := by
  apply Classical.byContradiction
  intro miss
  have same := (p expected).same (read:=read base) (read':=read (change r c b))
    (fun k hk => otherKeys k (fun h => miss (h ▸ hk)))
  have a := s base (fun i _ j _ => (step i j).1)
  have t := s (change r c b) (fun i _ j _ => (changed r c hc b i j).1)
  rw [trace_eq step] at a
  rw [trace_eq (changed r c hc b), ← same] at t
  exact different b hr hc hc' hw hm a t

def wordAt (w : Matrix) (k : Nat × Nat) := w k.1 k.2
def bitAt (w : Matrix) (k : Nat × Nat × Nat) := (w k.1 k.2.1).testBit k.2.2

/-- On this single input every row forces every column after the first,
even if the decision rule need only return *some* exact maximizer. -/
theorem weights {rows width : Nat} {p : Matrix → Plan (Nat × Nat) Nat}
    (s : Sound rows width wordAt p) (hw : 3 ≤ width) (hm : 2 ≤ rows)
    (r : Nat) (hr : r < rows) (c : Nat) (hc : 0 < c) (hc' : c < width) :
    (r,c) ∈ ((p expected).run (wordAt base)).2 := by
  apply required s hw hm hr hc hc' 0
  rintro ⟨i,j⟩ h
  simp only [ne_eq,Prod.mk.injEq] at h
  simp [wordAt,change,h]

theorem bits {rows width : Nat} {p : Matrix → Plan (Nat × Nat × Nat) Bool}
    (s : Sound rows width bitAt p) (hw : 3 ≤ width) (hm : 2 ≤ rows)
    (r : Nat) (hr : r < rows) (c : Nat) (hc : 0 < c) (hc' : c < width) (b : Fin 7) :
    (r,c,bit r c b) ∈ ((p expected).run (bitAt base)).2 := by
  apply required s hw hm hr hc hc' b
  rintro ⟨i,j,k⟩ h
  by_cases eq : i = r ∧ j = c
  · obtain ⟨rfl,rfl⟩ := eq
    have ne : bit i j b ≠ k := by
      intro t
      exact h (by rw [t])
    simp [bitAt,change,altered,ne]
  · simp [bitAt,change,eq]

/-- Reconstruct using only the first observed product and columns
1 through n. The first product is exact throughout this domain. -/
def recover (first : Nat) (row : Nat → Nat) : Nat → Nat
  | 0 => 2^117 * Grid.value 0x800000 first
  | n+1 => recover first row n + term (row (n+1)) (x (n+1))

theorem sufficient (w : Matrix) (i n : Nat) (h : Range (w i 0)) :
    recover (partialSum w i 1) (w i) n = score w i (n+1) := by
  induction n with
  | zero =>
    simp only [recover, partialSum, score, Nat.zero_add]
    exact exact_first h (activation 0)
  | succ n ih => rw [recover,ih]; rfl

end AsIf.Head.Access
