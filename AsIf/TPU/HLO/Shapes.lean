import AsIf.TPU.HLO.Rules

/-!
Loops, searches and lists of the C functions in the shapes that a text gives them.

- A loop of a text has a fixed number of steps for all lanes. A lane that needs fewer steps, or
  whose condition is false, keeps its state in the others.
- A list of known length is its elements. An index that is known only when the text runs is compared
  with each position.
- A table with rows is written as one list, with zeros after the end of a shorter row.
-/

namespace AsIf.TPU.HLO

open AsIf.Math64

/-! ## Loops with a number of steps for each lane -/

theorem loop_guard {σ : Type} {F G : Nat → σ → σ} {n N : Nat} (h : n ≤ N)
    (g : ∀ k s, k < N → G k s = cond (decide (k < n)) (F k s) s) (s : σ) :
    loop F n s = loop G N s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have low : ∀ k, k ≤ n → loop F k s = loop G k s := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [show loop F (k+1) s = F k (loop F k s) from rfl,
        show loop G (k+1) s = G k (loop G k s) from rfl, g k _ (by omega),
        decide_eq_true (by omega), Bool.cond_true, ih (by omega)]
  have high : ∀ k, k ≤ m → loop G (n+k) s = loop G n s := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [show loop G (n+(k+1)) s = G (n+k) (loop G (n+k) s) from rfl, g (n+k) _ (by omega),
        decide_eq_false (by omega), Bool.cond_false, ih (by omega)]
  rw [high m (Nat.le_refl m), low n (Nat.le_refl n)]

/-- A loop with a word as its number of steps. The bound `N` of the text has to be enough. -/
theorem loop_word {σ : Type} {w : Nat} {b : BitVec w} {N : Nat} (h : b.toNat ≤ N) (hN : N ≤ 2^w)
    (F : Nat → σ → σ) (s : σ) : loop F b.toNat s =
      loop (fun k s => cond (BitVec.ult (BitVec.ofNat w k) b) (F k s) s) N s := by
  refine loop_guard h (fun k s hk => ?_) s
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem add_toInt {a : BitVec 32} {k N : Nat} (hk : k < N) (hN : a.toInt + N ≤ 2^31) :
    (a + BitVec.ofNat 32 k).toInt = a.toInt + k := by
  have := BitVec.le_toInt a
  have e : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_add, BitVec.toInt_eq_toNat_bmod (x := BitVec.ofNat 32 k), e, Int.add_bmod_bmod]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `for (int i = a; i < b; i++)`. The bound `N` has to be enough, and `a + k` may not pass the
largest `int` in the steps of the text, also in those that the lane does not need. -/
theorem loop_steps {σ : Type} {a b : BitVec 32} {N : Nat} (h : MathCore.steps a b ≤ N)
    (hN : a.toInt + N ≤ 2^31) (F : Nat → σ → σ) (s : σ) : loop F (MathCore.steps a b) s =
      loop (fun k s => cond (BitVec.slt (a + BitVec.ofNat 32 k) b) (F k s) s) N s := by
  refine loop_guard h (fun k s hk => ?_) s
  rw [BitVec.slt, add_toInt hk hN]
  unfold MathCore.steps
  congr 1
  exact decide_eq_decide.mpr (by omega)

/-- `for (int i = a; i <= b; i++)`, with the same two conditions. -/
theorem loop_stepsTo {σ : Type} {a b : BitVec 32} {N : Nat} (h : MathCore.stepsTo a b ≤ N)
    (hN : a.toInt + N ≤ 2^31) (F : Nat → σ → σ) (s : σ) : loop F (MathCore.stepsTo a b) s =
      loop (fun k s => cond (BitVec.sle (a + BitVec.ofNat 32 k) b) (F k s) s) N s := by
  refine loop_guard h (fun k s hk => ?_) s
  rw [BitVec.sle, add_toInt hk hN]
  unfold MathCore.stepsTo
  congr 1
  exact decide_eq_decide.mpr (by omega)

/-- The second condition is needed: `a + 1` is the least `int` here, so the text takes a step. -/
example : ¬ ∀ (a b : BitVec 32) (N : Nat), MathCore.steps a b ≤ N → N ≤ 2^31 → ∀ s : Nat,
    loop (fun _ s => s + 1) (MathCore.steps a b) s =
      loop (fun k s => cond (BitVec.slt (a + BitVec.ofNat 32 k) b) (s + 1) s) N s :=
  fun e => absurd (e 0x7fffffff#32 0#32 2 (by decide) (by decide) 0) (by decide)

/-! ## Loops with a condition -/

theorem loop_front {σ : Type} (g : σ → σ) (n : Nat) (s : σ) :
    loop (fun _ => g) (n+1) s = loop (fun _ => g) n (g s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show loop (fun _ => g) (n+1+1) s = g (loop (fun _ => g) (n+1) s) from rfl, ih]
    rfl

theorem loop_fixed {σ : Type} {g : σ → σ} {s : σ} (h : g s = s) (n : Nat) :
    loop (fun _ => g) n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop_front, h, ih]

/-- `while (go s) s = f s`: a lane whose condition is false keeps its state. There is a result if
the condition is false after the last step. -/
theorem while_loop {σ : Type} (go : σ → Bool) (f : σ → σ) (n : Nat) (s : σ) :
    MathCore.whileLoop go f n s =
      opt (!go (loop (fun _ s => cond (go s) (f s) s) n s))
        (loop (fun _ s => cond (go s) (f s) s) n s) := by
  induction n generalizing s with
  | zero =>
    unfold MathCore.whileLoop loop opt
    cases go s <;> rfl
  | succ n ih =>
    rw [loop_front, MathCore.whileLoop]
    cases h : go s
    · rw [Bool.cond_false, Bool.cond_false, loop_fixed (by rw [h, Bool.cond_false]), h]
      rfl
    · rw [Bool.cond_true, Bool.cond_true]
      exact ih (f s)

/-! ## Searches -/

theorem search_zero {ρ : Type} (f : Nat → Option ρ) : MathCore.search f 0 = none := rfl

theorem search_one {ρ : Type} {f : Nat → Option ρ} {b : Bool} {v : ρ} (h : f 0 = opt b v) :
    MathCore.search f 1 = opt b v := h

/-- One more entry of a search: the first result counts. -/
theorem search_step {ρ : Type} {f : Nat → Option ρ} {n : Nat} {a b : Bool} {v w : ρ}
    (h : MathCore.search f n = opt a v) (g : f n = opt b w) :
    MathCore.search f (n+1) = opt (a || b) (cond a v w) := by
  rw [MathCore.search, h, g]
  cases a <;> rfl

theorem searchM_zero {σ ρ : Type} (body : σ → Option (Option ρ)) (next : σ → σ) (s : σ) :
    searchM body next 0 s = none := rfl

theorem searchM_step {σ ρ : Type} {body : σ → Option (Option ρ)} {next : σ → σ} {n : Nat} {s : σ}
    {b : Bool} {v : ρ} (h : body s = some (opt b v)) :
    searchM body next (n+1) s = cond b (some v) (searchM body next n (next s)) := by
  rw [searchM, h]
  cases b <;> rfl

theorem searchM_one {σ ρ : Type} {body : σ → Option (Option ρ)} {next : σ → σ} {s : σ}
    {b : Bool} {v : ρ} (h : body s = some (opt b v)) : searchM body next 1 s = opt b v := by
  rw [searchM_step h]
  rfl

theorem searchM_more {σ ρ : Type} {body : σ → Option (Option ρ)} {next : σ → σ} {n : Nat} {s : σ}
    {b c : Bool} {v w : ρ} (h : body s = some (opt b v))
    (r : searchM body next n (next s) = opt c w) :
    searchM body next (n+1) s = opt (cond b true c) (cond b v w) := by
  rw [searchM_step h, r]
  cases b <;> rfl

/-! ## Lists of known length -/

/-- The element of `l` at the position `i`, where the first one is at `k`, and `r` if there is none.
The last position is compared first. -/
def chain {α : Type} {w : Nat} (i : BitVec w) : Nat → List α → α → α
  | _, [], r => r
  | k, x :: l, r => chain i (k+1) l (cond (i == BitVec.ofNat w k) x r)

/-- The list with `x` at the position `i`, where the first one is at `k`. -/
def write {α : Type} {w : Nat} (i : BitVec w) (x : α) : Nat → List α → List α
  | _, [] => []
  | k, y :: l => cond (i == BitVec.ofNat w k) x y :: write i x (k+1) l

theorem beq_position {w k : Nat} (i : BitVec w) (h : k < 2^w) :
    (i == BitVec.ofNat w k) = decide (i.toNat = k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h]

theorem chain_before {α : Type} {w : Nat} {i : BitVec w} {l : List α} :
    ∀ {k : Nat} {r : α}, k + l.length ≤ 2^w → i.toNat < k → chain i k l r = r := by
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons x l ih =>
    intro k r h lt
    rw [List.length_cons] at h
    rw [chain, ih (by omega) (by omega), beq_position i (by omega), decide_eq_false (by omega),
      Bool.cond_false]

theorem chain_get {α : Type} {w : Nat} {i : BitVec w} {l : List α} :
    ∀ {k : Nat} {r : α}, k + l.length ≤ 2^w → k ≤ i.toNat →
      l.getD (i.toNat - k) r = chain i k l r := by
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons x l ih =>
    intro k r h le
    rw [List.length_cons] at h
    rw [chain, beq_position i (by omega)]
    by_cases e : i.toNat = k
    · rw [decide_eq_true e, Bool.cond_true, chain_before (by omega) (by omega), e, Nat.sub_self]
      rfl
    · rw [decide_eq_false e, Bool.cond_false, ← ih (by omega) (by omega),
        show i.toNat - k = i.toNat - (k+1) + 1 by omega]
      rfl

theorem getD_chain {α : Type} {w : Nat} (i : BitVec w) (t : List α) (r : α)
    (h : Nat.ble t.length (2^w) = true) : t.getD i.toNat r = chain i 0 t r :=
  chain_get (by rw [Nat.zero_add]; exact Nat.le_of_ble_eq_true h) (Nat.zero_le _)

/-- An index that is a natural number, as a word that holds it. -/
theorem getD_chain_nat {α : Type} (w : Nat) {i : Nat} (t : List α) (r : α)
    (h : Nat.ble t.length (2^w) = true) (hi : i < 2^w) :
    t.getD i r = chain (BitVec.ofNat w i) 0 t r := by
  rw [← getD_chain _ t r h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem get_chain {n w : Nat} (t : List (BitVec n)) (i : BitVec w)
    (h : Nat.ble t.length (2^w) = true) : Math64.get t i = chain i 0 t 0#n := getD_chain i t _ h

theorem nth_chain {n : Nat} (w : Nat) (t : List (BitVec n)) {i : Nat}
    (h : Nat.ble t.length (2^w) = true) (hi : i < 2^w) :
    Math64.nth t i = chain (BitVec.ofNat w i) 0 t 0#n := getD_chain_nat w t _ h hi

theorem at1_chain (t : List (BitVec 32)) (i : BitVec 32) (h : Nat.ble t.length (2^32) = true) :
    MathCore.at1 t i = chain i 0 t 0#32 := getD_chain i t _ h

theorem at64_chain (t : List (BitVec 64)) (i : BitVec 32) (h : Nat.ble t.length (2^32) = true) :
    MathCore.at64 t i = chain i 0 t 0#64 := getD_chain i t _ h

theorem write_before {α : Type} {w : Nat} {i : BitVec w} {x : α} {l : List α} :
    ∀ {k : Nat}, k + l.length ≤ 2^w → i.toNat < k → write i x k l = l := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons y l ih =>
    intro k h lt
    rw [List.length_cons] at h
    rw [write, ih (by omega) (by omega), beq_position i (by omega), decide_eq_false (by omega),
      Bool.cond_false]

theorem write_set {α : Type} {w : Nat} {i : BitVec w} {x : α} {l : List α} :
    ∀ {k : Nat}, k + l.length ≤ 2^w → k ≤ i.toNat → l.set (i.toNat - k) x = write i x k l := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons y l ih =>
    intro k h le
    rw [List.length_cons] at h
    rw [write, beq_position i (by omega)]
    by_cases e : i.toNat = k
    · rw [decide_eq_true e, Bool.cond_true, write_before (by omega) (by omega), e, Nat.sub_self]
      rfl
    · rw [decide_eq_false e, Bool.cond_false, ← ih (by omega) (by omega),
        show i.toNat - k = i.toNat - (k+1) + 1 by omega]
      rfl

theorem set_write {α : Type} {w : Nat} (t : List α) (i : BitVec w) (x : α)
    (h : Nat.ble t.length (2^w) = true) : Math64.set t i x = write i x 0 t :=
  write_set (by rw [Nat.zero_add]; exact Nat.le_of_ble_eq_true h) (Nat.zero_le _)

theorem setNth_write {α : Type} (w : Nat) (t : List α) {i : Nat} (x : α)
    (h : Nat.ble t.length (2^w) = true) (hi : i < 2^w) :
    Math64.setNth t i x = write (BitVec.ofNat w i) x 0 t := by
  rw [← set_write t _ x h]
  unfold Math64.setNth Math64.set
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem put_write (t : List (BitVec 32)) (i x : BitVec 32) (h : Nat.ble t.length (2^32) = true) :
    MathCore.put t i x = write i x 0 t := set_write t i x h

example (i : BitVec 32) (a b c : BitVec 64) : Math64.get [a, b, c] i =
    cond (i == 2#32) c (cond (i == 1#32) b (cond (i == 0#32) a 0#64)) := get_chain _ i rfl
example (i : BitVec 32) (a b x : BitVec 64) :
    Math64.set [a, b] i x = [cond (i == 0#32) x a, cond (i == 1#32) x b] := set_write _ i x rfl

/-! ## Tables with rows -/

/-- A table with the rows `L`, each with zeros up to `n` numbers, one after another. -/
def flat (n : Nat) (L : List (List Nat)) : List Nat :=
  L.flatMap fun r => r ++ List.replicate (n - r.length) 0

theorem flat_length {n : Nat} {L : List (List Nat)} (h : ∀ r ∈ L, r.length ≤ n) :
    (flat n L).length = L.length * n := by
  induction L with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons r L ih =>
    have hr := h r List.mem_cons_self
    rw [show flat n (r :: L) = (r ++ List.replicate (n - r.length) 0) ++ flat n L from rfl,
      List.length_append, List.length_append, List.length_replicate,
      ih fun r m => h r (List.mem_cons_of_mem _ m), List.length_cons, Nat.add_mul]
    omega

theorem flat_get {n : Nat} {L : List (List Nat)} (h : ∀ r ∈ L, r.length ≤ n) {j : Nat}
    (hj : j < n) : ∀ i, (flat n L).getD (i*n + j) 0 = (L.getD i []).getD j 0 := by
  induction L with
  | nil => intro i; rfl
  | cons r L ih =>
    have hr := h r List.mem_cons_self
    have len : (r ++ List.replicate (n - r.length) 0).length = n := by
      rw [List.length_append, List.length_replicate]; omega
    intro i
    rw [show flat n (r :: L) = (r ++ List.replicate (n - r.length) 0) ++ flat n L from rfl]
    simp only [List.getD_eq_getElem?_getD]
    rcases i with _ | i
    · rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]
      by_cases c : j < r.length
      · rw [List.getElem?_append_left c]
        rfl
      · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
        simp [List.getElem?_eq_none (Nat.not_lt.mp c), show j - r.length < n - r.length by omega]
    · have := ih (fun r m => h r (List.mem_cons_of_mem _ m)) i
      simp only [List.getD_eq_getElem?_getD] at this
      rw [Nat.add_mul, Nat.one_mul, List.getElem?_append_right (by omega), len,
        show i*n + n + j - n = i*n + j by omega, this]
      rfl

theorem map_getD {v : Nat} (r : List Nat) (j : Nat) :
    (r.map (BitVec.ofNat v)).getD j 0#v = BitVec.ofNat v (r.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[j]? <;> rfl

theorem rows_getD {v : Nat} (L : List (List Nat)) (i j : Nat) :
    ((L.map (List.map (BitVec.ofNat v))).getD i []).getD j 0#v =
      BitVec.ofNat v ((L.getD i []).getD j 0) := by
  rw [← map_getD]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

/-- An element of a table with rows, at an index `i` of a row and an index `j` in it. The text reads
the list of all rows at `i*n + j`. -/
theorem cell_flat {v w n : Nat} {E : Free} {T : List (List (BitVec v))} {L : List (List Nat)}
    {l : List Nat} (hT : T = L.map (List.map (BitVec.ofNat v))) (hl : l = flat n L)
    (hn : L.all (fun r => Nat.ble r.length n) = true)
    (hw : (Nat.blt L.length (2^w) && Nat.blt n (2^w) && Nat.ble (L.length * n) (2^w)) = true)
    (i j : BitVec w) : (T.getD i.toNat []).getD j.toNat 0#v =
      cond (BitVec.ult i (BitVec.ofNat w L.length) && BitVec.ult j (BitVec.ofNat w n))
        (element E v l (i * BitVec.ofNat w n + j).toNat) 0#v := by
  subst hT hl
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
  have hn : ∀ r ∈ L, r.length ≤ n := fun r m =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp hn r m)
  rw [rows_getD, BitVec.ult_eq_decide, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw.1.1, Nat.mod_eq_of_lt hw.1.2, ← Bool.decide_and]
  by_cases c : i.toNat < L.length ∧ j.toNat < n
  · have a : i.toNat*n + j.toNat < L.length*n := by
      have := Nat.mul_le_mul_right n (show i.toNat + 1 ≤ L.length from c.1)
      rw [Nat.add_mul] at this
      omega
    have e : (i * BitVec.ofNat w n + j).toNat = i.toNat*n + j.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.1.2,
        Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have inside := element_inside (n := v) (E := E) (l := flat n L) (i := i.toNat*n + j.toNat)
      (m := L.length*n) (c := true) (by rw [flat_length hn]; exact Nat.beq_refl _)
      (decide_eq_true a).symm
    rw [decide_eq_true c, Bool.cond_true, e]
    rw [Bool.cond_true] at inside
    rw [inside]
    unfold tab
    rw [flat_get hn c.2]
  · rw [decide_eq_false c, Bool.cond_false]
    by_cases d : i.toNat < L.length
    · have m : L.getD i.toNat [] ∈ L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d]
        exact List.getElem_mem d
      have := hn _ m
      rw [List.getD_eq_getElem?_getD (l := L.getD i.toNat []), List.getElem?_eq_none (by omega)]
      rfl
    · rw [List.getD_eq_getElem?_getD (l := L), List.getElem?_eq_none (Nat.not_lt.mp d)]
      rfl

/-- The same with a known index in the row: the text has a table of that column. -/
theorem column_tab {v w : Nat} {T : List (List (BitVec v))} {L : List (List Nat)} {l : List Nat}
    (hT : T = L.map (List.map (BitVec.ofNat v))) (j : Nat) (hl : l = L.map (·.getD j 0))
    (i : BitVec w) : (T.getD i.toNat []).getD j 0#v = tab v l i.toNat := by
  subst hT hl
  rw [rows_getD]
  unfold tab
  congr 1
  rw [List.getD_eq_getElem?_getD (l := L), List.getD_eq_getElem?_getD (l := L.map _),
    List.getElem?_map]
  cases L[i.toNat]? <;> rfl

end AsIf.TPU.HLO
