import AsIf.Float.Format

/-!
The ranking metrics of scikit-learn on blocks of rows, as in `benchmarks/sklearn_ranking/ranking.patch`. Each function
follows the Python code line by line: the old loops of release 1.10.0, `rankdata` of SciPy 1.18, `np.unique` of NumPy 2.5
and `gen_batches`. Arithmetic is a set of arbitrary functions, so the results hold for rounded numbers.

* `rankRows_eq`, `rankdataMax_eq`: one sort for each row of a block gives the rank `"max"` of SciPy, the number of scores
  that are at most the label's, for all ties and for every order that sorts.
* `relevantOf_eq`, `countRelevant_eq`: the relevant labels taken from the CSR arrays of a block, and how many of them have at
  most the rank of a label.
* `precision_blocks`: every row gets the average precision of the old loop, also labels stored twice or in any order.
  Scores are not NaN, which scikit-learn refuses.
* `loss_blocks`, `oldLoss_pairs`: the ranking loss counts the pairs in the wrong order.
* `dcg_blocks`: the gains of equal scores are added in the order of the labels, and the groups are the same and in the
  same order. NaNs are ties, as in `np.unique`. The arithmetic must have `x / 1 = x` and `d - 0 = d` for the first
  discount `d`.
* `genBatches_cover`, `genBatches_small`: blocks of any size, with the rest at the end, keep the rows and their order.
* `quotient_once`: a fact about rounding in half precision, where the patch divides in one step more than `np.mean`.
* `first_rank_differs`, `by_place_differs`, `order_differs`: wrong variants give other results.

The old and the new code may leave ties in different orders: `rankdataMax_eq`, `oldLoss_order` and `oldGains_order` say that
the results depend on the scores alone.

Not covered: that `np.argsort` sorts. How NumPy adds up numbers: `total` stands for `np.sum` of a row and for
`np.add.reduceat` of the row with a zero in front. That they agree is an assumption, and it can fail for rows longer than
NumPy's buffer, which keep the old loop. The type of SciPy's rank, which half precision holds up to 2047 only. Conversions between types, and rounding in the average of a row, but for `quotient_once`. Integer overflow and the
negation of the scores. The choice between the loop and the blocks, warnings, weights, the last average, and speed.
-/

namespace AsIf.Optimizations.BlockRanking

open List

variable {α β : Type _}

/-- The order in which NumPy sorts scores: a total preorder, with every NaN on top. -/
structure Order (α : Type _) where
  le : α → α → Bool
  nan : α → Bool
  total : ∀ a b, le a b = true ∨ le b a = true
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  nan_top : ∀ a b, nan b = true → le a b = true
  nan_up : ∀ a b, nan a = true → le a b = true → nan b = true

/-- NumPy's `==`: false if one side is NaN. -/
def Order.eq (o : Order α) (a b : α) : Bool := !o.nan a && !o.nan b && o.le a b && o.le b a

/-- An order by a number, where `none` is NaN. -/
def Order.of (rank : α → Option Nat) : Order α where
  le a b := match rank a, rank b with
    | _, none => true
    | none, some _ => false
    | some i, some j => decide (i ≤ j)
  nan a := (rank a).isNone
  total a b := by cases rank a <;> cases rank b <;> simp; omega
  trans a b c := by cases rank a <;> cases rank b <;> cases rank c <;> simp; omega
  nan_top a b := by cases rank a <;> cases rank b <;> simp
  nan_up a b := by cases rank a <;> cases rank b <;> simp

/-- The words of any binary format: both zeros are equal, and every NaN is last. -/
def Order.float (f : Format) : Order Nat := Order.of f.rank

/-! NumPy's array functions. An array is a function of the index below its size. -/

/-- `np.flatnonzero` of an array of `N` flags. -/
def flatnonzero (N : Nat) (f : Nat → Bool) : List Nat := (range N).filter f

/-- `np.diff(x, prepend=p)` for increasing `x`. -/
def gaps (p : Int) : List Nat → List Nat
  | [] => []
  | x :: t => (x - p).toNat :: gaps x t

/-- `np.repeat(v, c)`. -/
def repeats (v : List β) (c : List Nat) : List β := (v.zip c).flatMap fun p => replicate p.2 p.1

/-- `r[at] = v`: `np.put_along_axis` in one row. -/
def put (r : Nat → β) (at_ : List Nat) (v : List β) : Nat → β :=
  (at_.zip v).foldl (fun r p i => if i = p.1 then p.2 else r i) r

/-! The next flag that is set. -/

/-- The first position from `p` on whose flag is set, or `N`. -/
def nxt (f : Nat → Bool) (N p : Nat) : Nat :=
  if h : p < N ∧ f p = false then nxt f N (p+1) else p
termination_by N - p
decreasing_by omega

theorem nxt_set {f : Nat → Bool} {N p : Nat} (h : f p = true) : nxt f N p = p := by
  rw [nxt]; simp [h]

theorem nxt_skip {f : Nat → Bool} {N p : Nat} (hp : p < N) (h : f p = false) :
    nxt f N p = nxt f N (p+1) := by
  rw [nxt]; simp [h, hp]

theorem nxt_eq {f : Nat → Bool} {N q : Nat} (hq : f q = true) (hN : q < N) :
    ∀ {p}, p ≤ q → (∀ t, p ≤ t → t < q → f t = false) → nxt f N p = q := by
  intro p
  induction h : q - p generalizing p with
  | zero => intro hp _; have : p = q := by omega
            subst this; exact nxt_set hq
  | succ d ih =>
    intro hp skip
    rw [nxt_skip (by omega) (skip p (Nat.le_refl _) (by omega))]
    exact ih (by omega) (by omega) fun t h1 h2 => skip t (by omega) h2

theorem repeats_cons (v : β) (c : Nat) (vs : List β) (cs : List Nat) :
    repeats (v :: vs) (c :: cs) = replicate c v ++ repeats vs cs := rfl

theorem repeat_flags {f : Nat → Bool} {g : Nat → β} {N : Nat} :
    ∀ (len i q : Nat), i + len = N → q ≤ i → (len = 0 → q = i) → (0 < len → f (N-1) = true) →
      repeats (((range' i len).filter f).map g) (gaps ((q : Int) - 1) ((range' i len).filter f))
        = replicate (i - q) (g (nxt f N i)) ++ (range' i len).map fun p => g (nxt f N p) := by
  intro len
  induction len with
  | zero => intro i q _ _ h0 _; simp [h0 rfl, repeats, gaps]
  | succ len ih =>
    intro i q hN hq _ last
    have hi : i < N := by omega
    rw [range'_succ]
    cases hf : f i with
    | true =>
      rw [filter_cons_of_pos hf, map_cons, gaps, repeats_cons]
      have := ih (i+1) (i+1) (by omega) (Nat.le_refl _) (fun _ => rfl) (fun _ => last (by omega))
      rw [show (((i+1 : Nat) : Int) - 1) = (i : Int) by omega] at this
      rw [this, map_cons, nxt_set hf, show ((i : Int) - ((q : Int) - 1)).toNat = (i - q) + 1 by omega,
        replicate_succ']
      simp
    | false =>
      have hl : 0 < len := by
        rcases Nat.eq_zero_or_pos len with h | h
        · have := last (by omega)
          rw [show N - 1 = i by omega, hf] at this; contradiction
        · exact h
      rw [filter_cons_of_neg (by simp [hf])]
      rw [ih (i+1) q (by omega) (by omega) (by omega) (fun _ => last (by omega)), map_cons,
        nxt_skip hi hf, show i + 1 - q = (i - q) + 1 by omega, replicate_succ']
      simp

/-- Repeating each set position over the gap in front of it gives every position the next set one. -/
theorem repeats_nxt {f : Nat → Bool} (g : Nat → β) {N : Nat} (last : 0 < N → f (N-1) = true) :
    repeats ((flatnonzero N f).map g) (gaps (-1) (flatnonzero N f))
      = (range N).map fun p => g (nxt f N p) := by
  have := repeat_flags (g := g) N 0 0 (Nat.zero_add N) (Nat.le_refl _) (fun _ => rfl) last
  simpa [flatnonzero, range_eq_range'] using this

/-! One row. -/

theorem foldl_put (l : List Nat) (g : Nat → β) (r : Nat → β) (j : Nat) :
    put r l (l.map g) j = if j ∈ l then g j else r j := by
  unfold put
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    simp only [map_cons, zip_cons_cons, foldl_cons, ih, mem_cons]
    by_cases h : j ∈ l <;> by_cases h' : j = a <;> simp [h, h']

/-- A predicate that holds below each place where it holds is a bound. -/
theorem threshold {P : Nat → Bool} {n : Nat}
    (down : ∀ a b, a ≤ b → b < n → P b = true → P a = true) :
    ∀ t, t < n → (P t = true ↔ t < (range n).countP P) := by
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    have ih := ih fun a b h1 h2 => down a b h1 (by omega)
    intro t ht
    rw [range_succ, countP_append]
    have le : (range n).countP P ≤ n := by simpa using countP_le_length (p := P) (l := range n)
    cases h : P n with
    | true =>
      have all : (range n).countP P = n := by
        have := (countP_eq_length (p := P) (l := range n)).2
          (fun a m => down a n (by have := mem_range.1 m; omega) (by omega) h)
        simpa using this
      have : P t = true := down t n (by omega) (by omega) h
      simp [this, h, all]; omega
    | false =>
      simp only [countP_cons, countP_nil, h]
      rcases Nat.lt_or_ge t n with h' | h'
      · simpa using ih t h'
      · have : t = n := by omega
        subst this
        simp [h]; omega

/-- A row of scores, negated where the code negates them, and what `np.argsort` gave for it: any
order of the labels that sorts the scores. -/
structure Row (o : Order α) (n : Nat) where
  score : Nat → α
  order : List Nat
  perm : order.Perm (range n)
  sorted : (order.map score).Pairwise fun a b => o.le a b = true

variable {o : Order α} {n : Nat}

/-- `np.take_along_axis(y_score, order, axis=1)`. -/
def Row.at (r : Row o n) (i : Nat) : α := r.score (r.order.getD i 0)

/-- `is_last` in `_rank_rows`: all true, then `(score != following) & (score == score)` for all
places but the last. -/
def Row.isLast (r : Row o n) (i : Nat) : Bool :=
  if i + 1 < n then !o.eq (r.at i) (r.at (i+1)) && o.eq (r.at i) (r.at i) else true

/-- The number of scores that are at most `x`. -/
def Row.upTo (r : Row o n) (x : α) : Nat := (range n).countP fun j => o.le (r.score j) x

/-- The rank `"max"` of a label. -/
def Row.rank (r : Row o n) (j : Nat) : Nat := r.upTo (r.score j)

theorem Order.refl (o : Order α) (a : α) : o.le a a = true := (o.total a a).elim id id

theorem Row.length_order (r : Row o n) : r.order.length = n := by
  simpa using r.perm.length_eq

theorem Row.map_order (r : Row o n) : (range n).map (fun i => r.order.getD i 0) = r.order := by
  apply ext_getElem
  · simp [r.length_order]
  · intro i h1 h2; simp [h2]

theorem Row.order_lt (r : Row o n) {i : Nat} (h : i < n) : r.order.getD i 0 < n := by
  have hl : i < r.order.length := by rw [r.length_order]; exact h
  have : r.order[i] ∈ range n := r.perm.subset (getElem_mem hl)
  simpa [hl] using this

theorem Row.mono (r : Row o n) {a b : Nat} (hab : a ≤ b) (hb : b < n) :
    o.le (r.at a) (r.at b) = true := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · subst h; exact o.refl _
  · have la : a < r.order.length := by rw [r.length_order]; omega
    have lb : b < r.order.length := by rw [r.length_order]; omega
    have := pairwise_iff_getElem.1 r.sorted a b (by simpa using la) (by simpa using lb) h
    simpa [Row.at, la, lb] using this

theorem Row.count_at (r : Row o n) (P : α → Bool) :
    (range n).countP (fun t => P (r.at t)) = (range n).countP fun j => P (r.score j) := by
  rw [← r.perm.countP_eq fun j => P (r.score j), ← congrArg (countP fun j => P (r.score j)) r.map_order,
    countP_map]
  rfl

/-- In sorted order the scores up to `x` come first. -/
theorem Row.at_le_iff (r : Row o n) (x : α) {t : Nat} (ht : t < n) :
    o.le (r.at t) x = true ↔ t < r.upTo x := by
  rw [Row.upTo, ← r.count_at (fun a => o.le a x)]
  exact threshold (P := fun t => o.le (r.at t) x)
    (fun a b h1 h2 h3 => o.trans _ _ _ (r.mono h1 h2) h3) t ht

theorem Row.upTo_le (r : Row o n) (x : α) : r.upTo x ≤ n := by
  simpa [Row.upTo] using countP_le_length (p := fun j => o.le (r.score j) x) (l := range n)

/-- For neighbours in sorted order the test of `is_last` says that the next score is larger. NaNs
are equal to each other here. -/
theorem Order.last_iff (o : Order α) {a b : α} (h : o.le a b = true) :
    (!o.eq a b && o.eq a a) = !o.le b a := by
  have up := o.nan_up a b
  have up' := o.nan_up b a
  have top := o.nan_top b a
  have same := o.refl a
  unfold Order.eq
  cases ha : o.nan a <;> cases hb : o.nan b <;> cases hba : o.le b a <;> simp_all

theorem Row.isLast_eq (r : Row o n) {i : Nat} (h : i + 1 < n) :
    r.isLast i = !o.le (r.at (i+1)) (r.at i) := by
  rw [Row.isLast, ite_eq_left h, o.last_iff (r.mono (by omega) h)]

/-- From place `i` on, the first set flag is that of the last score equal to `at i`. -/
theorem Row.flags (r : Row o n) {i : Nat} (hi : i < n) :
    i + 1 ≤ r.upTo (r.at i) ∧ r.isLast (r.upTo (r.at i) - 1) = true ∧
      ∀ t, i ≤ t → t < r.upTo (r.at i) - 1 → r.isLast t = false := by
  have h1 : i < r.upTo (r.at i) := (r.at_le_iff _ hi).1 (o.refl _)
  have h2 := r.upTo_le (r.at i)
  refine ⟨h1, ?_, fun t ht hc => ?_⟩
  · generalize hc : r.upTo (r.at i) = c at *
    by_cases hn : c - 1 + 1 < n
    · rw [r.isLast_eq hn]
      cases hle : o.le (r.at (c-1+1)) (r.at (c-1)) with
      | false => rfl
      | true =>
        have low : o.le (r.at (c-1)) (r.at i) = true := (r.at_le_iff _ (by omega)).2 (by omega)
        have := (r.at_le_iff (r.at i) hn).1 (o.trans _ _ _ hle low)
        omega
    · rw [Row.isLast, ite_eq_right hn]
  · rw [r.isLast_eq (by omega)]
    have low : o.le (r.at (t+1)) (r.at i) = true := (r.at_le_iff _ (by omega)).2 (by omega)
    have := o.trans _ _ _ low (r.mono ht (by omega))
    simp [this]

/-! `_rank_rows`: one sort for a block of rows. -/

/-- `_rank_rows`. The places of a block are numbered row by row, and `reshape` moves nothing. -/
def rankRows (rows : List (Row o n)) (junk : Nat → Nat) : List (Nat → Nat) :=
  let is_last p := (rows[p / n]?.map fun r => r.isLast (p % n)).getD true
  let last := flatnonzero (rows.length * n) is_last
  let ranks := repeats (last.map fun p => p % n + 1) (gaps (-1) last)
  rows.zipIdx.map fun (r, k) => put junk r.order ((ranks.drop (k * n)).take n)

theorem place {n k i : Nat} (hi : i < n) : (k * n + i) / n = k ∧ (k * n + i) % n = i := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi]; rfl
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem place_lt {n K k i : Nat} (hk : k < K) (hi : i < n) : k * n + i < K * n := by
  have := Nat.mul_le_mul_right n (show k + 1 ≤ K from hk)
  rw [Nat.succ_mul] at this
  omega

theorem rankRows_eq (rows : List (Row o n)) (junk : Nat → Nat) :
    rankRows rows junk = rows.map fun r j => if j < n then r.rank j else junk j := by
  unfold rankRows
  simp only
  generalize hf : (fun p => (rows[p / n]?.map fun r => r.isLast (p % n)).getD true) = f
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    apply ext_getElem (by simp)
    intro k h1 h2
    simp [put]
  rw [repeats_nxt (f := f) (fun p => p % n + 1) (N := rows.length * n)]
  · apply ext_getElem (by simp)
    intro k h1 h2
    have hk : k < rows.length := by simpa using h2
    simp only [getElem_map, getElem_zipIdx, Nat.zero_add]
    generalize hr : rows[k] = r
    have seg : (((range (rows.length * n)).map fun p => nxt f (rows.length * n) p % n + 1).drop
        (k * n)).take n = r.order.map r.rank := by
      rw [← r.map_order, map_map]
      have len := place_lt hk (show n - 1 < n by omega)
      apply ext_getElem
      · simp; omega
      · intro i h3 h4
        have hi : i < n := by simpa using h4
        obtain ⟨c1, c2, c3⟩ := r.flags hi
        have c4 := r.upTo_le (r.at i)
        have at_ : ∀ t, t < n → f (k * n + t) = r.isLast t := by
          intro t ht
          rw [← hf]; simp only [(place ht).1, (place ht).2]
          simp [hk, hr]
        have : nxt f (rows.length * n) (k * n + i) = k * n + (r.upTo (r.at i) - 1) := by
          apply nxt_eq
          · rw [at_ _ (by omega)]; exact c2
          · exact place_lt hk (by omega)
          · omega
          · intro t h5 h6
            have := at_ (t - k * n) (by omega)
            rw [show k * n + (t - k * n) = t by omega] at this
            rw [this]; exact c3 _ (by omega) (by omega)
        simp only [getElem_take, getElem_drop, getElem_map, getElem_range, this, Function.comp]
        rw [(place (by omega)).2]
        show _ = r.upTo (r.at i)
        omega
    rw [seg]
    funext j
    rw [foldl_put]
    have : j ∈ r.order ↔ j < n := by rw [r.perm.mem_iff, mem_range]
    simp [this]
  · intro hN
    rw [← hf]
    have hK : 0 < rows.length := Nat.pos_of_mul_pos_right hN
    have e : rows.length * n - 1 = (rows.length - 1) * n + (n - 1) := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right n (show 1 ≤ rows.length from hK)
      omega
    simp only [e, (place (show n - 1 < n by omega)).1, (place (show n - 1 < n by omega)).2]
    rw [getElem?_eq_getElem (by omega)]
    simp [Row.isLast, show n - 1 + 1 = n by omega]

/-! SciPy's rank of one row. -/

/-- The flags of the first of each group of equal scores, from those of the last. -/
theorem starts {f g : Nat → Bool} (h0 : f 0 = true) (hs : ∀ t, t + 1 < n → f (t+1) = g t)
    (hl : 0 < n → g (n-1) = true) (hn : 0 < n) :
    flatnonzero n f ++ [n] = 0 :: (flatnonzero n g).map (· + 1) := by
  let f' t := if t < n then f t else true
  have a : flatnonzero n f ++ [n] = (range (n+1)).filter f' := by
    rw [range_succ, filter_append]
    congr 1
    · exact filter_congr fun t m => by simp [f', mem_range.1 m]
    · simp [f']
  rw [a, range_succ_eq_map, filter_cons_of_pos (by simp [f', hn, h0]), filter_map, flatnonzero]
  congr 2
  refine filter_congr fun t m => ?_
  have ht := mem_range.1 m
  by_cases h : t + 1 < n
  · simp [f', h, hs t h]
  · have : t = n - 1 := by omega
    subst this
    simp [f', show ¬ (n - 1 + 1 < n) from h, hl hn]

/-- `np.diff(x, append=n)`. -/
def widths (n : Nat) (x : List Nat) : List Nat := zipWith (· - ·) (x.tail ++ [n]) x

theorem gaps_succ (l : List Nat) (p : Int) : gaps (p+1) (l.map (· + 1)) = gaps p l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have := ih (a : Int)
    simp only [map_cons, gaps, Int.natCast_add, Int.natCast_one, this]
    congr 1; omega

theorem widths_eq {x y : List Nat} (h : x ++ [n] = 0 :: y) : widths n x = gaps 0 y := by
  have key : ∀ (x y : List Nat) (a : Nat), x ++ [n] = a :: y → widths n x = gaps a y := by
    intro x
    induction x with
    | nil => intro y a h; simp at h; simp [h.2, widths, gaps]
    | cons b x ih =>
      intro y a h
      simp only [cons_append, cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases x with
      | nil => simp [widths, gaps]
      | cons c x =>
        have := ih (x ++ [n]) c rfl
        simp only [widths, tail_cons, cons_append, zipWith_cons_cons, gaps] at this ⊢
        rw [this]; congr 1; omega
  exact key x y 0 h

theorem starts_widths {x g : List Nat} (h : x ++ [n] = 0 :: g.map (· + 1))
    (inc : (x ++ [n]).Pairwise (· < ·)) :
    zipWith (fun i c => i + 1 + c - 1) x (widths n x) = g.map (· + 1) ∧
      widths n x = gaps (-1) g := by
  constructor
  · have key : ∀ (x y : List Nat) (a : Nat), x ++ [n] = a :: y → (x ++ [n]).Pairwise (· < ·) →
        zipWith (fun i c => i + 1 + c - 1) x (widths n x) = y := by
      intro x
      induction x with
      | nil => intro y a h _; simp at h; simp [h.2, widths]
      | cons b x ih =>
        intro y a h inc
        simp only [cons_append, cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [cons_append, pairwise_cons] at inc
        cases x with
        | nil => have := inc.1 n (by simp); simp [widths]; omega
        | cons c x =>
          have := ih (x ++ [n]) c rfl inc.2
          have lt := inc.1 c (by simp)
          simp only [widths, tail_cons, cons_append, zipWith_cons_cons] at this ⊢
          rw [this]; congr 1; omega
    exact key x _ 0 h inc
  · rw [widths_eq h]; exact gaps_succ g (-1)

/-- `rankdata(x, "max")` of SciPy 1.18 for one row without NaN, before the ranks get their type:
`i` marks the first of each group, `ranks = ordinal_ranks[i] + counts - 1`. -/
def rankdataMax (r : Row o n) (junk : Nat → Nat) : Nat → Nat :=
  let i t := if t = 0 then true else !o.eq (r.at (t-1)) (r.at t)
  let indices := flatnonzero n i
  let counts := widths n indices
  let ranks := zipWith (fun i c => i + 1 + c - 1) indices counts
  put junk r.order (repeats ranks counts)

theorem nxt_row (r : Row o n) {i : Nat} (hi : i < n) :
    nxt r.isLast n i + 1 = r.upTo (r.at i) := by
  obtain ⟨c1, c2, c3⟩ := r.flags hi
  have c4 := r.upTo_le (r.at i)
  rw [nxt_eq c2 (by omega) (by omega) c3]
  omega

theorem Row.isLast_end (r : Row o n) (hn : 0 < n) : r.isLast (n-1) = true := by
  simp [Row.isLast, show n - 1 + 1 = n by omega]

theorem sorted_nonzero (n : Nat) (f : Nat → Bool) : (flatnonzero n f ++ [n]).Pairwise (· < ·) := by
  refine pairwise_append.2 ⟨pairwise_lt_range.filter _, by simp, ?_⟩
  intro a ha b hb
  have := mem_range.1 (mem_filter.1 ha).1
  simp at hb; omega

/-- SciPy's rank is the number of scores that are at most the label's. -/
theorem rankdataMax_eq (r : Row o n) (junk : Nat → Nat) (no_nan : ∀ j, j < n → o.nan (r.score j) = false) :
    rankdataMax r junk = fun j => if j < n then r.rank j else junk j := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : r.order = [] := by simpa using r.perm
    simp [rankdataMax, this, put]
  have nan : ∀ t, t < n → o.nan (r.at t) = false := fun t h => no_nan _ (r.order_lt h)
  unfold rankdataMax
  simp only
  generalize hf : (fun t => if t = 0 then true else !o.eq (r.at (t-1)) (r.at t)) = f
  have h := starts (n := n) (f := f) (g := r.isLast) (by simp [← hf]) (by
    intro t ht
    rw [r.isLast_eq ht, ← hf]
    simp [Order.eq, nan t (by omega), nan (t+1) ht, r.mono (Nat.le_succ t) ht]) r.isLast_end hn
  obtain ⟨h1, h2⟩ := starts_widths h (sorted_nonzero n f)
  rw [h1, h2, repeats_nxt (fun p => p + 1) r.isLast_end]
  have : (range n).map (fun p => nxt r.isLast n p + 1) = r.order.map r.rank := by
    conv => rhs; rw [← r.map_order]
    rw [map_map]
    exact map_congr_left fun i m => nxt_row r (mem_range.1 m)
  rw [this]
  funext j
  rw [foldl_put]
  have : j ∈ r.order ↔ j < n := by rw [r.perm.mem_iff, mem_range]
  simp [this]

/-! The relevant labels of a block, and how many of them have at most a rank. -/

/-- Row `k` of the block with each of its values: `(k, e)`. -/
def pairsFrom {γ : Type _} (k : Nat) : List (List γ) → List (Nat × γ)
  | [] => []
  | c :: cs => c.map (fun e => (k, e)) ++ pairsFrom (k+1) cs

abbrev pairs {γ : Type _} (cs : List (List γ)) : List (Nat × γ) := pairsFrom 0 cs

/-- `np.cumsum`. -/
def cumsum (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: t => (a + x) :: cumsum (a + x) t

/-- The start of `_count_relevant`: the row and the column of each relevant label, from the CSR
arrays. A start can be negative before the place is added. -/
def relevantOf (indptr indices : Nat → Nat) (rows : List Nat) : List (Nat × Nat) :=
  let size := rows.map fun r => indptr (r+1) - indptr r
  let row := repeats (range rows.length) size
  let start := zipWith (fun (r : Int) (s : Int) => r + s)
    (zipWith (fun r (c : Nat) => ((indptr r : Nat) : Int) - (c : Int)) rows (cumsum 0 size)) (size.map Int.ofNat)
  row.zip (zipWith (fun (i : Nat) (s : Int) => indices ((i : Int) + s).toNat) (range row.length)
    (repeats start size))

/-- `y_true.indices[start:stop]`, as the old loop takes it. -/
def slice (indptr indices : Nat → Nat) (r : Nat) : List Nat :=
  (range (indptr (r+1) - indptr r)).map fun t => indices (indptr r + t)

theorem repeats_length (v : List β) (c : List Nat) (h : v.length = c.length) :
    (repeats v c).length = c.sum := by
  induction c generalizing v with
  | nil => cases v <;> simp_all [repeats]
  | cons a c ih =>
    cases v with
    | nil => simp at h
    | cons b v => rw [repeats_cons, length_append, length_replicate, ih v (by simpa using h), sum_cons]

theorem relevantOf_eq (indptr indices : Nat → Nat) (rows : List Nat) :
    relevantOf indptr indices rows = pairs (rows.map (slice indptr indices)) := by
  have key : ∀ (rows : List Nat) (k a : Nat),
      let size := rows.map fun r => indptr (r+1) - indptr r
      let start := zipWith (fun (r : Int) (s : Int) => r + s)
        (zipWith (fun r (c : Nat) => ((indptr r : Nat) : Int) - (c : Int)) rows (cumsum a size)) (size.map Int.ofNat)
      (repeats (range' k rows.length) size).zip
        (zipWith (fun (i : Nat) (s : Int) => indices ((i : Int) + s).toNat) (range' a size.sum)
          (repeats start size)) = pairsFrom k (rows.map (slice indptr indices)) := by
    intro rows
    induction rows with
    | nil => intro k a; simp [repeats, pairsFrom]
    | cons r rows ih =>
      intro k a
      have ih := ih (k+1) (a + (indptr (r+1) - indptr r))
      simp only [map_cons, length_cons, range'_succ, cumsum, zipWith_cons_cons, repeats_cons, sum_cons,
        pairsFrom] at ih ⊢
      generalize hd : indptr (r+1) - indptr r = d at ih ⊢
      rw [← range'_append_1, zipWith_append (by simp), zip_append (by simp), ih]
      congr 1
      apply ext_getElem
      · simp [slice, hd]
      · intro i h1 h2
        simp only [getElem_zip, getElem_replicate, getElem_zipWith, getElem_range', getElem_map, slice,
          getElem_range]
        congr 2
        simp only [Int.ofNat_eq_natCast]; omega
  have := key rows 0 0
  simp only at this
  simp only [relevantOf, pairs, range_eq_range']
  rw [← this, repeats_length _ _ (by simp)]

theorem filter_pairs {γ : Type _} (Q : Nat → γ → Bool) (k : Nat) :
    ∀ (cs : List (List γ)) (k0 : Nat),
      (∀ i c, cs[i]? = some c → k0 + i ≠ k → ∀ e ∈ c, Q (k0 + i) e = false) →
      (pairsFrom k0 cs).filter (fun p => Q p.1 p.2)
        = if k0 ≤ k then (((cs[k - k0]?).getD []).filter (Q k)).map fun e => (k, e) else [] := by
  intro cs
  induction cs with
  | nil => intro k0 _; simp [pairsFrom]
  | cons c cs ih =>
    intro k0 other
    have ih := ih (k0+1) fun i d hd hi e he => by
      have := other (i+1) d (by simpa using hd) (by omega) e he
      rwa [show k0 + (i+1) = k0 + 1 + i by omega] at this
    rw [pairsFrom, filter_append, ih, filter_map]
    rcases Nat.lt_trichotomy k0 k with h | h | h
    · have none : c.filter ((fun p : Nat × γ => Q p.1 p.2) ∘ fun e => (k0, e)) = [] := by
        rw [filter_eq_nil_iff]
        intro e he
        have := other 0 c (by simp) (by omega) e he
        simp at this; simp [this]
      rw [none, show k - k0 = (k - (k0+1)) + 1 by omega]
      simp [show k0 ≤ k by omega, show k0 + 1 ≤ k by omega]
    · subst h
      simp [show ¬ (k0 + 1 ≤ k0) by omega]; rfl
    · have none : c.filter ((fun p : Nat × γ => Q p.1 p.2) ∘ fun e => (k0, e)) = [] := by
        rw [filter_eq_nil_iff]
        intro e he
        have := other 0 c (by simp) (by omega) e he
        simp at this; simp [this]
      simp [none, show ¬ (k0 + 1 ≤ k) by omega, show ¬ (k0 ≤ k) by omega]

/-- `_count_relevant`. `rank` holds a function for each row, `relevant` the row and the column of
each relevant label. The result has a row and a column, like `counts.ravel()[position]`. -/
def countRelevant (n : Nat) (rank : List (Nat → Nat)) (relevant : List (Nat × Nat)) : Nat → Nat → Nat :=
  let position k j := (rank.getD k fun _ => 0) j + k * n - 1
  let hits := relevant.map fun p => position p.1 p.2
  let counts v := hits.count v
  let counts := fun k t => ((range (t+1)).map fun v => counts (k * n + v)).sum
  fun k j => counts (position k j / n) (position k j % n)

theorem sum_count (hits : List Nat) (b m : Nat) :
    ((range m).map fun v => hits.count (b + v)).sum
      = hits.countP fun h => decide (b ≤ h ∧ h < b + m) := by
  have step : ∀ m, hits.countP (fun h => decide (b ≤ h ∧ h < b + (m+1)))
      = hits.countP (fun h => decide (b ≤ h ∧ h < b + m)) + hits.count (b + m) := by
    intro m
    induction hits with
    | nil => rfl
    | cons h t ih =>
      simp only [countP_cons, count_cons, ih, decide_eq_true_eq, beq_iff_eq]
      split <;> split <;> split <;> omega
  induction m with
  | zero => symm; simp
  | succ m ih => rw [range_succ, map_append, sum_append, ih, step]; simp

/-- The number for row `k` and label `j` is that of the relevant labels in row `k` whose rank is at
most the rank of `j`. No other row is counted, and a label that is stored twice counts twice. -/
theorem countRelevant_eq {rank : List (Nat → Nat)} {cols : List (List Nat)}
    (inside : ∀ (k : Nat) c, cols[k]? = some c → ∀ e ∈ c,
      1 ≤ (rank.getD k fun _ => 0) e ∧ (rank.getD k fun _ => 0) e ≤ n)
    {k j : Nat} {c : List Nat} (hk : cols[k]? = some c)
    (hj : 1 ≤ (rank.getD k fun _ => 0) j ∧ (rank.getD k fun _ => 0) j ≤ n) :
    countRelevant n rank (pairs cols) k j
      = c.countP fun e => decide ((rank.getD k fun _ => 0) e ≤ (rank.getD k fun _ => 0) j) := by
  unfold countRelevant
  simp only
  have pos : (rank.getD k fun _ => 0) j + k * n - 1 = k * n + ((rank.getD k fun _ => 0) j - 1) := by
    omega
  rw [pos, (place (by omega)).1, (place (by omega)).2, sum_count, countP_map, countP_eq_length_filter]
  have := filter_pairs (fun k' e => decide (k * n ≤ (rank.getD k' fun _ => 0) e + k' * n - 1 ∧
    (rank.getD k' fun _ => 0) e + k' * n - 1 < k * n + ((rank.getD k fun _ => 0) j - 1 + 1))) k cols 0 (by
      intro i d hd hi e he
      have := inside i d hd e he
      simp only [Nat.zero_add] at hi ⊢
      rw [decide_eq_false_iff_not]
      rcases Nat.lt_or_gt_of_ne hi with h | h
      · have := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at this; omega)
  simp only [Function.comp_def]
  rw [this]
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, hk, Option.getD_some, length_map,
    ← countP_eq_length_filter]
  refine countP_congr fun e he => ?_
  have := inside k c hk e he
  simp only [decide_eq_true_eq]; omega

/-! Average precision. -/

/-- One sample: its scores, its relevant labels as `y_true` stores them, in any order and also
twice, and the scores of these labels as a row of their own, which the old loop sorts again. -/
structure Sample (o : Order α) (n : Nat) where
  row : Row o n
  cols : List Nat
  lt : ∀ e ∈ cols, e < n
  sub : Row o cols.length
  sub_score : ∀ t (h : t < cols.length), sub.score t = row.score cols[t]

/-- The old loop: `rank = rankdata(scores_i, "max")[relevant]`,
`L = rankdata(scores_i[relevant], "max")` and `L / rank`. -/
def Sample.terms (div : Nat → Nat → β) (junk : Nat → Nat) (s : Sample o n) : List β :=
  let rank := s.cols.map (rankdataMax s.row junk)
  let L := (range s.cols.length).map (rankdataMax s.sub junk)
  zipWith div L rank

/-- The start of `_label_ranking_precision` for one block: `L[relevant] / rank[relevant]`. -/
def blockTerms (div : Nat → Nat → β) (junk : Nat → Nat) (samples : List (Sample o n)) : List β :=
  let rank := rankRows (samples.map (·.row)) junk
  let relevant := pairs (samples.map (·.cols))
  let L := countRelevant n rank relevant
  relevant.map fun p => div (L p.1 p.2) ((rank.getD p.1 fun _ => 0) p.2)

theorem map_pairsFrom {γ δ : Type _} {cols : γ → List δ} {f : Nat × δ → β} {h : γ → List β} :
    ∀ (xs : List γ) (k0 : Nat),
      (∀ (i : Nat) x, xs[i]? = some x → (cols x).map (fun e => f (k0 + i, e)) = h x) →
      (pairsFrom k0 (xs.map cols)).map f = xs.flatMap h := by
  intro xs
  induction xs with
  | nil => intro k0 _; rfl
  | cons x xs ih =>
    intro k0 each
    have h0 := each 0 x (by simp)
    have := ih (k0+1) fun i y hy => by
      have := each (i+1) y (by simpa using hy)
      rwa [show k0 + (i+1) = k0 + 1 + i by omega] at this
    rw [map_cons, pairsFrom, map_append, map_map, this, flatMap_cons, ← h0]
    rfl

theorem Row.rank_pos (r : Row o n) {j : Nat} (hj : j < n) : 1 ≤ r.rank j ∧ r.rank j ≤ n :=
  ⟨countP_pos_iff.2 ⟨j, mem_range.2 hj, o.refl _⟩, r.upTo_le _⟩

/-- Ranks compare like the scores. -/
theorem Row.rank_le_iff (r : Row o n) {i j : Nat} (hi : i < n) :
    r.rank i ≤ r.rank j ↔ o.le (r.score i) (r.score j) = true := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ : ∃ t, t < n ∧ r.order.getD t 0 = i := by
      have : i ∈ r.order := r.perm.mem_iff.2 (mem_range.2 hi)
      rw [← r.map_order] at this
      simpa using this
    have h1 := (r.at_le_iff (r.at t) ht).1 (o.refl _)
    exact (r.at_le_iff (r.score j) ht).2 (Nat.lt_of_lt_of_le h1 h)
  · intro h
    exact countP_mono_left fun a _ ha => o.trans _ _ _ ha h

theorem countP_index {γ : Type _} (P : γ → Bool) (d : γ) (l : List γ) :
    l.countP P = (range l.length).countP fun t => P (l.getD t d) := by
  have : l = (range l.length).map fun t => l.getD t d := by
    apply ext_getElem (by simp)
    intro a b c; simp [b]
  conv => lhs; rw [this]
  rw [countP_map]; rfl

/-- **Average precision.** The block gives each sample the quotients of the old loop, in the same
order, for every division, all ties, and labels stored in any order or twice. -/
theorem blockTerms_eq (div : Nat → Nat → β) (junk : Nat → Nat) (samples : List (Sample o n))
    (no_nan : ∀ s ∈ samples, ∀ j, j < n → o.nan (s.row.score j) = false) :
    blockTerms div junk samples = samples.flatMap (Sample.terms div junk) := by
  have rank_at : ∀ (i : Nat) (s : Sample o n), samples[i]? = some s → ∀ e, e < n →
      ((rankRows (samples.map (·.row)) junk).getD i fun _ => 0) e = s.row.rank e := by
    intro i s hs e he
    rw [rankRows_eq]
    simp [getD_eq_getElem?_getD, hs, he]
  unfold blockTerms
  refine map_pairsFrom (cols := fun s : Sample o n => s.cols) samples 0 fun i s hs => ?_
  have mem := mem_of_getElem? hs
  simp only [Nat.zero_add]
  apply ext_getElem
  · simp [Sample.terms]
  · intro t h1 h2
    have ht : t < s.cols.length := by simpa using h1
    have he := s.lt _ (getElem_mem ht)
    have sub_nan : ∀ j, j < s.cols.length → o.nan (s.sub.score j) = false := fun j hj => by
      rw [s.sub_score j hj]; exact no_nan s mem _ (s.lt _ (getElem_mem hj))
    simp only [getElem_map, Sample.terms, getElem_zipWith, getElem_range,
      rankdataMax_eq s.row junk (no_nan s mem), rankdataMax_eq s.sub junk sub_nan, he, ht, ite_true]
    rw [rank_at i s hs _ he, countRelevant_eq (c := s.cols) _ (by simp [hs])]
    · congr 1
      rw [Row.rank, Row.upTo]
      rw [countP_index _ 0 s.cols]
      refine countP_congr fun a ha => ?_
      have ha := mem_range.1 ha
      rw [show s.cols.getD a 0 = s.cols[a] by simp [ha]]
      simp only [decide_eq_true_eq]
      rw [rank_at i s hs _ (s.lt _ (getElem_mem ha)), rank_at i s hs _ he,
        s.row.rank_le_iff (s.lt _ (getElem_mem ha)), s.sub_score a ha, s.sub_score t ht]
    · rw [rank_at i s hs _ he]; exact s.row.rank_pos he
    · intro k c hc e he
      simp only [getElem?_map, Option.map_eq_some_iff] at hc
      obtain ⟨s', h', rfl⟩ := hc
      rw [rank_at k s' h' _ (s'.lt e he)]; exact s'.row.rank_pos (s'.lt e he)

/-! `np.unique(row, return_inverse=True, return_counts=True)`. -/

/-- `aux_firstnan`: `np.searchsorted(aux, aux[-1])` if the last score is NaN. Without NaN the mask is
set by `!=` everywhere, as if it were `n`. -/
def Row.firstNan (r : Row o n) : Nat :=
  if o.nan (r.at (n-1)) then (range n).countP fun t => !o.le (r.at (n-1)) (r.at t) else n

/-- `mask`: the first of each group. All NaNs are one group. -/
def Row.mask (r : Row o n) (t : Nat) : Bool :=
  if t = 0 then true
  else if t < r.firstNan then !o.eq (r.at t) (r.at (t-1)) else t == r.firstNan

/-- `inv_idx[perm] = np.cumsum(mask) - 1`. -/
def Row.inverse (r : Row o n) (junk : Nat → Nat) : Nat → Nat :=
  put junk r.order ((range n).map fun t => (range (t+1)).countP r.mask - 1)

/-- `np.diff(np.concatenate(np.nonzero(mask) + ([mask.size],)))`. -/
def Row.counts (r : Row o n) : List Nat := widths n (flatnonzero n r.mask)

theorem Row.mask_succ (r : Row o n) {t : Nat} (h : t + 1 < n) : r.mask (t+1) = r.isLast t := by
  rw [r.isLast_eq h, Row.mask, ite_eq_right (by omega), Nat.add_sub_cancel]
  unfold Row.firstNan
  cases hn : o.nan (r.at (n-1)) with
  | false =>
    have no : ∀ i, i < n → o.nan (r.at i) = false := fun i hi => by
      cases h' : o.nan (r.at i) with
      | false => rfl
      | true => rw [o.nan_up _ _ h' (r.mono (show i ≤ n-1 by omega) (by omega))] at hn; exact hn
    simp [h, Order.eq, no t (by omega), no (t+1) h, r.mono (Nat.le_succ t) h]
  | true =>
    simp only [ite_true]
    have low := threshold (P := fun t => !o.le (r.at (n-1)) (r.at t)) (n := n) (fun a b h1 h2 h3 => by
      cases h' : o.le (r.at (n-1)) (r.at a) with
      | false => simp
      | true => simp [o.trans _ _ _ h' (r.mono h1 h2)] at h3)
    generalize (range n).countP (fun t => !o.le (r.at (n-1)) (r.at t)) = c at low
    have l1 := low t (by omega)
    have l2 := low (t+1) h
    simp only [Bool.not_eq_true'] at l1 l2
    by_cases h1 : t + 1 < c
    · have a : o.nan (r.at t) = false := by
        cases h' : o.nan (r.at t) with
        | false => rfl
        | true => have := l1.2 (by omega); rw [o.nan_top _ _ h'] at this; contradiction
      have b : o.nan (r.at (t+1)) = false := by
        cases h' : o.nan (r.at (t+1)) with
        | false => rfl
        | true => have := l2.2 h1; rw [o.nan_top _ _ h'] at this; contradiction
      simp [h1, Order.eq, a, b, r.mono (Nat.le_succ t) h]
    · rw [ite_eq_right h1]
      have big : o.le (r.at (n-1)) (r.at (t+1)) = true := by
        cases h' : o.le (r.at (n-1)) (r.at (t+1)) with
        | true => rfl
        | false => exact absurd (l2.1 h') h1
      by_cases h2 : t + 1 = c
      · have := l1.2 (by omega)
        cases h3 : o.le (r.at (t+1)) (r.at t) with
        | false => simp [h2]
        | true => rw [o.trans _ _ _ big h3] at this; contradiction
      · have : o.le (r.at (n-1)) (r.at t) = true := by
          cases h' : o.le (r.at (n-1)) (r.at t) with
          | true => rfl
          | false => have := l1.1 h'; omega
        rw [o.nan_top _ _ (o.nan_up _ _ hn this)]
        simp [h2]

/-- The last places of the groups of equal scores in one row. -/
def Row.groups (r : Row o n) : List Nat := flatnonzero n r.isLast

theorem Row.starts_mask (r : Row o n) (hn : 0 < n) :
    flatnonzero n r.mask ++ [n] = 0 :: r.groups.map (· + 1) :=
  starts (by simp [Row.mask]) (fun _ h => r.mask_succ h) r.isLast_end hn

theorem Row.counts_eq (r : Row o n) (hn : 0 < n) : r.counts = gaps (-1) r.groups :=
  (starts_widths (r.starts_mask hn) (sorted_nonzero n _)).2

theorem flatnonzero_index {f : Nat → Bool} {v : Nat} (hv : v < n) (hf : f v = true) :
    (flatnonzero n f)[(range v).countP f]? = some v := by
  unfold flatnonzero
  have : range n = range v ++ v :: (range (n - v - 1)).map fun i => v + (i + 1) := by
    conv => lhs; rw [show n = v + (n - v - 1 + 1) by omega, range_add, range_succ_eq_map]
    simp [Function.comp_def]
  rw [this, filter_append, filter_cons_of_pos hf, countP_eq_length_filter,
    getElem?_append_right (Nat.le_refl _)]
  simp

theorem Row.inverse_eq (r : Row o n) (junk : Nat → Nat) {j : Nat} (hj : j < n) :
    r.inverse junk j = (range (r.rank j - 1)).countP r.isLast := by
  have : (range n).map (fun t => (range (t+1)).countP r.mask - 1)
      = r.order.map fun j => (range (r.rank j - 1)).countP r.isLast := by
    conv => rhs; rw [← r.map_order]
    rw [map_map]
    refine map_congr_left fun t ht => ?_
    have ht := mem_range.1 ht
    obtain ⟨c1, _, c3⟩ := r.flags ht
    have c4 := r.upTo_le (r.at t)
    show _ = (range (r.upTo (r.at t) - 1)).countP r.isLast
    have m : (range (t+1)).countP r.mask = (range t).countP (r.mask ∘ Nat.succ) + 1 := by
      rw [range_succ_eq_map, countP_cons_of_pos (by simp [Row.mask]), countP_map]
    rw [m, show r.upTo (r.at t) - 1 = t + (r.upTo (r.at t) - 1 - t) by omega, range_add, countP_append,
      countP_map]
    have a : (range t).countP (r.mask ∘ Nat.succ) = (range t).countP r.isLast :=
      countP_congr fun i hi => by
        have := mem_range.1 hi
        simp [r.mask_succ (show i + 1 < n by omega)]
    have b : (range (r.upTo (r.at t) - 1 - t)).countP (r.isLast ∘ fun i => t + i) = 0 := by
      rw [countP_eq_zero]
      intro i hi
      have := mem_range.1 hi
      simp [c3 (t + i) (by omega) (by omega)]
    rw [a, b]; rfl
  rw [Row.inverse, this, foldl_put, ite_eq_left (r.perm.mem_iff.2 (mem_range.2 hj))]

theorem Row.at_rank (r : Row o n) {j : Nat} (hj : j < n) : r.isLast (r.rank j - 1) = true := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < n ∧ r.order.getD t 0 = j := by
    have : j ∈ r.order := r.perm.mem_iff.2 (mem_range.2 hj)
    rw [← r.map_order] at this
    simpa using this
  exact (r.flags ht).2.1

/-- `np.unique` numbers the groups, and the last place of that group is the rank less one. -/
theorem Row.groups_inverse (r : Row o n) (junk : Nat → Nat) {j : Nat} (hj : j < n) :
    r.groups[r.inverse junk j]? = some (r.rank j - 1) := by
  rw [r.inverse_eq junk hj]
  have := r.rank_pos hj
  exact flatnonzero_index (by omega) (r.at_rank hj)

theorem Row.groups_sorted (r : Row o n) : r.groups.Pairwise (· < ·) := pairwise_lt_range.filter _

/-- Two labels have the same number in `np.unique` if and only if they have the same rank, and the
numbers compare like the ranks. -/
theorem Row.inverse_le_iff (r : Row o n) (junk : Nat → Nat) {i j : Nat} (hi : i < n) (hj : j < n) :
    r.inverse junk i ≤ r.inverse junk j ↔ r.rank i ≤ r.rank j := by
  have a := r.groups_inverse junk hi
  have b := r.groups_inverse junk hj
  have pi := r.rank_pos hi
  have pj := r.rank_pos hj
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.1 b
  have inc := pairwise_iff_getElem.1 r.groups_sorted
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with h | h
    · have : r.rank i - 1 = r.rank j - 1 := by rw [← ea, ← eb]; simp [h]
      omega
    · have := inc _ _ la lb h; omega
  · intro h
    rcases Nat.lt_or_ge (r.inverse junk j) (r.inverse junk i) with h' | h'
    · have := inc _ _ lb la h'; omega
    · exact h'

/-! The ranking loss. -/

/-- The old loop of `label_ranking_loss` for one row, up to `np.dot`: the relevant and all labels
are counted for each group of equal scores. A label that is stored twice makes `false_at` smaller. -/
def oldLoss (r : Row o n) (cols : List Nat) (junk : Nat → Nat) : Int :=
  let unique_inverse := r.inverse junk
  let unique_scores := flatnonzero n r.mask
  let true_at u := (cols.map unique_inverse).count u
  let all_at u := ((range n).map unique_inverse).count u
  let false_at u := (all_at u : Int) - (true_at u : Int)
  let cum u := ((range (u+1)).map fun v => true_at (0 + v)).sum
  ((range unique_scores.length).map fun u => (cum u : Int) * false_at u).sum

/-- The new code for one block: `n_wrong.sum(axis=1)`, less
`np.bincount(relevant[0], n_wrong[relevant], len(rows))`. -/
def blockLoss (rows : List (Row o n × List Nat)) (junk : Nat → Nat) (k : Nat) : Int :=
  let rank := rankRows (rows.map (·.1)) junk
  let relevant := pairs (rows.map (·.2))
  let n_wrong := countRelevant n rank relevant
  ((range n).map fun j => (n_wrong k j : Int)).sum
    - ((relevant.filter fun p => p.1 == k).map fun p => (n_wrong p.1 p.2 : Int)).sum

/-- How many relevant labels score at most as high as label `j`. -/
def wrong (r : Row o n) (cols : List Nat) (j : Nat) : Nat :=
  cols.countP fun e => o.le (r.score e) (r.score j)

theorem sum_single (C : Nat → Int) (x : Nat) :
    ∀ m, ((range m).map fun u => if x = u then C u else 0).sum = if x < m then C x else 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_succ, map_append, sum_append, ih]
    simp only [map_cons, map_nil, sum_cons, sum_nil]
    split <;> split <;> split <;> first | omega | (subst_vars; omega)

theorem sum_add (f g : Nat → Int) (l : List Nat) :
    (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [map_cons, sum_cons, ih]; omega

/-- A weighted sum over the groups is a sum over their members. -/
theorem sum_groups (C : Nat → Int) (m : Nat) (l : List Nat) (h : ∀ x ∈ l, x < m) :
    ((range m).map fun u => C u * (l.count u : Int)).sum = (l.map C).sum := by
  induction l with
  | nil => simp; induction range m <;> simp_all
  | cons x l ih =>
    have e : ∀ u, C u * ((x :: l).count u : Int) = C u * (l.count u : Int) + if x = u then C u else 0 := by
      intro u
      rw [count_cons]
      by_cases hx : x = u
      · simp [hx, Int.mul_add]
      · simp [hx]
    simp only [e]
    rw [sum_add, ih fun y hy => h y (mem_cons_of_mem _ hy), sum_single, ite_eq_left (h x (by simp))]
    simp only [map_cons, sum_cons]; omega

theorem Row.inverse_lt (r : Row o n) (junk : Nat → Nat) {j : Nat} (hj : j < n) :
    r.inverse junk j < (flatnonzero n r.mask).length := by
  have h := congrArg length (r.starts_mask (by omega))
  obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 (r.groups_inverse junk hj)
  simp at h; omega

theorem oldLoss_eq (r : Row o n) (cols : List Nat) (junk : Nat → Nat) (lt : ∀ e ∈ cols, e < n) :
    oldLoss r cols junk = ((range n).map fun j => (wrong r cols j : Int)).sum
      - (cols.map fun j => (wrong r cols j : Int)).sum := by
  unfold oldLoss
  simp only [sum_count]
  generalize hC : (fun u => (((cols.map (r.inverse junk)).countP fun h =>
    decide (0 ≤ h ∧ h < 0 + (u+1)) : Nat) : Int)) = C
  have hC' : ∀ u, (((cols.map (r.inverse junk)).countP fun h =>
    decide (0 ≤ h ∧ h < 0 + (u+1)) : Nat) : Int) = C u := fun u => by rw [← hC]
  simp only [hC']
  have split : ∀ (l : List Nat) (a b : Nat → Int), (l.map fun u => C u * (a u - b u)).sum
      = (l.map fun u => C u * a u).sum - (l.map fun u => C u * b u).sum := by
    intro l a b
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [map_cons, sum_cons, map_cons, sum_cons, map_cons, sum_cons, ih, Int.mul_sub]; omega
  have at_ : ∀ j, j < n → C (r.inverse junk j) = (wrong r cols j : Int) := by
    intro j hj
    rw [← hC' _, countP_map, wrong]
    congr 1
    refine countP_congr fun e he => ?_
    have := r.inverse_le_iff junk (lt e he) hj
    rw [r.rank_le_iff (lt e he)] at this
    simp only [Function.comp, decide_eq_true_eq]
    rw [← this]; omega
  rw [split, sum_groups C _ _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      exact r.inverse_lt junk (mem_range.1 hj),
    sum_groups C _ _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      exact r.inverse_lt junk (lt j hj), map_map, map_map]
  congr 2
  · exact map_congr_left fun j hj => at_ j (mem_range.1 hj)
  · exact map_congr_left fun j hj => at_ j (lt j hj)

/-- The old loss depends on the scores, not on how the sort leaves ties. -/
theorem oldLoss_order {r r' : Row o n} (same : r.score = r'.score) (cols : List Nat) (junk junk' : Nat → Nat)
    (lt : ∀ e ∈ cols, e < n) : oldLoss r cols junk = oldLoss r' cols junk' := by
  rw [oldLoss_eq r cols junk lt, oldLoss_eq r' cols junk' lt]
  simp only [wrong, same]

/-- **The ranking loss.** For every row of a block the new sum is the old one, with all ties and with
labels that are stored in any order or twice. The numbers are integers here. In the code they are
binary64 at the end, and exact because 256 labels give at most 65536. -/
theorem blockLoss_eq (rows : List (Row o n × List Nat)) (junk : Nat → Nat)
    (lt : ∀ r ∈ rows, ∀ e ∈ r.2, e < n) {k : Nat} {r : Row o n × List Nat} (hk : rows[k]? = some r) :
    blockLoss rows junk k = oldLoss r.1 r.2 junk := by
  have rank_at : ∀ (i : Nat) (r : Row o n × List Nat), rows[i]? = some r → ∀ e, e < n →
      ((rankRows (rows.map (·.1)) junk).getD i fun _ => 0) e = r.1.rank e := by
    intro i s hs e he
    rw [rankRows_eq]
    simp [getD_eq_getElem?_getD, hs, he]
  have lt_k := lt r (mem_of_getElem? hk)
  have count_at : ∀ j, j < n →
      countRelevant n (rankRows (rows.map (·.1)) junk) (pairs (rows.map (·.2))) k j = wrong r.1 r.2 j := by
    intro j hj
    rw [countRelevant_eq (c := r.2) _ (by simp [hk])]
    · refine countP_congr fun e he => ?_
      rw [decide_eq_true_eq, rank_at k r hk _ (lt_k e he), rank_at k r hk _ hj,
        r.1.rank_le_iff (lt_k e he)]
    · rw [rank_at k r hk _ hj]; exact r.1.rank_pos hj
    · intro i c hc e he
      simp only [getElem?_map, Option.map_eq_some_iff] at hc
      obtain ⟨s, h', rfl⟩ := hc
      have := lt s (mem_of_getElem? h') e he
      rw [rank_at i s h' _ this]; exact s.1.rank_pos this
  rw [oldLoss_eq r.1 r.2 junk lt_k]
  unfold blockLoss
  simp only
  congr 1
  · exact congrArg _ (map_congr_left fun j hj => by rw [count_at j (mem_range.1 hj)])
  · have := filter_pairs (fun k' (_ : Nat) => k' == k) k (rows.map (·.2)) 0 (by
      intro i c _ hi e _; simpa using hi)
    rw [this, filter_eq_self.2 (by simp)]
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, getElem?_map, hk, Option.map_some, Option.getD_some,
      map_map]
    exact congrArg _ (map_congr_left fun j hj => by simp only [Function.comp]; rw [count_at j (lt_k j hj)])

/-- If each relevant label is stored once, this is the number of pairs in the wrong order: a relevant
label and one that is not, which scores as high or higher. -/
theorem oldLoss_pairs (r : Row o n) (cols : List Nat) (junk : Nat → Nat) (lt : ∀ e ∈ cols, e < n)
    (once : cols.Nodup) :
    oldLoss r cols junk = (((cols.map fun e => (range n).countP fun j =>
      o.le (r.score e) (r.score j) && !cols.contains j).sum : Nat) : Int) := by
  rw [oldLoss_eq r cols junk lt]
  have swap : ∀ l : List Nat, (l.map fun j => (wrong r cols j : Int)).sum
      = (((cols.map fun e => l.countP fun j => o.le (r.score e) (r.score j)).sum : Nat) : Int) := by
    intro l
    induction l with
    | nil => simp; induction cols <;> simp_all
    | cons j l ih =>
      have : ∀ c : List Nat, (c.map fun e => (j :: l).countP fun j => o.le (r.score e) (r.score j)).sum
          = (c.countP fun e => o.le (r.score e) (r.score j))
            + (c.map fun e => l.countP fun j => o.le (r.score e) (r.score j)).sum := by
        intro c
        induction c with
        | nil => rfl
        | cons e c ih =>
          rw [map_cons, sum_cons, map_cons, sum_cons, ih, countP_cons, countP_cons]; omega
      rw [map_cons, sum_cons, ih, this, wrong]; omega
  rw [swap, swap]
  have perm : ((range n).filter cols.contains).Perm cols :=
    (perm_ext_iff_of_nodup (nodup_range.filter _) once).2 fun a => by
      simp only [mem_filter, mem_range, contains_iff_mem]
      exact ⟨fun h => h.2, fun h => ⟨lt a h, h⟩⟩
  have part : ∀ P : Nat → Bool, (range n).countP P
      = cols.countP P + (range n).countP fun j => P j && !cols.contains j := by
    intro P
    rw [← perm.countP_eq, countP_filter]
    induction range n with
    | nil => rfl
    | cons a l ih =>
      simp only [countP_cons, ih]
      cases P a <;> cases cols.contains a <;> simp <;> omega
  have all : ∀ c : List Nat, (c.map fun e => (range n).countP fun j => o.le (r.score e) (r.score j)).sum
      = (c.map fun e => cols.countP fun j => o.le (r.score e) (r.score j)).sum
        + (c.map fun e => (range n).countP fun j =>
            o.le (r.score e) (r.score j) && !cols.contains j).sum := by
    intro c
    induction c with
    | nil => rfl
    | cons e c ih =>
      have := part fun j => o.le (r.score e) (r.score j)
      rw [map_cons, sum_cons, map_cons, sum_cons, map_cons, sum_cons, ih, this]; omega
  rw [all]; omega

/-! `_sum_ragged_rows`. `total` is what one call of NumPy's inner loop makes of a list of numbers,
the first of them being the start: an unknown function, so nothing is assumed about its order. -/

/-- `np.insert(values, first, 0)`: a zero in front of each place that `first` names. -/
def insertZeros (zero : β) (first : List Nat) : Nat → List β → List β
  | i, [] => replicate (first.count i) zero
  | i, v :: t => replicate (first.count i) zero ++ v :: insertZeros zero first (i+1) t

/-- `np.add.reduceat(a, starts)`. -/
def reduceat (total : List β → β) (zero : β) (a : List β) : List Nat → List β
  | [] => []
  | [i] => [total (a.drop i)]
  | i :: j :: t => (if i < j then total ((a.take j).drop i) else a.getD i zero) :: reduceat total zero a (j :: t)

def sumRagged (total : List β → β) (zero : β) (values : List β) (first : List Nat) : List β :=
  reduceat total zero (insertZeros zero first 0 values) (zipWith (· + ·) first (range first.length))

/-- Where each row of a ragged array starts. -/
def offsets (a : Nat) : List (List β) → List Nat
  | [] => []
  | s :: t => a :: offsets (a + s.length) t

theorem offsets_ge {segs : List (List β)} {a : Nat} : ∀ x ∈ offsets a segs, a ≤ x := by
  induction segs generalizing a with
  | nil => simp [offsets]
  | cons s t ih =>
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · exact Nat.le_refl _
    · have := ih x hx; omega

theorem insertZeros_none (zero : β) (first : List Nat) (rest : List β) :
    ∀ (s : List β) (i : Nat), (∀ x ∈ first, x < i ∨ i + s.length ≤ x) →
      insertZeros zero first i (s ++ rest) = s ++ insertZeros zero first (i + s.length) rest := by
  intro s
  induction s with
  | nil => intro i _; simp
  | cons v s ih =>
    intro i h
    have c : first.count i = 0 := count_eq_zero.2 fun m => by
      have := h i m; simp at this; omega
    rw [cons_append, insertZeros, c, ih (i+1) fun x hx => by have := h x hx; simp at this; omega]
    simp; congr 1; omega

theorem insertZeros_eq (zero : β) :
    ∀ (segs : List (List β)) (pre : List Nat) (a : Nat), (∀ s ∈ segs, s ≠ []) → (∀ x ∈ pre, x < a) →
      insertZeros zero (pre ++ offsets a segs) a segs.flatten = segs.flatMap (zero :: ·) := by
  intro segs
  induction segs with
  | nil =>
    intro pre a _ h
    have : pre.count a = 0 := count_eq_zero.2 fun m => Nat.lt_irrefl _ (h a m)
    simp [offsets, insertZeros, this]
  | cons s t ih =>
    intro pre a full h
    cases s with
    | nil => exact absurd rfl (full [] (by simp))
    | cons v s =>
      have after : ∀ x ∈ offsets (a + (v :: s).length) t, a + (v :: s).length ≤ x := offsets_ge
      have c : (pre ++ offsets a ((v :: s) :: t)).count a = 1 := by
        rw [offsets, count_append, count_cons_self,
          count_eq_zero.2 fun m => Nat.lt_irrefl _ (h a m),
          count_eq_zero.2 fun m => by have := after a m; simp at this; omega]
      rw [flatten_cons, cons_append, insertZeros, c,
        insertZeros_none zero _ _ s (a+1) fun x hx => by
          rcases mem_append.1 hx with m | m
          · have := h x m; omega
          · rcases mem_cons.1 m with rfl | m
            · omega
            · have := after x m; simp at this; omega]
      have := ih (pre ++ [a]) (a + (v :: s).length) (fun s hs => full s (mem_cons_of_mem _ hs)) fun x hx => by
        rcases mem_append.1 hx with m | m
        · have := h x m; simp; omega
        · simp at m; simp; omega
      rw [append_assoc, singleton_append] at this
      rw [offsets, show a + 1 + s.length = a + (v :: s).length by simp; omega, this]
      simp

theorem reduceat_eq (total : List β → β) (zero : β) :
    ∀ (segs : List (List β)) (pre : List β), (∀ s ∈ segs, s ≠ []) →
      reduceat total zero (pre ++ segs.flatten) (offsets pre.length segs) = segs.map total := by
  intro segs
  induction segs with
  | nil => intro pre _; rfl
  | cons s t ih =>
    intro pre full
    have pos : 0 < s.length := length_pos_iff.2 (full s (by simp))
    have ih := ih (pre ++ s) fun s hs => full s (mem_cons_of_mem _ hs)
    rw [length_append, append_assoc] at ih
    cases t with
    | nil => simp [offsets, reduceat]
    | cons s' t =>
      rw [offsets, offsets, reduceat, ite_eq_left (by omega), flatten_cons, map_cons]
      rw [offsets] at ih
      rw [ih]
      congr 2
      rw [← append_assoc, take_append_of_le_length (by simp), take_of_length_le (by simp)]
      simp

/-- Each row of a ragged array is added up by itself, in its order, from a zero on, as `np.sum` does
with the row alone. -/
theorem sumRagged_eq (total : List β → β) (zero : β) (segs : List (List β)) (full : ∀ s ∈ segs, s ≠ []) :
    sumRagged total zero segs.flatten (offsets 0 segs) = segs.map fun s => total (zero :: s) := by
  have shift : ∀ (segs : List (List β)) (a k : Nat),
      zipWith (· + ·) (offsets a segs) (range' k (offsets a segs).length)
        = offsets (a + k) (segs.map (zero :: ·)) := by
    intro segs
    induction segs with
    | nil => intro a k; rfl
    | cons s t ih =>
      intro a k
      simp only [offsets, length_cons, range'_succ, zipWith_cons_cons, map_cons, ih]
      congr 2; omega
  have a := insertZeros_eq zero segs [] 0 full (by simp)
  have b := reduceat_eq total zero (segs.map (zero :: ·)) [] (by simp)
  rw [nil_append] at a
  rw [sumRagged, a, range_eq_range', shift segs 0 0]
  simp only [nil_append, length_nil, map_map] at b
  rw [flatMap_def, Nat.zero_add, b]; rfl

/-- `np.cumsum(size) - size`. -/
theorem offsets_cumsum (segs : List (List β)) (a : Nat) :
    zipWith (· - ·) (cumsum a (segs.map length)) (segs.map length) = offsets a segs := by
  induction segs generalizing a with
  | nil => rfl
  | cons s t ih => simp only [map_cons, cumsum, zipWith_cons_cons, offsets, ih]; congr 1; omega

/-! The gains of `dcg_score` and `ndcg_score`. -/

/-- Arithmetic with arbitrary results: no law is assumed. `div` divides by a count, and `total` is a
sum as above. -/
structure Arith (β : Type _) where
  zero : β
  add : β → β → β
  sub : β → β → β
  mul : β → β → β
  div : β → Nat → β
  total : List β → β

/-- `np.sum` of a row. -/
def Arith.sum (A : Arith β) (l : List β) : β := A.total (A.zero :: l)

/-- `np.add.at(r, idx, ys)`: one addition after the other, in the order of the labels. -/
def addAt (add : β → β → β) (r : Nat → β) (idx : List Nat) (ys : List β) : Nat → β :=
  (idx.zip ys).foldl (fun r p i => if i = p.1 then add (r i) p.2 else r i) r

/-- `np.diff(x)`. -/
def diffs (sub : β → β → β) (x : List β) : List β := zipWith sub x.tail x

/-- `discount_sums`: the first entry, then the differences. -/
def discountSums (sub : β → β → β) (cumsum : List β) : List β := cumsum.take 1 ++ diffs sub cumsum

/-- `_tie_averaged_dcg` for one row, up to the last sum. `dc` is `discount_cumsum`. -/
def oldGains (A : Arith β) (dc : Nat → β) (r : Row o n) (y : Nat → β) (junk : Nat → Nat) : List β :=
  let inv := r.inverse junk
  let counts := r.counts
  let ranked := addAt A.add (fun _ => A.zero) ((range n).map inv) ((range n).map y)
  let ranked := (range counts.length).map fun u => A.div (ranked u) (counts.getD u 0)
  let groups := (cumsum 0 counts).map (· - 1)
  zipWith A.mul ranked (discountSums A.sub (groups.map dc))

/-- The places that hold `true`, numbered from `i`. -/
def places (i : Nat) : List Bool → List Nat
  | [] => []
  | b :: t => if b then i :: places (i+1) t else places (i+1) t

/-- `x[first] = c[first]`, where `first` are the places of the flags. -/
def overwrite (flags : List Bool) (c x : List β) : List β :=
  zipWith (fun (p : Bool × β) x => if p.1 then p.2 else x) (flags.zip c) x

/-- `len(np.bincount(l))`: one more than the largest number. -/
def binLength : List Nat → Nat
  | [] => 0
  | l => l.foldl max 0 + 1

theorem binLength_eq {l : List Nat} {N : Nat} (lt : ∀ x ∈ l, x < N) (top : 0 < N → N - 1 ∈ l) :
    binLength l = N := by
  have bound : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧
      (l.foldl max a = a ∨ l.foldl max a ∈ l) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2, h3⟩ := ih (max a b)
      rw [foldl_cons]
      refine ⟨by omega, fun x hx => ?_, ?_⟩
      · rcases mem_cons.1 hx with rfl | hx
        · omega
        · exact h2 x hx
      · rcases h3 with h | h
        · rw [h]
          rcases Nat.le_total a b with g | g
          · right; simp [Nat.max_eq_right g]
          · left; exact Nat.max_eq_left g
        · right; exact mem_cons_of_mem _ h
  cases l with
  | nil =>
    rcases Nat.eq_zero_or_pos N with h | h
    · exact h.symm
    · exact absurd (top h) (by simp)
  | cons b l =>
    obtain ⟨_, h2, h3⟩ := bound (b :: l) 0
    have hb := lt b (by simp)
    have h4 := h2 _ (top (by omega))
    show (b :: l).foldl max 0 + 1 = N
    rcases h3 with h | h
    · omega
    · have := lt _ h; omega

/-- `_tie_averaged_dcg_rows`: the rows of a block with their gains. -/
def blockGains (A : Arith β) (dc : Nat → β) (rows : List (Row o n × (Nat → β))) (junk : Nat → Nat) : List β :=
  let rank := rankRows (rows.map (·.1)) junk
  let cells := pairs (rows.map fun _ => range n)
  let group := cells.map fun p => (rank.getD p.1 fun _ => 0) p.2 - 1 + p.1 * n
  let ravel := cells.map fun p => ((rows.map (·.2)).getD p.1 fun _ => A.zero) p.2
  let counts v := group.count v
  let ranked := addAt A.add (fun _ => A.zero) group ravel
  let groups := flatnonzero (binLength group) fun v => counts v != 0
  if groups.length = binLength group then
    let discount i := A.sub (dc i) (if i = 0 then A.zero else dc (i-1))
    (range rows.length).map fun k => A.sum ((range n).map fun i => A.mul (ranked (k * n + i)) (discount i))
  else
    let ranked := groups.map fun v => A.div (ranked v) (counts v)
    let row := groups.map fun v => (v / n : Nat)
    let cumsum := groups.map fun v => dc (v % n)
    let discount_sums := zipWith A.sub cumsum (A.zero :: cumsum)
    let new_row := zipWith (fun a b => decide (some a ≠ b)) row (none :: row.map some)
    let discount_sums := overwrite new_row cumsum discount_sums
    sumRagged A.total A.zero (zipWith A.mul ranked discount_sums) (places 0 new_row)

theorem addAt_eq (add : β → β → β) (idx : List Nat) (ys : List β) (r : Nat → β) (v : Nat) :
    addAt add r idx ys v = (((idx.zip ys).filter fun p => p.1 == v).map (·.2)).foldl add (r v) := by
  unfold addAt
  induction idx.zip ys generalizing r with
  | nil => rfl
  | cons p l ih =>
    rw [foldl_cons, ih]
    by_cases h : v = p.1
    · simp [h]
    · simp [h, Ne.symm h]

theorem zip_same {γ δ : Type _} (l : List γ) (f : γ → Nat) (g : γ → δ) :
    (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem cumsum_gaps (l : List Nat) :
    ∀ a, (∀ x ∈ l, a ≤ x) → l.Pairwise (· < ·) →
      (cumsum a (gaps ((a : Int) - 1) l)).map (· - 1) = l := by
  induction l with
  | nil => intro a _ _; rfl
  | cons x l ih =>
    intro a low inc
    have hx := low x (by simp)
    rw [pairwise_cons] at inc
    have := ih (x+1) (fun y hy => inc.1 y hy) inc.2
    rw [show ((x+1 : Nat) : Int) - 1 = (x : Int) by omega] at this
    rw [gaps, cumsum, show a + ((x : Int) - ((a : Int) - 1)).toNat = x + 1 by omega, map_cons, this]
    rfl

theorem count_repeats (l : List Nat) :
    ∀ (c : List Nat) (u v : Nat), l.Nodup → l.length = c.length → l[u]? = some v →
      (repeats l c).count v = c.getD u 0 := by
  induction l with
  | nil => intro c u v _ _ h; simp at h
  | cons x l ih =>
    intro c u v nd len h
    cases c with
    | nil => simp at len
    | cons d c =>
      rw [nodup_cons] at nd
      have notin : ∀ w, w ∉ l → (repeats l c).count w = 0 := fun w hw => count_eq_zero.2 fun m => by
        obtain ⟨p, hp, m⟩ := mem_flatMap.1 m
        rw [eq_of_mem_replicate m] at hw
        exact hw (of_mem_zip hp).1
      rw [repeats_cons, count_append, count_replicate]
      cases u with
      | zero =>
        simp at h; subst h
        simp [notin x nd.1]
      | succ u =>
        have hv : l[u]? = some v := by simpa using h
        have : x ≠ v := fun e => nd.1 (e ▸ mem_of_getElem? hv)
        simp [this, ih c u v nd.2 (by simpa using len) hv]

theorem gaps_length (l : List Nat) (p : Int) : (gaps p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [gaps, ih]

/-- The count of a group is the number of labels with its rank. -/
theorem Row.counts_get (r : Row o n) {u v : Nat} (h : r.groups[u]? = some v) :
    r.counts.getD u 0 = (range n).countP fun j => r.rank j - 1 == v := by
  have hv : v ∈ r.groups := mem_of_getElem? h
  have hn : 0 < n := by have := mem_range.1 (mem_filter.1 hv).1; omega
  rw [r.counts_eq hn, ← count_repeats r.groups _ u v (r.groups_sorted.imp Nat.ne_of_lt)
    (gaps_length _ _).symm h]
  have := repeats_nxt (f := r.isLast) id (fun h => r.isLast_end h)
  simp only [map_id, id] at this
  show _ = (range n).countP fun j => r.upTo (r.score j) - 1 == v
  rw [Row.groups, this, count, countP_map, ← r.count_at fun x => r.upTo x - 1 == v]
  refine countP_congr fun t ht => ?_
  have := nxt_row r (mem_range.1 ht)
  simp only [Function.comp, ← this, Nat.add_sub_cancel]

/-- The gains of the labels with rank `v + 1`, added in the order of the labels. -/
def cell (A : Arith β) (r : Row o n) (y : Nat → β) (v : Nat) : β :=
  (((range n).filter fun j => r.rank j - 1 == v).map y).foldl A.add A.zero

def cellCount (r : Row o n) (v : Nat) : Nat := (range n).countP fun j => r.rank j - 1 == v

/-- The old loop in terms of ranks: its groups, their members and the order of the additions. -/
theorem oldGains_eq (A : Arith β) (dc : Nat → β) (r : Row o n) (y : Nat → β) (junk : Nat → Nat) (hn : 0 < n) :
    oldGains A dc r y junk = zipWith A.mul (r.groups.map fun v => A.div (cell A r y v) (cellCount r v))
      (discountSums A.sub (r.groups.map dc)) := by
  unfold oldGains
  simp only
  have g : (cumsum 0 r.counts).map (· - 1) = r.groups := by
    rw [r.counts_eq hn]
    exact cumsum_gaps r.groups 0 (fun _ _ => Nat.zero_le _) r.groups_sorted
  have len : r.counts.length = r.groups.length := by rw [r.counts_eq hn, gaps_length]
  rw [g]
  congr 1
  apply ext_getElem (by simp [len])
  intro u h1 h2
  have hu : u < r.groups.length := by simpa using h2
  have hv : r.groups[u]? = some r.groups[u] := getElem?_eq_getElem hu
  simp only [getElem_map, getElem_range]
  rw [r.counts_get hv, addAt_eq, zip_same, filter_map, map_map]
  congr 2
  refine congrArg _ (filter_congr fun j hj => ?_)
  have hj := mem_range.1 hj
  have a := r.groups_inverse junk hj
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 a
  simp only [Function.comp]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← e]
  constructor
  · intro h; simp [h]
  · intro h
    have inc := pairwise_iff_getElem.1 r.groups_sorted
    rcases Nat.lt_trichotomy (r.inverse junk j) u with lt | eq | gt
    · have := inc _ _ l hu lt; omega
    · exact eq
    · have := inc _ _ hu l gt; omega

/-- The set flags of a block, row by row. -/
theorem flat_nonzero {γ : Type _} (f : Nat → Bool) (g : γ → Nat → Bool) :
    ∀ (rows : List γ) (k0 : Nat),
      (∀ (i : Nat) r, rows[i]? = some r → ∀ t, t < n → f ((k0 + i) * n + t) = g r t) →
      (range' (k0 * n) (rows.length * n)).filter f
        = (pairsFrom k0 (rows.map fun r => flatnonzero n (g r))).map fun p => p.1 * n + p.2 := by
  intro rows
  induction rows with
  | nil => intro k0 _; simp [pairsFrom]
  | cons r rows ih =>
    intro k0 h
    have ih := ih (k0+1) fun i s hs t ht => by
      have := h (i+1) s (by simpa using hs) t ht
      rwa [show k0 + (i+1) = k0 + 1 + i by omega] at this
    rw [length_cons, Nat.succ_mul, Nat.add_comm, ← range'_append_1, filter_append, map_cons, pairsFrom, map_append,
      ← ih, Nat.succ_mul]
    congr 1
    rw [map_map, range'_eq_map_range, filter_map]
    show _ = ((range n).filter (g r)).map fun t => k0 * n + t
    refine congrArg _ (filter_congr fun t ht => ?_)
    simpa using h 0 r (by simp) t (mem_range.1 ht)

section Tied
variable (A : Arith β) (R : Nat × Nat → β) (C : Nat × Nat → β)

/-- `new_row` for places whose last row was `prev`. -/
def newRow (prev : Option Nat) (P : List (Nat × Nat)) : List Bool :=
  zipWith (fun a b => decide (some a ≠ b)) (P.map (·.1)) (prev :: (P.map (·.1)).map some)

/-- `ranked * discount_sums` after the cumulative sum `c`. -/
def tied (prev : Option Nat) (c : β) (P : List (Nat × Nat)) : List β :=
  zipWith A.mul (P.map R) (overwrite (newRow prev P) (P.map C) (zipWith A.sub (P.map C) (c :: P.map C)))

theorem newRow_cons (prev : Option Nat) (p : Nat × Nat) (P : List (Nat × Nat)) :
    newRow prev (p :: P) = decide (some p.1 ≠ prev) :: newRow (some p.1) P := rfl

theorem tied_cons (prev : Option Nat) (c : β) (p : Nat × Nat) (P : List (Nat × Nat)) :
    tied A R C prev c (p :: P)
      = A.mul (R p) (if decide (some p.1 ≠ prev) then C p else A.sub (C p) c) :: tied A R C (some p.1) (C p) P := rfl

theorem tied_row (k : Nat) (rest : List (Nat × Nat)) :
    ∀ (gs : List Nat) (c : β), ∃ c', tied A R C (some k) c (gs.map (fun e => (k, e)) ++ rest)
      = zipWith A.mul (gs.map fun e => R (k, e))
          (zipWith A.sub (gs.map fun e => C (k, e)) (c :: gs.map fun e => C (k, e))) ++ tied A R C (some k) c' rest := by
  intro gs
  induction gs with
  | nil => intro c; exact ⟨c, rfl⟩
  | cons g gs ih =>
    intro c
    obtain ⟨c', h⟩ := ih (C (k, g))
    refine ⟨c', ?_⟩
    rw [map_cons, cons_append, tied_cons, h]
    simp

theorem places_row (k : Nat) (rest : List (Nat × Nat)) :
    ∀ (gs : List Nat) (i : Nat), places i (newRow (some k) (gs.map (fun e => (k, e)) ++ rest))
      = places (i + gs.length) (newRow (some k) rest) := by
  intro gs
  induction gs with
  | nil => intro i; rfl
  | cons g gs ih =>
    intro i
    rw [map_cons, cons_append, newRow_cons, places]
    simp only [ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false, ih, length_cons]
    congr 1; omega

/-- The groups of the block fall into the rows, each with its own first discount. -/
theorem tied_eq {γ : Type _} (G : γ → List Nat) (S : γ → List β) :
    ∀ (rows : List γ) (k0 i : Nat) (prev : Option Nat) (c : β), (∀ k, prev = some k → k < k0) →
      (∀ r ∈ rows, G r ≠ []) →
      (∀ (i : Nat) r, rows[i]? = some r → S r = zipWith A.mul ((G r).map fun e => R (k0 + i, e))
        (discountSums A.sub ((G r).map fun e => C (k0 + i, e)))) →
      tied A R C prev c (pairsFrom k0 (rows.map G)) = (rows.map S).flatten ∧
        places i (newRow prev (pairsFrom k0 (rows.map G))) = offsets i (rows.map S) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | cons r rows ih =>
    intro k0 i prev c hp full hS
    have hr := hS 0 r (by simp)
    cases hG : G r with
    | nil => exact absurd hG (full r (by simp))
    | cons g gs =>
      have ne : decide (some k0 ≠ prev) = true := by
        rw [decide_eq_true_eq]; intro e; exact Nat.lt_irrefl _ (hp k0 e.symm)
      rw [hG] at hr
      obtain ⟨c', t⟩ := tied_row A R C k0 (pairsFrom (k0+1) (rows.map G)) gs (C (k0, g))
      have next := fun i => ih (k0+1) i (some k0) c' (by rintro k ⟨⟩; omega)
        (fun r hr => full r (mem_cons_of_mem _ hr)) fun i s hs => by
          have := hS (i+1) s (by simpa using hs)
          rwa [show k0 + (i+1) = k0 + 1 + i by omega] at this
      have len : (S r).length = gs.length + 1 := by
        rw [hr]; simp [discountSums, diffs]
      constructor
      · rw [map_cons, pairsFrom, hG, map_cons, cons_append, tied_cons, t, (next 0).1, map_cons, flatten_cons, hr]
        simp [ne, discountSums, diffs]
      · rw [map_cons, pairsFrom, hG, map_cons, cons_append, newRow_cons, places, ne, places_row,
          show i + 1 + gs.length = i + (S r).length by omega, (next _).2]
        rfl
end Tied

/-- What a block holds at place `i` of row `k`: the count of the rank and its gains. -/
theorem block_cells (A : Arith β) (rows : List (Row o n × (Nat → β))) (junk : Nat → Nat)
    {k i : Nat} {r : Row o n × (Nat → β)} (hk : rows[k]? = some r) (hi : i < n) :
    let rank := rankRows (rows.map (·.1)) junk
    let cells := pairs (rows.map fun _ => range n)
    let group := cells.map fun p => (rank.getD p.1 fun _ => 0) p.2 - 1 + p.1 * n
    let ravel := cells.map fun p => ((rows.map (·.2)).getD p.1 fun _ => A.zero) p.2
    group.count (k * n + i) = cellCount r.1 i ∧
      addAt A.add (fun _ => A.zero) group ravel (k * n + i) = cell A r.1 r.2 i := by
  intro rank cells group ravel
  have rank_at : ∀ (i : Nat) (r : Row o n × (Nat → β)), rows[i]? = some r → ∀ e, e < n →
      (rank.getD i fun _ => 0) e = r.1.rank e := by
    intro i s hs e he
    simp only [rank]; rw [rankRows_eq]
    simp [getD_eq_getElem?_getD, hs, he]
  have row_k : ∀ e ∈ range n, ((rank.getD k fun _ => 0) e - 1 + k * n == k * n + i) = (r.1.rank e - 1 == i) := by
    intro e he
    rw [rank_at k r hk e (mem_range.1 he), Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  have only := filter_pairs (fun k' e => (rank.getD k' fun _ => 0) e - 1 + k' * n == k * n + i) k
    (rows.map fun _ => range n) 0 (by
      intro k' c hc hne e he
      simp only [getElem?_map, Option.map_eq_some_iff] at hc
      obtain ⟨s, h', rfl⟩ := hc
      have he := mem_range.1 he
      have p := s.1.rank_pos he
      simp only [Nat.zero_add] at hne ⊢
      rw [rank_at k' s h' e he, beq_eq_false_iff_ne]
      rcases Nat.lt_or_gt_of_ne hne with h | h <;>
        · have := Nat.mul_le_mul_right n h
          rw [Nat.succ_mul] at this; omega)
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, getElem?_map, hk, Option.map_some, Option.getD_some,
    filter_congr row_k] at only
  constructor
  · simp only [group, count, countP_map]
    rw [countP_eq_length_filter]
    simp only [Function.comp_def, cells, only, length_map, cellCount, countP_eq_length_filter]
  · simp only [group, ravel]
    rw [addAt_eq, zip_same, filter_map, map_map]
    simp only [Function.comp_def, cells, only, map_map, cell]
    congr 1
    refine map_congr_left fun e _ => ?_
    simp [getD_eq_getElem?_getD, hk]

theorem Row.cellCount_ne (r : Row o n) {i : Nat} (hi : i < n) : (cellCount r i != 0) = r.isLast i := by
  rw [Bool.eq_iff_iff, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := countP_pos_iff.1 (Nat.pos_of_ne_zero h)
    rw [← beq_iff_eq.1 e]; exact r.at_rank (mem_range.1 hj)
  · intro h
    have g := flatnonzero_index hi h
    obtain ⟨c1, _, c3⟩ := r.flags hi
    have : r.upTo (r.at i) = i + 1 := by
      rcases Nat.lt_or_ge i (r.upTo (r.at i) - 1) with l | l
      · rw [c3 i (Nat.le_refl _) l] at h; contradiction
      · omega
    refine Nat.ne_of_gt (countP_pos_iff.2 ⟨_, mem_range.2 (r.order_lt hi), ?_⟩)
    show (r.upTo (r.at i) - 1 == i) = true
    simp [this]

theorem Row.groups_eq (r : Row o n) : r.groups = (range n).filter fun i => cellCount r i != 0 :=
  filter_congr fun _ hi => (r.cellCount_ne (mem_range.1 hi)).symm

/-- The old gains depend on the scores, not on how the sort leaves ties. -/
theorem oldGains_order (A : Arith β) (dc : Nat → β) {r r' : Row o n} (same : r.score = r'.score)
    (y : Nat → β) (junk junk' : Nat → Nat) (hn : 0 < n) :
    oldGains A dc r y junk = oldGains A dc r' y junk' := by
  have rank : ∀ j, r.rank j = r'.rank j := fun j => by simp only [Row.rank, Row.upTo, same]
  rw [oldGains_eq A dc r y junk hn, oldGains_eq A dc r' y junk' hn, r.groups_eq, r'.groups_eq]
  simp only [cell, cellCount, rank]

/-- Every place of the block is at most once a rank, and the last one always. -/
theorem group_length (rows : List (Row o n × (Nat → β))) (junk : Nat → Nat) (hn : 0 < n) :
    binLength ((pairs (rows.map fun _ => range n)).map fun p =>
      ((rankRows (rows.map (·.1)) junk).getD p.1 fun _ => 0) p.2 - 1 + p.1 * n) = rows.length * n := by
  apply binLength_eq
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
    have inside : ∀ (l : List (Row o n × (Nat → β))) k0, ∀ p ∈ pairsFrom k0 (l.map fun _ => range n),
        k0 ≤ p.1 ∧ p.1 < k0 + l.length ∧ p.2 < n := by
      intro l
      induction l with
      | nil => intro k0 p hp; simp [pairsFrom] at hp
      | cons r l ih =>
        intro k0 p hp
        rw [map_cons, pairsFrom, mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨e, he, rfl⟩ := mem_map.1 hp
          have := mem_range.1 he
          simp; omega
        · have := ih _ p hp
          simp; omega
    obtain ⟨_, h1, h2⟩ := inside rows 0 p hp
    rw [Nat.zero_add] at h1
    have hr : rows[p.1]? = some rows[p.1] := getElem?_eq_getElem h1
    rw [rankRows_eq]
    simp only [getD_eq_getElem?_getD, getElem?_map, hr, Option.map_some, Option.getD_some, h2, ite_true]
    have := (rows[p.1]).1.rank_pos h2
    rw [Nat.add_comm]; exact place_lt h1 (by omega)
  · intro h
    have hK : 0 < rows.length := Nat.pos_of_mul_pos_right h
    have hr : rows[rows.length - 1]? = some rows[rows.length - 1] := getElem?_eq_getElem (by omega)
    generalize rows[rows.length - 1] = r at hr
    have := (block_cells ⟨r.2 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a, fun _ => r.2 0⟩
      rows junk hr (show n - 1 < n by omega)).1
    have e : (rows.length - 1) * n + (n - 1) = rows.length * n - 1 := by
      have := Nat.mul_le_mul_right n (show 1 ≤ rows.length from hK)
      rw [Nat.sub_mul]; omega
    rw [e] at this
    refine count_pos_iff.1 ?_
    rw [this]
    have := r.1.cellCount_ne (show n - 1 < n by omega)
    rw [r.1.isLast_end hn, bne_iff_ne] at this
    omega

theorem discountSums_range (sub : β → β → β) (zero : β) (dc : Nat → β) (first : sub (dc 0) zero = dc 0)
    (m : Nat) : discountSums sub ((range m).map dc)
      = (range m).map fun i => sub (dc i) (if i = 0 then zero else dc (i-1)) := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [range_succ_eq_map]
    simp only [discountSums, diffs, map_cons, map_map, tail_cons, take_succ_cons, take_zero, cons_append,
      nil_append, ite_true, first]
    congr 1
    apply ext_getElem (by simp)
    intro i h1 h2
    cases i <;> simp

theorem gaps_range (m a : Nat) : gaps ((a : Int) - 1) (range' a m) = replicate m 1 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have := ih (a+1)
    rw [show ((a+1 : Nat) : Int) - 1 = (a : Int) by omega] at this
    rw [range'_succ, gaps, this, replicate_succ]; congr 1; omega

/-- **The gains.** Every row of a block gets the sum of the old loop: the same groups of equal
scores, the gains of a group added in the order of the labels, the same discounts, and one sum over
the groups in the same order. The arithmetic is arbitrary, but for two facts that binary64 has: a
number divided by one, and the first discount less zero, stay as they are. They serve the branch for
a block without ties. -/
theorem blockGains_eq (A : Arith β) (dc : Nat → β) (rows : List (Row o n × (Nat → β))) (junk : Nat → Nat)
    (hn : 0 < n) (one : ∀ x, A.div x 1 = x) (first : A.sub (dc 0) A.zero = dc 0) :
    blockGains A dc rows junk = rows.map fun r => A.sum (oldGains A dc r.1 r.2 junk) := by
  have cells := fun k i r hk hi => block_cells A rows junk (k := k) (i := i) (r := r) hk hi
  have width := group_length rows junk hn
  unfold blockGains
  simp only at cells ⊢
  generalize hc : (pairs (rows.map fun _ => range n)).map (fun p =>
    ((rankRows (rows.map (·.1)) junk).getD p.1 fun _ => 0) p.2 - 1 + p.1 * n) = group at cells width ⊢
  rw [width]
  generalize addAt A.add (fun _ => A.zero) group ((pairs (rows.map fun _ => range n)).map fun p =>
    ((rows.map (·.2)).getD p.1 fun _ => A.zero) p.2) = ranked at cells ⊢
  have flag : ∀ k i r, rows[k]? = some r → i < n → (group.count (k * n + i) != 0) = r.1.isLast i := by
    intro k i r hk hi
    rw [(cells k i r hk hi).1, r.1.cellCount_ne hi]
  split
  · next all =>
    have set : ∀ v, v < rows.length * n → (group.count v != 0) = true := by
      have := (length_filter_eq_length_iff (l := range (rows.length * n))
        (p := fun v => group.count v != 0)).1 (by simpa [flatnonzero] using all)
      exact fun v hv => this v (mem_range.2 hv)
    apply ext_getElem (by simp)
    intro k h1 h2
    have hk : k < rows.length := by simpa using h2
    have hr : rows[k]? = some rows[k] := getElem?_eq_getElem hk
    simp only [getElem_map, getElem_range]
    generalize rows[k] = r at hr
    have full : r.1.groups = range n := filter_eq_self.2 fun i hi => by
      have hi := mem_range.1 hi
      rw [← flag k i r hr hi]; exact set _ (place_lt hk hi)
    have single : ∀ i, i < n → cellCount r.1 i = 1 := by
      intro i hi
      have g : r.1.groups[i]? = some i := by rw [full]; simp [hi]
      rw [cellCount, ← r.1.counts_get g, r.1.counts_eq hn, full, range_eq_range', show (-1 : Int) = ((0 : Nat) : Int) - 1 by rfl,
        gaps_range]
      simp [hi]
    rw [oldGains_eq A dc r.1 r.2 junk hn, full, discountSums_range A.sub A.zero dc first]
    congr 1
    apply ext_getElem (by simp)
    intro i h3 h4
    have hi : i < n := by simpa using h3
    simp only [getElem_map, getElem_range, getElem_zipWith, (cells k i r hr hi).2, single i hi, one]
  · have groups : flatnonzero (rows.length * n) (fun v => group.count v != 0)
        = (pairs (rows.map fun r => r.1.groups)).map fun p => p.1 * n + p.2 := by
      have := flat_nonzero (n := n) (fun v => group.count v != 0) (fun r : Row o n × (Nat → β) => r.1.isLast) rows 0
        fun i r hr t ht => by simpa using flag i t r hr ht
      rw [Nat.zero_mul] at this
      rw [flatnonzero, range_eq_range']; exact this
    have small : ∀ p ∈ pairs (rows.map fun r => r.1.groups), p.2 < n := by
      have : ∀ (rows : List (Row o n × (Nat → β))) k0, ∀ p ∈ pairsFrom k0 (rows.map fun r => r.1.groups), p.2 < n := by
        intro rows
        induction rows with
        | nil => intro k0 p hp; simp [pairsFrom] at hp
        | cons r rows ih =>
          intro k0 p hp
          rw [map_cons, pairsFrom, mem_append] at hp
          rcases hp with hp | hp
          · obtain ⟨e, he, rfl⟩ := mem_map.1 hp
            exact mem_range.1 (mem_filter.1 he).1
          · exact ih _ p hp
      exact this rows 0
    have row : ((pairs (rows.map fun r => r.1.groups)).map fun p => p.1 * n + p.2).map (fun v => v / n)
        = (pairs (rows.map fun r => r.1.groups)).map (·.1) := by
      rw [map_map]; exact map_congr_left fun p hp => (place (small p hp)).1
    rw [groups, row]
    have := tied_eq A (fun p => A.div (ranked (p.1 * n + p.2)) (group.count (p.1 * n + p.2)))
      (fun p => dc ((p.1 * n + p.2) % n)) (fun r : Row o n × (Nat → β) => r.1.groups)
      (fun r => oldGains A dc r.1 r.2 junk) rows 0 0 none A.zero (by simp) (fun r _ => by
        have := flatnonzero_index (show n - 1 < n by omega) (r.1.isLast_end hn)
        intro e; rw [Row.groups] at e; simp [e] at this) (by
        intro i r hr
        rw [oldGains_eq A dc r.1 r.2 junk hn]
        have lt : ∀ v ∈ r.1.groups, v < n := fun v hv => mem_range.1 (mem_filter.1 hv).1
        congr 1
        · refine map_congr_left fun v hv => ?_
          simp only [Nat.zero_add, (cells i v r hr (lt v hv)).1, (cells i v r hr (lt v hv)).2]
        · refine congrArg _ (map_congr_left fun v hv => ?_)
          simp only [(place (lt v hv)).2])
    simp only [tied, newRow, map_map] at this
    simp only [map_map, Function.comp_def] at this ⊢
    rw [this.1, this.2, sumRagged_eq]
    · simp [Arith.sum, Function.comp_def]
    · intro s hs e
      obtain ⟨r, _, rfl⟩ := mem_map.1 hs
      rw [oldGains_eq A dc r.1 r.2 junk hn] at e
      have := flatnonzero_index (show n - 1 < n by omega) (r.1.isLast_end hn)
      have : r.1.groups ≠ [] := by intro e; rw [Row.groups] at e; simp [e] at this
      cases hg : r.1.groups with
      | nil => exact this hg
      | cons g gs => simp [hg, discountSums] at e

/-- `aux /= size` in half precision rounds a quotient to binary32 before it goes to binary16, and `np.mean`
does not. That could differ only if binary32 gave the middle `4096*m` of two numbers of binary16 for a quotient that is not
the middle. Here the unit is that of binary32 there, `x` is the sum with its 24 bits, and `k` the number of labels: the
quotient `x/k` is more than half a unit away. The step from this to the rounded results is not proved. -/
theorem quotient_once {m k X e : Nat} (hm : 2048 < m) (hk : 0 < k) (hk' : k ≤ 2047) (hX : X < 2^24)
    (ne : X * 2^e ≠ k * (4096 * m)) :
    k < 2 * (k * (4096 * m) - X * 2^e) + 2 * (X * 2^e - k * (4096 * m)) := by
  have low := Nat.mul_le_mul_left k hm
  rw [Nat.mul_left_comm] at ne ⊢
  generalize k * m = p at *
  rcases Nat.lt_or_ge e 12 with h | h
  · match e, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => omega
  · rw [show e = 12 + (e - 12) by omega, Nat.pow_add, Nat.mul_left_comm] at ne ⊢
    generalize X * 2^(e - 12) = y at *
    omega

/-! Blocks of rows. -/

/-- The loop of `gen_batches`, with `m` turns left. -/
def batchLoop (n b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, start => if start < n then [(start, n)] else []
  | m+1, start =>
    if start + b > n then batchLoop n b m start else (start, start + b) :: batchLoop n b m (start + b)

/-- scikit-learn's `gen_batches(n, b)`, a list of slices. -/
def genBatches (n b : Nat) : List (Nat × Nat) := batchLoop n b (n / b) 0

/-- The slices of a list give the list again, whatever the size of a block. -/
theorem genBatches_cover {γ : Type _} (xs : List γ) (b : Nat) :
    (genBatches xs.length b).flatMap (fun p => (xs.take p.2).drop p.1) = xs := by
  have key : ∀ m start, (batchLoop xs.length b m start).flatMap (fun p => (xs.take p.2).drop p.1)
      = xs.drop start := by
    intro m
    induction m with
    | zero =>
      intro start
      rw [batchLoop]
      split
      · simp
      · rw [drop_eq_nil_of_le (by omega)]; rfl
    | succ m ih =>
      intro start
      rw [batchLoop]
      split
      · exact ih start
      · rw [flatMap_cons, ih, ← drop_append_of_le_length (by simp; omega), take_append_drop]
  exact key _ 0

/-- No slice is longer than a block, also the last one. -/
theorem genBatches_small {n b : Nat} (hb : 0 < b) : ∀ p ∈ genBatches n b, p.2 - p.1 ≤ b := by
  have key : ∀ m start, n < start + (m+1) * b → ∀ p ∈ batchLoop n b m start, p.2 - p.1 ≤ b := by
    intro m
    induction m with
    | zero =>
      intro start h p hp
      rw [batchLoop] at hp
      split at hp <;> simp at hp
      subst hp; simp at h ⊢; omega
    | succ m ih =>
      intro start h p hp
      rw [batchLoop] at hp
      rw [Nat.succ_mul] at h
      split at hp
      · refine ih start ?_ p hp
        have : b ≤ (m+1) * b := Nat.le_mul_of_pos_left b (Nat.succ_pos m)
        omega
      · rcases mem_cons.1 hp with rfl | hp
        · simp
        · exact ih _ (by omega) p hp
  refine key _ 0 ?_
  have := Nat.div_add_mod n b
  have := Nat.mod_lt n hb
  rw [Nat.succ_mul, Nat.mul_comm]; omega

/-- A computation that gives each row its own values can be done block by block. -/
theorem blocks_eq {γ δ : Type _} {f : List γ → List δ} {g : γ → List δ} (each : ∀ l, f l = l.flatMap g)
    (xs : List γ) (b : Nat) :
    (genBatches xs.length b).flatMap (fun p => f ((xs.take p.2).drop p.1)) = xs.flatMap g := by
  conv => rhs; rw [← genBatches_cover xs b]
  rw [flatMap_assoc, flatMap_def, flatMap_def]
  exact congrArg flatten (map_congr_left fun p _ => each _)

/-- **`_dcg_sample_scores`.** `np.concatenate` of the blocks is the list of the old loop. -/
theorem dcg_blocks (A : Arith β) (dc : Nat → β) (rows : List (Row o n × (Nat → β))) (junk : Nat → Nat) (b : Nat)
    (hn : 0 < n) (one : ∀ x, A.div x 1 = x) (first : A.sub (dc 0) A.zero = dc 0) :
    (genBatches rows.length b).flatMap (fun p => blockGains A dc ((rows.take p.2).drop p.1) junk)
      = rows.map fun r => A.sum (oldGains A dc r.1 r.2 junk) := by
  rw [blocks_eq (f := fun l => blockGains A dc l junk) (g := fun r => [A.sum (oldGains A dc r.1 r.2 junk)])
    fun l => by rw [blockGains_eq A dc l junk hn one first, map_eq_flatMap], map_eq_flatMap]

/-- **`label_ranking_loss`.** `loss[block]` for all blocks, one after the other. -/
theorem loss_blocks (rows : List (Row o n × List Nat)) (junk : Nat → Nat) (b : Nat)
    (lt : ∀ r ∈ rows, ∀ e ∈ r.2, e < n) :
    (genBatches rows.length b).flatMap (fun p =>
        (range ((rows.take p.2).drop p.1).length).map (blockLoss ((rows.take p.2).drop p.1) junk))
      = rows.map fun r => oldLoss r.1 r.2 junk := by
  have each : ∀ l : List (Row o n × List Nat), (∀ r ∈ l, r ∈ rows) →
      (range l.length).map (blockLoss l junk) = l.map fun r => oldLoss r.1 r.2 junk := by
    intro l sub
    apply ext_getElem (by simp)
    intro k h1 h2
    have hk : k < l.length := by simpa using h2
    simp only [getElem_map, getElem_range]
    exact blockLoss_eq l junk (fun r hr => lt r (sub r hr)) (getElem?_eq_getElem hk)
  conv => rhs; rw [← genBatches_cover rows b, map_flatMap]
  refine congrArg flatten (map_congr_left fun p _ => ?_)
  exact each _ fun r hr => mem_of_mem_take (mem_of_mem_drop hr)

/-- `_label_ranking_precision` for one block. `avg` divides a sum by a count and gives the result
its type. -/
def blockMeans {δ : Type _} (div : Nat → Nat → β) (total : List β → β) (zero : β) (avg : β → Nat → δ)
    (junk : Nat → Nat) (samples : List (Sample o n)) : List δ :=
  let size := samples.map fun s => s.cols.length
  let aux := blockTerms div junk samples
  let aux := sumRagged total zero aux (zipWith (· - ·) (cumsum 0 size) size)
  zipWith avg aux size

/-- `(L / rank).mean()` in the old loop. -/
def Sample.mean {δ : Type _} (div : Nat → Nat → β) (total : List β → β) (zero : β) (avg : β → Nat → δ)
    (junk : Nat → Nat) (s : Sample o n) : δ :=
  avg (total (zero :: s.terms div junk)) s.cols.length

theorem blockMeans_eq {δ : Type _} (div : Nat → Nat → β) (total : List β → β) (zero : β) (avg : β → Nat → δ)
    (junk : Nat → Nat) (samples : List (Sample o n)) (some_ : ∀ s ∈ samples, s.cols ≠ [])
    (no_nan : ∀ s ∈ samples, ∀ j, j < n → o.nan (s.row.score j) = false) :
    blockMeans div total zero avg junk samples = samples.map (Sample.mean div total zero avg junk) := by
  have len : ∀ s : Sample o n, (s.terms div junk).length = s.cols.length := by simp [Sample.terms]
  have size : (samples.map fun s => s.cols.length) = (samples.map (Sample.terms div junk)).map length := by
    rw [map_map]; exact map_congr_left fun s _ => (len s).symm
  unfold blockMeans
  simp only
  rw [blockTerms_eq div junk samples no_nan, flatMap_def, size, offsets_cumsum, sumRagged_eq]
  · rw [map_map, map_map, zipWith_map_left, zipWith_map_right]
    clear size no_nan some_
    induction samples with
    | nil => rfl
    | cons s t ih =>
      simp only [zipWith_cons_cons, map_cons, Function.comp, len] at ih ⊢
      rw [ih]; rfl
  · intro s hs e
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hs
    exact some_ t ht (length_eq_zero_iff.1 (by rw [← len t, e]; rfl))

/-- The loop over the rows: a row without a relevant label, or with nothing else, gets 1.0, and each
other row takes the `next` value of the blocks. -/
def takeNext {γ δ : Type _} (trivial_ : γ → Bool) (one : δ) : List γ → List δ → List δ
  | [], _ => []
  | x :: t, next => if trivial_ x then one :: takeNext trivial_ one t next else
    match next with
    | [] => []
    | v :: next => v :: takeNext trivial_ one t next

theorem takeNext_eq {γ δ : Type _} (trivial_ : γ → Bool) (one : δ) (g : γ → δ) (xs : List γ) :
    takeNext trivial_ one xs ((xs.filter fun x => !trivial_ x).map g)
      = xs.map fun x => if trivial_ x then one else g x := by
  induction xs with
  | nil => rfl
  | cons x t ih => cases h : trivial_ x <;> simp [takeNext, h, ih]

/-- **`label_ranking_average_precision_score`.** Before the weights, every row has the value of the
old loop, for blocks of any size among the rows that are not trivial. -/
theorem precision_blocks {δ : Type _} (div : Nat → Nat → β) (total : List β → β) (zero : β) (avg : β → Nat → δ)
    (one : δ) (junk : Nat → Nat) (samples : List (Sample o n)) (b : Nat)
    (no_nan : ∀ s ∈ samples, ∀ j, j < n → o.nan (s.row.score j) = false) :
    let trivial_ (s : Sample o n) := s.cols.length == 0 || s.cols.length == n
    let rows := samples.filter fun s => !trivial_ s
    takeNext trivial_ one samples ((genBatches rows.length b).flatMap fun p =>
        blockMeans div total zero avg junk ((rows.take p.2).drop p.1))
      = samples.map fun s => if trivial_ s then one else s.mean div total zero avg junk := by
  intro trivial_ rows
  have : (genBatches rows.length b).flatMap (fun p =>
      blockMeans div total zero avg junk ((rows.take p.2).drop p.1))
      = rows.map (Sample.mean div total zero avg junk) := by
    conv => rhs; rw [← genBatches_cover rows b, map_flatMap]
    refine congrArg flatten (map_congr_left fun p _ => ?_)
    have sub : ∀ s ∈ (rows.take p.2).drop p.1, s ∈ samples ∧ (!trivial_ s) = true := fun s hs =>
      mem_filter.1 (mem_of_mem_take (mem_of_mem_drop hs))
    refine blockMeans_eq div total zero avg junk _ (fun s hs e => ?_) fun s hs => no_nan s (sub s hs).1
    have := (sub s hs).2
    simp [trivial_, e] at this
  rw [this]
  exact takeNext_eq trivial_ one _ samples

/-! Wrong variants. -/

/-- Two labels with one score. -/
def twins : Row (Order.of fun s : Nat => some s) 2 where
  score _ := 5
  order := [0, 1]
  perm := by decide
  sorted := by decide

/-- `_rank_rows` with the first place of a tie in place of the last. -/
def firstRanks (rows : List (Row o n)) (junk : Nat → Nat) : List (Nat → Nat) :=
  let is_last p := (rows[p / n]?.map fun r => r.isLast (p % n)).getD true
  let last := flatnonzero (rows.length * n) is_last
  let ranks := repeats (zipWith (fun p g => p % n + 2 - g) last (gaps (-1) last)) (gaps (-1) last)
  rows.zipIdx.map fun (r, k) => put junk r.order ((ranks.drop (k * n)).take n)

/-- The rank `"min"` of a tie is another one, and so is the precision: 1/1 in place of 1/2. -/
theorem first_rank_differs :
    (rankRows [twins] id).map (· 0) = [2] ∧ (firstRanks [twins] id).map (· 0) = [1] := by decide

/-- The tied row with label 0 as the only relevant one. -/
def twinSample : Sample (Order.of fun s : Nat => some s) 2 where
  row := twins
  cols := [0]
  lt := by decide
  sub := ⟨fun _ => 5, [0], by decide, by decide⟩
  sub_score := by intro t h; rfl

theorem twin_terms : blockTerms Prod.mk id [twinSample, twinSample] = [(1, 2), (1, 2)] ∧
    twinSample.terms Prod.mk id = [(1, 2)] := by decide

/-- Whole numbers, with an addition that shows its order. -/
def shown : Arith Nat where
  zero := 0
  add a b := 2 * a + b
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  total := (·.foldl (· + ·) 0)

/-- Groups by place in the sorted row, as if there were no ties: each gain gets its own discount. -/
def gainsByPlace (A : Arith β) (dc : Nat → β) (r : Row o n) (y : Nat → β) : List β :=
  zipWith A.mul (r.order.map y) (discountSums A.sub ((range n).map dc))

/-- Gains 4 and 0 for two equal scores, with the discounts 3 and 1. The sum by place depends on how the
sort leaves the tie, and neither order gives the right one. -/
theorem by_place_differs :
    let other : Row (Order.of fun s : Nat => some s) 2 := ⟨fun _ => 5, [1, 0], by decide, by decide⟩
    let dc i := [3, 4].getD i 0
    let y i := [4, 0].getD i 0
    let A : Arith Nat := { shown with add := (· + ·) }
    blockGains A dc [(twins, y)] id = [8] ∧ (gainsByPlace A dc twins y).sum = 12 ∧
      (gainsByPlace A dc other y).sum = 4 := by
  decide

/-- With an addition that is not commutative, the gains of a tie in the other order give another sum. -/
theorem order_differs :
    let dc i := [2, 4].getD i 0
    blockGains shown dc [(twins, fun i => [2, 0].getD i 0)] id = [8] ∧
      blockGains shown dc [(twins, fun i => [0, 2].getD i 0)] id = [4] := by decide

/-- A NaN is a tie of every other NaN and of no number. -/
theorem nan_ranks :
    let r : Row (Order.of id) 3 := ⟨fun i => [none, some 7, none].getD i none, [1, 2, 0], by decide, by decide⟩
    (rankRows [r] id).map (fun f => [f 0, f 1, f 2]) = [[3, 1, 3]] := by decide

end AsIf.Optimizations.BlockRanking
