import AsIf.Optimizations.PackedKey

/-!
Sorts by several nullable keys in cuDF: the words of the kernels give the order of
libcudf's own comparator, each key with its own direction and its own place for nulls.

The comparator is written from the source of libcudf 26.12: `null_compare` and
`relational_compare` (`detail/row_operator/common_utils.cuh`), the loop over the columns
(`primitive_lexicographic.cuh` and `lexicographic.cuh`) and `ordering` of the Python layer
(`_internals/sorting.py`). There `null_order` is relative to the ascending order: descending
turns the nulls round too, and `ordering` makes up for it. The words are written from
`KERNELS`, `Lab.word`, `Lab.orders_by` and `Lab.order` in `benchmarks/cudf_sorts/batch.py`.

- `sort_values_eq`: for every list of keys, floats with or without nulls and signed integers
  without, of a width or of twice that width, the chain of radix sorts is the stable sort by
  the comparator. `ties_in_order`: equal rows keep the order of the input.
- `free_iff`: 0 and the largest word are free exactly if `inf + 1 < 2^n`.
  `infinity_ties_nan`: NaN stands above infinity only if `inf + 2 < 2^n` (`Fits.room`).
- `no_word_for_null`: integers with nulls do not fit in a word of their own width.
- `release_pair`: the release's sort of one float key, by a pair with the row number of a NaN,
  is the same stable sort, for both directions.
- Wrong variants differ: `late_null_differs`, `largest_nan_differs`, `int_null_differs`,
  `ignored_offset_differs`.

Scope: rows are natural numbers, and `mergeSort` stands for the stable sorts of CUB and
Thrust. Not covered: those sorts, the 32-bit row numbers, sliced columns (the kernels leave
them to the release), unsigned, narrow, boolean, time and decimal keys (also left to it), the
C++ and Python around this, and that this text is what the compiler reads.
-/

namespace AsIf.Optimizations.NullableKey

open List SortChain PackedKey

variable {n w : Nat}

/-! ### The comparator of the release -/

inductive NullOrder where
  | after
  | before
  deriving DecidableEq

inductive NaPosition where
  | first
  | last
  deriving DecidableEq

/-- `null_compare`. -/
def nullCompare (lhsNull rhsNull : Bool) (p : NullOrder) : Ordering :=
  if lhsNull && rhsNull then .eq
  else if lhsNull then if p = .before then .lt else .gt
  else if rhsNull then if p = .after then .lt else .gt
  else .eq

/-- `compare_elements`, with the `<` of the type. -/
def compareElements {β : Type _} (less : β → β → Bool) (lhs rhs : β) : Ordering :=
  if less lhs rhs then .lt else if less rhs lhs then .gt else .eq

def isnan (f : Format) (b : BitVec w) : Bool := decide (f.inf < b.toNat % f.sign)

/-- `relational_compare` of two floats. -/
def relationalCompare (f : Format) (lhs rhs : BitVec w) : Ordering :=
  if isnan f lhs && isnan f rhs then .eq
  else if isnan f rhs then .lt
  else if isnan f lhs then .gt
  else compareElements (fun a b => Ordered.ordLt f a.toNat b.toNat) lhs rhs

/-- The type of a key of `n+1` bits. -/
inductive Kind (n : Nat) where
  | float (f : Format) (inf : BitVec (n+1))
  | int

def Kind.compare : Kind n → BitVec (n+1) → BitVec (n+1) → Ordering
  | .float f _ => relationalCompare f
  | .int => compareElements BitVec.slt

/-- A key: its words, its null mask or a null pointer, `ascending` and `na_position`. -/
structure Column (n : Nat) where
  kind : Kind n
  x : Nat → BitVec (n+1)
  mask : Option (Nat → BitVec 32)
  asc : Bool
  na : NaPosition

/-- `bit_is_set`. -/
def bitIsSet (mask : Nat → BitVec 32) (i : Nat) : Bool := mask (i / 32) &&& 1#32 <<< (i % 32) ≠ 0

/-- `is_valid` of a column that starts at row 0. -/
def isValid (mask : Option (Nat → BitVec 32)) (i : Nat) : Bool :=
  match mask with
  | none => true
  | some m => bitIsSet m i

/-- A row as cuDF sees it. What stands under a null is not part of it. -/
def Column.cell (c : Column n) (i : Nat) : Option (BitVec (n+1)) :=
  if isValid c.mask i then some (c.x i) else none

/-- One turn of the loop over the columns, before the direction. -/
def cellCompare (k : Kind n) (p : NullOrder) : Option (BitVec (n+1)) → Option (BitVec (n+1)) → Ordering
  | some a, some b => k.compare a b
  | a, b => nullCompare a.isNone b.isNone p

/-- The direction. It turns the nulls round as well. -/
def turn (asc : Bool) (s : Ordering) : Ordering := if asc then s else if s = .lt then .gt else .lt

/-- `ordering` in the Python layer. The third branch of the source raises for other strings. -/
def ordering (asc : Bool) (na : NaPosition) : NullOrder :=
  if asc ^^ decide (na = .first) then .after else .before

/-- A key of the width of a word, or of twice that width. -/
inductive Key (n : Nat) where
  | narrow (c : Column n)
  | wide (c : Column (n+1+n))

def Key.asc : Key n → Bool
  | .narrow c => c.asc
  | .wide c => c.asc

def Column.state (c : Column n) (l r : Nat) : Ordering :=
  cellCompare c.kind (ordering c.asc c.na) (c.cell l) (c.cell r)

def Key.state : Key n → Nat → Nat → Ordering
  | .narrow c => c.state
  | .wide c => c.state

/-- `row_lexicographic_comparator`. -/
def rowCompare : List (Key n) → Nat → Nat → Ordering
  | [], _, _ => .eq
  | k :: ks, l, r =>
    let state := k.state l r
    if state = .eq then rowCompare ks l r else turn k.asc state

/-- `less_comparator`. -/
def less (ks : List (Key n)) (l r : Nat) : Bool := decide (rowCompare ks l r = .lt)

/-- `stable_sorted_order`: the stable sort of the row numbers by `less`. -/
def release (rows : Nat) (ks : List (Key n)) : List Nat :=
  (range rows).mergeSort fun a b => !less ks b a

/-- `simple_comparator`, which sorts a single column with nulls. -/
def simpleLess (c : Column n) (l r : Nat) : Bool :=
  decide (c.state l r = if c.asc then .lt else .gt)

theorem simple_less (c : Column n) (l r : Nat) : simpleLess c l r = less [.narrow c] l r := by
  have (asc : Bool) (s : Ordering) : decide (s = if asc then .lt else .gt)
      = decide ((if s = .eq then .eq else turn asc s) = .lt) := by cases asc <;> cases s <;> rfl
  exact this ..

/-! ### The kernels -/

/-- `valid`. -/
def valid (mask : Option (Nat → BitVec 32)) (i : Nat) : Bool :=
  match mask with
  | none => true
  | some m => m (i >>> 5) >>> (i &&& 31) &&& 1#32 ≠ 0

/-- `keys`. -/
def keys (inf : BitVec (n+1)) (x : Nat → BitVec (n+1)) (mask : Option (Nat → BitVec 32))
    (null flip : BitVec (n+1)) (i : Nat) : BitVec (n+1) :=
  if valid mask i then floatKey inf (x i) ^^^ flip else null

/-- `ikeys`. It has no mask. -/
def ikeys (x : Nat → BitVec w) (flip : BitVec w) (i : Nat) : BitVec w := x i ^^^ flip

/-- `Lab.word`. -/
def Column.word (c : Column n) : Nat → BitVec (n+1) :=
  let ones := BitVec.allOnes (n+1)
  let flip := if c.asc then 0 else ones
  match c.kind with
  | .float _ inf => keys inf c.x c.mask (if c.na = .last then ones else 0) flip
  | .int => ikeys c.x (sign n ^^^ flip)

/-- A column of words, on 4 or 8 bytes in the program. -/
inductive Word (w : Nat) where
  | narrow (x : Nat → BitVec w)
  | wide (x : Nat → BitVec (w+w))

def Word.at : Word w → Nat → Nat
  | .narrow x, i => (x i).toNat
  | .wide x, i => (x i).toNat

def Key.word : Key n → Word (n+1)
  | .narrow c => .narrow c.word
  | .wide c => .wide c.word

/-- The loop that fills `parts`. The words come from the last to the first. -/
def parts : List (Word w) → List (Word w)
  | .narrow lo :: .narrow hi :: rest => .wide (fun i => beside (hi i) (lo i)) :: parts rest
  | x :: rest => x :: parts rest
  | [] => []

/-- `take` of a column of words by a list of rows. -/
def Word.take (order : List Nat) : Word w → Word w
  | .narrow x => .narrow fun i => x (order.getD i 0)
  | .wide x => .wide fun i => x (order.getD i 0)

/-- `Lab.order`: the stable argsort of a column of unsigned words. -/
def argsort (rows : Nat) (x : Word w) : List Nat := (range rows).mergeSort (byWord x.at)

/-- `Lab.orders_by`. -/
def ordersBy (rows : Nat) (words : List (Word w)) : List Nat :=
  match parts words.reverse with
  | [] => range rows
  | p :: ps => ps.foldl (fun order x => (argsort rows (x.take order)).map (order.getD · 0)) (argsort rows p)

/-! ### Both read the same bit -/

theorem valid_eq (mask : Option (Nat → BitVec 32)) (i : Nat) : valid mask i = isValid mask i := by
  cases mask with
  | none => rfl
  | some m =>
    have low : i &&& 31 = i % 32 := Nat.and_two_pow_sub_one_eq_mod i 5
    have high : i >>> 5 = i / 32 := Nat.shiftRight_eq_div_pow i 5
    have small : i % 32 < 32 := Nat.mod_lt _ (by decide)
    have one : BitVec.twoPow 32 (i % 32) ≠ 0 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_twoPow_of_lt small] at this
      exact Nat.ne_of_gt (Nat.two_pow_pos _) this
    simp only [valid, isValid, bitIsSet, low, high]
    rw [← BitVec.twoPow_eq, BitVec.and_twoPow, BitVec.and_one_eq_setWidth_ofBool_getLsbD,
      BitVec.getLsbD_ushiftRight, Nat.add_zero]
    cases (m (i / 32)).getLsbD (i % 32)
    · simp
    · simpa using one

/-- The word of a null comes from the mask alone, whatever stands under it. -/
theorem hidden_value (inf : BitVec (n+1)) (x y : Nat → BitVec (n+1)) (mask : Option (Nat → BitVec 32))
    (null flip : BitVec (n+1)) (same : ∀ i, isValid mask i → x i = y i) :
    keys inf x mask null flip = keys inf y mask null flip := by
  funext i
  simp only [keys, valid_eq]
  split
  · next h => rw [same i h]
  · rfl

/-! ### One key -/

theorem isnan_iff {f : Format} {x : BitVec w} (h : x.toNat < 2 * f.sign) :
    isnan f x = decide (Ordered.word f x.toNat = 0) := by
  by_cases nan : f.inf < x.toNat % f.sign
  · simp [isnan, nan, Ordered.word_nan nan]
  · have : Ordered.word f x.toNat ≠ 0 := by
      rw [Ordered.word_of_nonnan f h (Nat.le_of_not_gt nan)]
      unfold Ordered.signed Ordered.zero
      split <;> omega
    simp [isnan, nan, this]

/-- The order of cuDF on the ranks of two floats, with 0 for NaN. -/
def rankCompare (a b : Nat) : Ordering :=
  if a = 0 ∧ b = 0 then .eq else if b = 0 then .lt else if a = 0 then .gt
  else if a < b then .lt else if b < a then .gt else .eq

theorem rank_ge (a b : Nat) : rankCompare b a ≠ .gt ↔ a = 0 ∨ b ≠ 0 ∧ b ≤ a := by
  unfold rankCompare
  repeat' split
  all_goals simp <;> omega

theorem relational_rank {f : Format} {x y : BitVec w} (hx : x.toNat < 2 * f.sign)
    (hy : y.toNat < 2 * f.sign) :
    relationalCompare f x y = rankCompare (Ordered.word f x.toNat) (Ordered.word f y.toNat) := by
  have all (a b : Nat) : (if (decide (a = 0) && decide (b = 0)) = true then Ordering.eq
      else if decide (b = 0) = true then .lt else if decide (a = 0) = true then .gt
      else if decide (0 < a ∧ a < b) = true then .lt
      else if decide (0 < b ∧ b < a) = true then .gt else .eq) = rankCompare a b := by
    simp only [rankCompare, Bool.and_eq_true, decide_eq_true_eq]
    repeat' split
    all_goals first | rfl | omega
  simp only [relationalCompare, isnan_iff hx, isnan_iff hy, compareElements, Ordered.ordLt]
  exact all ..

theorem rank_swap (a b : Nat) : rankCompare b a = (rankCompare a b).swap := by
  unfold rankCompare
  repeat' split
  all_goals first | rfl | omega

theorem rank_le (a b : Nat) : rankCompare b a ≠ .lt ↔ b = 0 ∨ a ≠ 0 ∧ a ≤ b := by
  unfold rankCompare
  repeat' split
  all_goals simp <;> omega

/-- What the kernels need from the type of a key. -/
def Kind.Ok : Kind n → Prop
  | .float f inf => Fits f inf
  | .int => True

/-- `sort_limit`: an integer key has no nulls. -/
def Column.Admitted (c : Column n) : Prop := c.kind.Ok ∧ (c.kind = .int → c.mask = none)

theorem Fits.bound {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (x : BitVec (n+1)) :
    x.toNat < 2 * f.sign := by
  have := x.isLt
  rw [Nat.pow_succ, ← h.sign] at this
  omega

theorem compare_swap {k : Kind n} (ok : k.Ok) (a b : BitVec (n+1)) :
    k.compare b a = (k.compare a b).swap := by
  cases k with
  | float f inf =>
    simp only [Kind.compare]
    rw [relational_rank (Fits.bound ok _) (Fits.bound ok _),
      relational_rank (Fits.bound ok _) (Fits.bound ok _), rank_swap]
  | int =>
    simp only [Kind.compare, compareElements, BitVec.slt, decide_eq_true_eq]
    repeat' split
    all_goals first | rfl | omega

theorem cell_swap {k : Kind n} (ok : k.Ok) (p : NullOrder) (a b : Option (BitVec (n+1))) :
    cellCompare k p b a = (cellCompare k p a b).swap := by
  cases a <;> cases b
  case some.some => exact compare_swap ok ..
  all_goals cases p <;> rfl

/-- The word of a row, in PackedKey's terms, against the comparator. All flags are free. -/
theorem cell_order {k : Kind n} (ok : k.Ok) {key : BitVec (n+1) → BitVec (n+1)}
    (order : ∀ x y, (key x).toNat ≤ (key y).toNat ↔ k.compare y x ≠ .lt)
    (free : ∀ x, 0 < (key x).toNat ∧ (key x).toNat < 2^(n+1) - 1)
    (asc : Bool) (na : NaPosition) (a b : Option (BitVec (n+1))) :
    decide ((cell key asc (na = .last) a).toNat ≤ (cell key asc (na = .last) b).toNat)
      = decide (cellCompare k (ordering asc na) b a = .eq
          ∨ turn asc (cellCompare k (ordering asc na) b a) ≠ .lt) := by
  rw [cell_le (le := fun x y => decide (k.compare y x ≠ .lt)) (by simpa using order) free]
  cases a <;> cases b
  case some.some x y =>
    have both (s t : Ordering) (h : t = s.swap) : (if asc then decide (t ≠ .lt) else decide (s ≠ .lt))
        = decide (t = .eq ∨ turn asc t ≠ .lt) := by subst h; cases asc <;> cases s <;> rfl
    exact both _ _ (compare_swap ok x y)
  all_goals cases asc <;> cases na <;> rfl

theorem float_order {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (x y : BitVec (n+1)) :
    (floatKey inf x).toNat ≤ (floatKey inf y).toNat ↔ relationalCompare f y x ≠ .lt := by
  rw [floatKey_le h, relational_rank (Fits.bound h _) (Fits.bound h _), rank_le, floatLe,
    decide_eq_true_eq]

theorem int_order (x y : BitVec (n+1)) :
    compareElements BitVec.slt y x ≠ .lt ↔ x.toInt ≤ y.toInt := by
  simp only [compareElements, BitVec.slt, decide_eq_true_eq]
  repeat' split
  all_goals simp <;> omega

/-- The unsigned order of the words of a key is the order of the comparator, with its flags. -/
theorem column_order {c : Column n} (h : c.Admitted) (a b : Nat) :
    decide ((c.word a).toNat ≤ (c.word b).toNat)
      = decide (c.state b a = .eq ∨ turn c.asc (c.state b a) ≠ .lt) := by
  obtain ⟨kind, x, mask, asc, na⟩ := c
  obtain ⟨ok, plain⟩ := h
  cases kind with
  | float f inf =>
    have word (i : Nat) : Column.word ⟨.float f inf, x, mask, asc, na⟩ i
        = cell (floatKey inf) asc (na = .last) (Column.cell ⟨.float f inf, x, mask, asc, na⟩ i) := by
      simp only [Column.word, keys, Column.cell, valid_eq]
      cases isValid mask i <;> simp [cell]
    rw [word, word]
    exact cell_order (k := .float f inf) ok (float_order ok) (floatKey_free ok) ..
  | int =>
    obtain rfl : mask = none := plain rfl
    have down (z : BitVec (n+1)) : z ^^^ (sign n ^^^ BitVec.allOnes (n+1)) = ~~~intKey z := by
      rw [← BitVec.xor_assoc, BitVec.xor_allOnes, intKey]
    have up (z : BitVec (n+1)) : z ^^^ (sign n ^^^ 0) = intKey z := by
      rw [show sign n ^^^ (0 : BitVec (n+1)) = sign n from BitVec.xor_zero, intKey]
    rw [decide_eq_decide]
    cases asc
    · have flip (s t : Ordering) (h : t = s.swap) : s ≠ .lt ↔ t = .eq ∨ turn false t ≠ .lt := by
        subst h; cases s <;> simp [turn]
      change (x a ^^^ (sign n ^^^ BitVec.allOnes (n+1))).toNat ≤ (x b ^^^ (sign n ^^^ BitVec.allOnes (n+1))).toNat ↔ _
      rw [down, down, not_le, intKey_le, ← int_order]
      exact flip _ _ (compare_swap (k := .int) trivial (x a) (x b))
    · have same (t : Ordering) : t ≠ .lt ↔ t = .eq ∨ turn true t ≠ .lt := by
        cases t <;> simp [turn]
      change (x a ^^^ (sign n ^^^ 0)).toNat ≤ (x b ^^^ (sign n ^^^ 0)).toNat ↔ _
      rw [up, up, intKey_le, ← int_order]
      exact same _

/-! ### All keys -/

def Key.Admitted : Key n → Prop
  | .narrow c => c.Admitted
  | .wide c => c.Admitted

/-- The order of one key: row `b` does not stand before row `a`. -/
def Key.le (k : Key n) (a b : Nat) : Bool :=
  decide (k.state b a = .eq ∨ turn k.asc (k.state b a) ≠ .lt)

theorem key_order {k : Key n} (h : k.Admitted) : byWord k.word.at = k.le := by
  funext a b
  cases k with
  | narrow c => exact column_order h a b
  | wide c => exact column_order (c := c) h a b

theorem state_swap {k : Key n} (h : k.Admitted) (a b : Nat) : k.state b a = (k.state a b).swap := by
  cases k with
  | narrow c => exact cell_swap h.1 ..
  | wide c => exact cell_swap (k := c.kind) h.1 ..

/-- The loop over the columns is the lexicographic order of the keys. -/
theorem row_lex {ks : List (Key n)} (h : ∀ k ∈ ks, k.Admitted) (a b : Nat) :
    lexAll (ks.map Key.le) a b = !less ks b a := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ih := ih fun k m => h k (mem_cons_of_mem _ m)
    have step (asc : Bool) (s t rest : Ordering) (h : t = s.swap) :
        (decide (s = .eq ∨ turn asc s ≠ .lt)
          && (!decide (t = .eq ∨ turn asc t ≠ .lt) || !decide (rest = .lt)))
          = !decide ((if s = .eq then rest else turn asc s) = .lt) := by
      subst h; cases asc <;> cases s <;> cases rest <;> rfl
    rw [map_cons, lexAll, SortChain.lex, ih]
    exact step _ _ _ _ (state_swap (h k (by simp)) b a)

theorem beside_order (hi lo : Nat → BitVec w) :
    byWord (Word.wide fun i => beside (hi i) (lo i)).at
      = lex (byWord (Word.narrow hi).at) (byWord (Word.narrow lo).at) := by
  funext i j
  rw [Bool.eq_iff_iff]
  simp only [byWord, SortChain.lex, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [Word.at, beside_toNat, side_by_side (BitVec.isLt (lo i)) (BitVec.isLt (lo j))]
  omega

/-- Two neighbours of one width in one word: the same order, whatever stands beside them. -/
theorem lexAll_parts (ws : List (Word w)) :
    lexAll ((parts ws).reverse.map (byWord ·.at)) = lexAll (ws.reverse.map (byWord ·.at)) := by
  fun_induction parts ws with
  | case1 lo hi rest ih =>
    have pair : lexAll [byWord (Word.wide fun i => beside (hi i) (lo i)).at]
        = lexAll [byWord (Word.narrow hi).at, byWord (Word.narrow lo).at] := by
      rw [lexAll, lexAll, lexAll, lexAll, lexAll, beside_order, lex_assoc]
    rw [reverse_cons, reverse_cons, reverse_cons, append_assoc, map_append, map_append,
      lexAll_append, lexAll_append, ih]
    exact congrArg _ pair
  | case2 x rest _ ih => simp only [reverse_cons, map_append, lexAll_append, ih]
  | case3 => rfl

theorem map_getD_range (l : List Nat) : (range l.length).map (l.getD · 0) = l := by
  refine ext_getElem (by simp) fun i _ h => ?_
  simp [getD_eq_getElem?_getD, h]

/-- An argsort of the words in the order so far, and that order taken by it, is one more stable
sort of the order so far. -/
theorem argsort_take (x : Word w) (order : List Nat) :
    (argsort order.length (x.take order)).map (order.getD · 0) = order.mergeSort (byWord x.at) := by
  rw [argsort, map_mergeSort (s := byWord x.at), map_getD_range]
  intro a _ b _
  cases x <;> rfl

theorem loop_eq {rows : Nat} (ps : List (Word w)) {order : List Nat} (h : order.length = rows) :
    ps.foldl (fun order x => (argsort rows (x.take order)).map (order.getD · 0)) order
      = ps.foldl (fun order x => order.mergeSort (byWord x.at)) order := by
  induction ps generalizing order with
  | nil => rfl
  | cons p ps ih =>
    subst h
    rw [foldl_cons, foldl_cons, argsort_take]
    exact ih (length_mergeSort _)

theorem ordersBy_eq (rows : Nat) (words : List (Word w)) :
    ordersBy rows words = (range rows).mergeSort (lexAll (words.map (byWord ·.at))) := by
  have chain := chain_eq_lexsort ((parts words.reverse).reverse.map (byWord ·.at))
    (by simp only [mem_map]; rintro _ ⟨x, _, rfl⟩; exact preorder_key _) (nodup_range (n := rows))
  rw [lexAll_parts, reverse_reverse, foldr_map, foldr_reverse] at chain
  rw [← chain, ordersBy]
  split
  · next h => rw [h]; rfl
  · next p ps h =>
    rw [h, foldl_cons, loop_eq ps (by simp [argsort])]
    rfl

theorem words_order {ks : List (Key n)} (h : ∀ k ∈ ks, k.Admitted) :
    (ks.map Key.word).map (byWord ·.at) = ks.map Key.le := by
  rw [map_map]
  exact map_congr_left fun k m => key_order (h k m)

/-- **The words of the kernels sort as the release does**: any number of keys, each a float with
or without nulls or a signed integer without, with its own direction and place for nulls. -/
theorem sort_values_eq (rows : Nat) {ks : List (Key n)} (h : ∀ k ∈ ks, k.Admitted) :
    ordersBy rows (ks.map Key.word) = release rows ks := by
  rw [ordersBy_eq, release, words_order h]
  exact congrArg _ (funext fun a => funext fun b => row_lex h a b)

theorem range_pair {i j rows : Nat} (lt : i < j) (hj : j < rows) : [i, j] <+ range rows := by
  rcases pair_sublist_of_mem (mem_range.2 (Nat.lt_trans lt hj)) (mem_range.2 hj) (Nat.ne_of_lt lt)
    with h | h
  · exact h
  · have := pairwise_lt_range.sublist h
    simp at this
    omega

/-- A row passes an earlier one only if it is less. So ties stay as they came, for both
directions: two nulls, two NaNs of any sign and payload, or -0 and +0. -/
theorem ties_in_order {rows i j : Nat} {ks : List (Key n)} (h : ∀ k ∈ ks, k.Admitted) (lt : i < j)
    (hj : j < rows) (tie : less ks j i = false) : [i, j] <+ ordersBy rows (ks.map Key.word) := by
  have pre : Preorder (lexAll (ks.map Key.le)) := preorder_lexAll (by
    simp only [mem_map]; rintro _ ⟨k, m, rfl⟩; rw [← key_order (h k m)]; exact preorder_key _)
  rw [ordersBy_eq, words_order h]
  refine pair_sublist_mergeSort pre.trans pre.total ?_ (range_pair lt hj)
  rw [row_lex h, tie]; rfl

/-- The floats of the kernels. The program has `n = 31`. -/
theorem admitted32 (x : Nat → BitVec 32) (mask : Option (Nat → BitVec 32)) (asc : Bool)
    (na : NaPosition) :
    (Key.narrow (n := 31) ⟨.float Format.binary32 0x7F800000, x, mask, asc, na⟩).Admitted :=
  ⟨fits32, nofun⟩

theorem admitted64 (x : Nat → BitVec 64) (mask : Option (Nat → BitVec 32)) (asc : Bool)
    (na : NaPosition) :
    (Key.wide (n := 31) ⟨.float Format.binary64 0x7FF0000000000000, x, mask, asc, na⟩).Admitted :=
  ⟨fits64, nofun⟩

/-- The program's own widths: an f32 key with nulls, an i32 key and an f64 key with nulls. The first
two share a word of 64 bits. Each has its own flags. -/
example (x y : Nat → BitVec 32) (z : Nat → BitVec 64) (m m' : Nat → BitVec 32) (up up' up'' : Bool)
    (na na' na'' : NaPosition) (rows : Nat) :
    let keys : List (Key 31) := [.narrow ⟨.float Format.binary32 0x7F800000, x, some m, up, na⟩,
      .narrow ⟨.int, y, none, up', na'⟩, .wide ⟨.float Format.binary64 0x7FF0000000000000, z, some m', up'', na''⟩]
    ordersBy rows (keys.map Key.word) = release rows keys := by
  refine sort_values_eq rows fun k m => ?_
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact admitted32 ..
  · exact ⟨trivial, fun _ => rfl⟩
  · exact admitted64 ..

/-! ### NaN, zeros and the free words -/

theorem zeros_tie (inf : BitVec (n+1)) : floatKey inf 0 = floatKey inf (sign n) := by
  simp [floatKey]

theorem nans_tie {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) {x y : BitVec (n+1)}
    (hx : isnan f x) (hy : isnan f y) : floatKey inf x = floatKey inf y := by
  simp only [isnan, decide_eq_true_eq] at hx hy
  apply BitVec.eq_of_toNat_eq
  simp only [floatKey_toNat h, Ordered.word_nan hx, Ordered.word_nan hy]

/-- A NaN stands behind every number, infinity too, and before every number for descending. -/
theorem nan_above {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) {x y : BitVec (n+1)}
    (nan : isnan f x) (number : isnan f y = false) :
    (floatKey inf y).toNat < (floatKey inf x).toNat
      ∧ (~~~floatKey inf x).toNat < (~~~floatKey inf y).toNat := by
  have lt : (floatKey inf y).toNat < (floatKey inf x).toNat := by
    rw [← Nat.not_le, float_order h]
    simp [relationalCompare, nan, number]
  refine ⟨lt, ?_⟩
  rw [← Nat.not_le, not_le]
  exact Nat.not_le.2 lt

/-- The word of any float, for any `inf`. -/
theorem floatKey_nat (inf b : BitVec (n+1)) :
    (floatKey inf b).toNat =
      if b.toNat % 2^n = 0 then 2^n
      else if inf.toNat < b.toNat % 2^n then 2^(n+1) - 2
      else if 2^n ≤ b.toNat then 2^(n+1) - 1 - b.toNat else 2^n + b.toNat := by
  have zero : b &&& ~~~sign n = 0 ↔ b.toNat % 2^n = 0 := by
    rw [← low_toNat]; exact ⟨fun z => by rw [z]; rfl, fun z => BitVec.eq_of_toNat_eq z⟩
  have one : (1 : BitVec (n+1)).toNat = 1 :=
    Nat.mod_eq_of_lt (Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega) : 2 ≤ 2^(n+1))
  simp only [floatKey, zero, BitVec.lt_def, low_toNat, high_iff]
  split
  · exact sign_toNat
  split
  · rw [BitVec.toNat_not, one]; omega
  split
  · exact BitVec.toNat_not
  · next h => exact or_toNat (Nat.lt_of_not_ge h)

/-- 0 and the largest word are free for the nulls exactly if there is a word above infinity.
Without it the word of one of all bits is a number, and it ties with a null. -/
theorem free_iff (inf : BitVec (n+1)) :
    (∀ b, 0 < (floatKey inf b).toNat ∧ (floatKey inf b).toNat < 2^(n+1) - 1) ↔ inf.toNat + 1 < 2^n := by
  have pos := Nat.two_pow_pos n
  have twice : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro free
    have := free (BitVec.allOnes (n+1))
    have rest : (2 * 2^n - 1) % 2^n = 2^n - 1 := by
      rw [show 2 * 2^n - 1 = 2^n - 1 + 2^n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [floatKey_nat, BitVec.toNat_allOnes, twice, rest] at this
    repeat' split at this
    all_goals omega
  · intro small b
    have := b.isLt
    have split := Nat.div_add_mod b.toNat (2^n)
    have rest := Nat.mod_lt b.toNat pos
    rw [floatKey_nat]
    rw [twice] at *
    split
    · omega
    split
    · omega
    split
    · next h =>
      have : b.toNat % 2^n = b.toNat - 2^n := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · next h =>
      rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)] at *
      omega

/-- The rest of `Fits.room`: with one word above infinity its key is the key of infinity. -/
theorem infinity_ties_nan {inf b : BitVec (n+1)} (h : inf.toNat + 2 = 2^n)
    (nan : inf.toNat < b.toNat % 2^n) : floatKey inf inf = floatKey inf b := by
  apply BitVec.eq_of_toNat_eq
  rw [floatKey_nat, floatKey_nat, Nat.mod_eq_of_lt (by omega : inf.toNat < 2^n),
    show 2^(n+1) = 2 * 2^n by rw [Nat.pow_succ, Nat.mul_comm]]
  split <;> repeat' split
  all_goals omega

/-- One byte with infinity at the largest word: -infinity gets the word of a null that comes
first, +infinity that of a null that comes last. -/
theorem no_room_ties : floatKey (n := 7) 0x7F 0xFF = 0 ∧ floatKey (n := 7) 0x7F 0x7F = BitVec.allOnes 8 := by
  decide

/-! ### Integers with nulls -/

/-- A type that uses all words has none for a null: two different cells get the same word,
whatever the words are. -/
theorem no_word_for_null (word : Option (BitVec w) → BitVec w) : ∃ a b, a ≠ b ∧ word a = word b := by
  refine Classical.byContradiction fun none_equal => ?_
  have inj (a b) (ne : a ≠ b) : (word a).toNat ≠ (word b).toNat := fun h =>
    none_equal ⟨a, b, ne, BitVec.eq_of_toNat_eq h⟩
  let all := none :: (range (2^w)).map fun i => some (BitVec.ofNat w i)
  have distinct : (all.map fun a => (word a).toNat).Nodup := by
    refine pairwise_map.2 (Pairwise.imp (fun {a b} => inj a b) (pairwise_cons.2 ⟨by simp, ?_⟩))
    refine pairwise_map.2 (pairwise_lt_range.imp_of_mem fun {a b} ha hb lt eq => ?_)
    have := congrArg BitVec.toNat (Option.some.inj eq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem_range.1 ha),
      Nat.mod_eq_of_lt (mem_range.1 hb)] at this
    omega
  have := distinct.length_le_of_subset (l₂ := range (2^w)) fun i m => by
    obtain ⟨a, _, rfl⟩ := mem_map.1 m
    exact mem_range.2 (word a).isLt
  simp only [all, length_map, length_cons, length_range] at this
  exact Nat.not_succ_le_self _ this

/-! ### The release's sort of one float key without nulls -/

/-- `float_to_pair_fn`: the row number of a NaN, counted in the sort direction, or 0. -/
def bias (f : Format) (rows : Nat) (asc : Bool) (x : Nat → BitVec w) (idx : Nat) : Nat :=
  (if isnan f (x idx) then 1 else 0) * if asc then idx + 1 else rows - idx

/-- The order of the pairs. `bits` stands for CUB's order of the float itself. -/
def pairLe (f : Format) (bits : BitVec w → Nat) (rows : Nat) (asc : Bool) (x : Nat → BitVec w)
    (a b : Nat) : Bool :=
  let le := lex (byWord (bias f rows asc x)) (byWord fun i => bits (x i))
  if asc then le a b else le b a

theorem pairLe_iff (f : Format) (bits : BitVec w → Nat) (rows : Nat) (asc : Bool)
    (x : Nat → BitVec w) (a b : Nat) :
    pairLe f bits rows asc x a b ↔
      if asc then bias f rows asc x a ≤ bias f rows asc x b
        ∧ (¬ bias f rows asc x b ≤ bias f rows asc x a ∨ bits (x a) ≤ bits (x b))
      else bias f rows asc x b ≤ bias f rows asc x a
        ∧ (¬ bias f rows asc x a ≤ bias f rows asc x b ∨ bits (x b) ≤ bits (x a)) := by
  cases asc <;> simp [pairLe, SortChain.lex, byWord]

/-- Two rows with ranks `p` and `q`, 0 for NaN. `S` says that `a` came before `b`. -/
private theorem pair_step {a b rows p q s t u v : Nat} {S : Prop} (asc : Bool)
    (ha : a < rows) (hb : b < rows) (same : a = b → u = v)
    (num : p ≠ 0 → q ≠ 0 → (u ≤ v ↔ p ≤ q) ∧ (v ≤ u ↔ q ≤ p)) (before : a < b → S)
    (hs : s = if p = 0 then if asc then a + 1 else rows - a else 0)
    (ht : t = if q = 0 then if asc then b + 1 else rows - b else 0)
    (le : if asc then s ≤ t ∧ (¬ t ≤ s ∨ u ≤ v) else t ≤ s ∧ (¬ s ≤ t ∨ v ≤ u))
    (back : (if asc then t ≤ s ∧ (¬ s ≤ t ∨ v ≤ u) else s ≤ t ∧ (¬ t ≤ s ∨ u ≤ v)) → S) :
    rankCompare q p ≠ (if asc then .lt else .gt)
      ∧ (rankCompare p q ≠ (if asc then .lt else .gt) → S) := by
  by_cases hS : S
  · refine ⟨?_, fun _ => hS⟩
    clear back before
    cases asc <;> by_cases p0 : p = 0 <;> by_cases q0 : q = 0 <;>
      simp only [p0, q0, ↓reduceIte, Bool.false_eq_true] at hs ht le ⊢ <;>
      simp [rank_le, rank_ge] <;> omega
  · have before : ¬ a < b := fun h => hS (before h)
    have back : ¬ if asc then t ≤ s ∧ (¬ s ≤ t ∨ v ≤ u) else s ≤ t ∧ (¬ t ≤ s ∨ u ≤ v) :=
      fun h => hS (back h)
    simp only [hS, imp_false]
    cases asc <;> by_cases p0 : p = 0 <;> by_cases q0 : q = 0 <;>
      simp only [p0, q0, ↓reduceIte, Bool.false_eq_true] at hs ht le back ⊢ <;>
      simp [rank_le, rank_ge] <;> omega

/-- The pair and our word give the same rows, if CUB orders numbers as `<` does, with both
zeros equal. How it orders the bits of NaNs does not matter. -/
theorem release_pair {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) {bits : BitVec (n+1) → Nat}
    (numbers : ∀ a b, isnan f a = false → isnan f b = false →
      (bits a ≤ bits b ↔ Ordered.word f a.toNat ≤ Ordered.word f b.toNat))
    (rows : Nat) (x : Nat → BitVec (n+1)) (asc : Bool) (na : NaPosition) :
    (range rows).mergeSort (pairLe f bits rows asc x)
      = release rows [.narrow ⟨.float f inf, x, none, asc, na⟩] := by
  have ok : ∀ k ∈ [Key.narrow ⟨.float f inf, x, none, asc, na⟩], k.Admitted := by
    simp only [mem_singleton]; rintro _ rfl; exact ⟨h, nofun⟩
  have pair : Preorder (pairLe f bits rows asc x) := by
    have up := (preorder_key (bias f rows asc x)).lex (preorder_key fun i => bits (x i))
    cases asc
    · exact ⟨fun a b c ab bc => up.trans c b a bc ab, fun a b => up.total b a⟩
    · exact up
  have one : Preorder fun a b => !less [Key.narrow ⟨.float f inf, x, none, asc, na⟩] b a := by
    have : (fun a b => !less [Key.narrow ⟨.float f inf, x, none, asc, na⟩] b a)
        = lexAll ([Key.narrow ⟨.float f inf, x, none, asc, na⟩].map Key.le) :=
      funext fun a => funext fun b => (row_lex ok a b).symm
    rw [this]
    refine preorder_lexAll ?_
    simp only [map_cons, map_nil, mem_singleton]
    rintro _ rfl
    rw [← key_order (ok _ (by simp))]
    exact preorder_key _
  have sorted := stableSort_mergeSort pair (nodup_range (n := rows))
  refine StableSort.unique nodup_range ⟨sorted.perm, ?_⟩ (stableSort_mergeSort one nodup_range)
  refine sorted.pairwise.imp_of_mem fun {a b} ha hb ⟨le, back⟩ => ?_
  have ha := mem_range.1 (mem_mergeSort.1 ha)
  have hb := mem_range.1 (mem_mergeSort.1 hb)
  have state (i j : Nat) : (!less [Key.narrow ⟨.float f inf, x, none, asc, na⟩] i j) = true
      ↔ rankCompare (Ordered.word f (x i).toNat) (Ordered.word f (x j).toNat)
          ≠ if asc then .lt else .gt := by
    rw [← simple_less, simpleLess, Bool.not_eq_true', decide_eq_false_iff_not]
    refine not_congr (Iff.of_eq (congrArg (· = _) ?_))
    exact relational_rank (Fits.bound h _) (Fits.bound h _)
  have biased (i : Nat) : bias f rows asc x i
      = if Ordered.word f (x i).toNat = 0 then if asc then i + 1 else rows - i else 0 := by
    simp only [bias, isnan_iff (Fits.bound h (x i)), decide_eq_true_eq]
    split <;> simp
  have number (i : Nat) (ne : Ordered.word f (x i).toNat ≠ 0) : isnan f (x i) = false := by
    rw [isnan_iff (Fits.bound h _), decide_eq_false ne]
  rw [state, state]
  exact pair_step asc ha hb (fun e => by rw [e])
    (fun p q => ⟨numbers _ _ (number a p) (number b q), numbers _ _ (number b q) (number a p)⟩)
    (range_pair · hb) (biased a) (biased b) ((pairLe_iff ..).1 le)
    (fun back' => back ((pairLe_iff ..).2 back'))

/-! ### Wrong variants -/

theorem two_rows (le : Nat → Nat → Bool) :
    (range 2).mergeSort le = if le 0 1 then [0, 1] else [1, 0] := by
  rw [show range 2 = [0, 1] from rfl, mergeSort_pair]

/-- The complement after the null word is set, not before. -/
def lateKeys (inf : BitVec (n+1)) (x : Nat → BitVec (n+1)) (mask : Option (Nat → BitVec 32))
    (null flip : BitVec (n+1)) (i : Nat) : BitVec (n+1) :=
  (if valid mask i then floatKey inf (x i) else null) ^^^ flip

/-- That is right with libcudf's own flag, which is relative to the ascending order. A change
in C++ has only that one. -/
theorem relative_null (inf : BitVec (n+1)) (x : Nat → BitVec (n+1)) (mask : Option (Nat → BitVec 32))
    (asc : Bool) (na : NaPosition) :
    let ones := BitVec.allOnes (n+1)
    let flip := if asc then 0 else ones
    lateKeys inf x mask (if ordering asc na = .before then 0 else ones) flip
      = keys inf x mask (if na = .last then ones else 0) flip := by
  funext i
  simp only [lateKeys, keys]
  cases valid mask i <;> cases asc <;> cases na <;> simp [ordering]

/-- With `na_position` in place of that flag it is wrong: descending, nulls last. -/
theorem late_null_differs :
    let c : Column 31 := ⟨.float Format.binary32 0x7F800000, fun _ => 0, some fun _ => 2, false, .last⟩
    let ones := BitVec.allOnes 32
    (range 2).mergeSort (byWord fun i => (lateKeys 0x7F800000 c.x c.mask ones ones i).toNat)
      ≠ release 2 [.narrow c] := by
  simp only [release, two_rows]
  decide

/-- The largest word for a NaN ties with a null that comes last. -/
theorem largest_nan_differs :
    let c : Column 31 :=
      ⟨.float Format.binary32 0x7F800000, fun _ => 0x7FC00000, some fun _ => 2, true, .last⟩
    let wrong := fun i => if valid c.mask i && !isnan Format.binary32 (c.x i) then floatKey 0x7F800000 (c.x i)
      else BitVec.allOnes 32
    (range 2).mergeSort (byWord fun i => (wrong i).toNat) ≠ release 2 [.narrow c] := by
  simp only [release, two_rows]
  decide

/-- `ikeys` reads no mask, so an integer key with a null must not come here. -/
theorem int_null_differs :
    let c : Column 31 := ⟨.int, fun i => BitVec.ofNat 32 i, some fun _ => 2, true, .last⟩
    ordersBy 2 [(Key.narrow c).word] ≠ release 2 [.narrow c] := by
  simp only [ordersBy_eq, release, two_rows]
  decide

/-- The mask of a sliced column starts at another bit, which `valid` does not know. -/
theorem ignored_offset_differs : ∃ mask, valid (some mask) 0 ≠ bitIsSet mask (1 + 0) :=
  ⟨fun _ => 1, by decide⟩

end AsIf.Optimizations.NullableKey
