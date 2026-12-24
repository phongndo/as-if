import AsIf.Float.Format
import AsIf.Optimizations.SortChain

/-!
# A stable argsort by radix passes

NumPy sorts positions with timsort. The patch sorts them by radix passes over the leading bits
of an unsigned key, lowest digit first, and then sorts each run of equal bits by the whole
key. `radix_eq` shows that the result is that of any stable sort. `floatKey_lt` and
`dateKey_lt` show that the keys have NumPy's order: every NaN is equal and last in both
directions, -0 equals +0, and NaT is last.

Not covered: the C++ code with its counts and buffers, and timsort, which is taken to be
stable. The tests compare both. `SortChain` covers `lexsort`, one stable sort for each key.
-/

namespace AsIf.Optimizations.StableArgsort
open List SortChain

/-- Positions in the order of their keys. -/
abbrev byKey (key : Nat → Nat) (i j : Nat) : Bool := decide (key i ≤ key j)

/-! ## One pass -/

/-- The buckets of a pass, filled in the order of the list. -/
def fill (digit : Nat → Nat) (l : List Nat) : Nat → List Nat :=
  l.foldl (fun b i d => if digit i = d then b d ++ [i] else b d) fun _ => []

/-- One pass: the buckets one after the other. -/
def pass (digit : Nat → Nat) (base : Nat) (l : List Nat) : List Nat :=
  (range base).flatMap (fill digit l)

theorem fill_eq (digit : Nat → Nat) (l : List Nat) (d : Nat) :
    fill digit l d = l.filter fun i => digit i == d := by
  suffices h : ∀ (b : Nat → List Nat),
      l.foldl (fun b i d => if digit i = d then b d ++ [i] else b d) b d
        = b d ++ l.filter fun i => digit i == d by
    simpa [fill] using h fun _ => []
  induction l with
  | nil => simp
  | cons x t ih =>
    intro b
    rw [foldl_cons, ih]
    by_cases h : digit x = d <;> simp [h]

theorem pass_perm_filter (digit : Nat → Nat) (base : Nat) (l : List Nat) :
    (pass digit base l) ~ l.filter fun i => decide (digit i < base) := by
  induction base with
  | zero => simp [pass]
  | succ b ih =>
    have split : pass digit (b + 1) l = pass digit b l ++ l.filter fun i => digit i == b := by
      simp [pass, range_succ, flatMap_append, fill_eq]
    rw [split]
    refine (ih.append_right _).trans ?_
    have h := filter_append_perm (fun i => decide (digit i < b))
      (l.filter fun i => decide (digit i < b + 1))
    rw [filter_filter, filter_filter] at h
    have e₁ : (l.filter fun i => decide (digit i < b) && decide (digit i < b + 1)) =
        l.filter fun i => decide (digit i < b) := by
      congr 1; funext i; rw [Bool.eq_iff_iff]; simp; omega
    have e₂ : (l.filter fun i => !decide (digit i < b) && decide (digit i < b + 1)) =
        l.filter fun i => digit i == b := by
      congr 1; funext i; rw [Bool.eq_iff_iff]; simp; omega
    rwa [e₁, e₂] at h

theorem in_order (l : List Nat) : l.Pairwise fun a b => [a, b] <+ l :=
  pairwise_of_pairs fun _ _ h => h

/-- A pass is a stable sort by its digit. -/
theorem pass_stable {digit : Nat → Nat} {base : Nat} {l : List Nat}
    (h : ∀ i ∈ l, digit i < base) : StableSort (byKey digit) l (pass digit base l) where
  perm := by
    refine (pass_perm_filter digit base l).trans ?_
    rw [filter_eq_self.2 (by simpa using h)]
  pairwise := by
    have filled : fill digit l = fun d => l.filter fun i => digit i == d :=
      funext (fill_eq digit l)
    rw [pass, filled, pairwise_flatMap]
    constructor
    · intro d _
      refine ((in_order l).filter _).imp_of_mem ?_
      intro i j hi hj hij
      simp only [mem_filter, beq_iff_eq] at hi hj
      exact ⟨by simp [byKey, hi.2, hj.2], fun _ => hij⟩
    · refine pairwise_lt_range.imp ?_
      intro d e hde i hi j hj
      simp only [mem_filter, beq_iff_eq] at hi hj
      simp only [byKey, decide_eq_true_eq]
      omega

/-! ## All passes -/

/-- `count` passes over the digits of `bits`, lowest first. -/
def passes (bits : Nat → Nat) (base : Nat) (l : List Nat) : Nat → List Nat
  | 0 => l
  | p + 1 => pass (fun i => bits i / base ^ p % base) base (passes bits base l p)

/-- One more digit in front of the digits below it. -/
theorem lex_digit {base : Nat} (hb : 0 < base) (bits : Nat → Nat) (p : Nat) :
    SortChain.lex (byKey fun i => bits i / base ^ p % base) (byKey fun i => bits i % base ^ p)
      = byKey fun i => bits i % base ^ (p + 1) := by
  funext i j
  have low (k : Nat) : bits k % base ^ p < base ^ p := Nat.mod_lt _ (Nat.pow_pos hb)
  have split (k : Nat) : bits k % base ^ (p + 1)
      = bits k % base ^ p + base ^ p * (bits k / base ^ p % base) := by
    rw [Nat.pow_succ, Nat.mod_mul]
  have grow {a b : Nat} (h : a < b) : base ^ p * a + base ^ p ≤ base ^ p * b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  have hi := low i
  have hj := low j
  rw [Bool.eq_iff_iff]
  simp only [SortChain.lex, byKey, split, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  generalize bits i % base ^ p = a at *
  generalize bits j % base ^ p = b at *
  rcases Nat.lt_trichotomy (bits i / base ^ p % base) (bits j / base ^ p % base) with h | h | h
  · have := grow h
    generalize base ^ p * (bits i / base ^ p % base) = x at *
    generalize base ^ p * (bits j / base ^ p % base) = y at *
    omega
  · rw [h]; omega
  · have := grow h
    generalize base ^ p * (bits i / base ^ p % base) = x at *
    generalize base ^ p * (bits j / base ^ p % base) = y at *
    omega

theorem passes_stable {base : Nat} (hb : 0 < base) (bits : Nat → Nat) (l : List Nat) (p : Nat) :
    StableSort (byKey fun i => bits i % base ^ p) l (passes bits base l p) := by
  induction p with
  | zero =>
    refine ⟨Perm.refl _, (in_order l).imp fun h => ⟨by simp [Nat.mod_one], fun _ => h⟩⟩
  | succ p ih =>
    rw [← lex_digit hb]
    exact ih.chain (pass_stable fun _ _ => Nat.mod_lt _ hb)

/-- The leading bits of a key above the least one keep its order. -/
theorem lead_mono (key : Nat → Nat) (lo shift : Nat) (i j : Nat) (h : key i ≤ key j) :
    (key i - lo) / 2 ^ shift ≤ (key j - lo) / 2 ^ shift :=
  Nat.div_le_div_right (by omega)

/-- A word holds the bits above the position, and a pass reads its digit from the word. -/
theorem word_digit {bits i pbits : Nat} (h : i < 2 ^ pbits) (p : Nat) :
    (bits * 2 ^ pbits + i) / 2 ^ (pbits + 8 * p) % 2 ^ 8 = bits / (2 ^ 8) ^ p % 2 ^ 8
      ∧ (bits * 2 ^ pbits + i) % 2 ^ pbits = i := by
  constructor
  · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul]
    congr 2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-! ## The runs of equal bits -/

/-- A list sorted by the leading bits, cut into runs that share no bits, and each run sorted
again by the whole key. `runs` pairs a run with its sorted form. -/
theorem repair {key bits : Nat → Nat} {l : List Nat} {runs : List (List Nat × List Nat)}
    (mono : ∀ i j, key i ≤ key j → bits i ≤ bits j)
    (sorted : StableSort (byKey bits) l (runs.map Prod.fst).flatten)
    (apart : runs.Pairwise fun r s => ∀ i ∈ r.1, ∀ j ∈ s.1, bits i ≠ bits j)
    (again : ∀ r ∈ runs, StableSort (byKey key) r.1 r.2) :
    StableSort (byKey key) l (runs.map Prod.snd).flatten := by
  have hp : (runs.map Prod.snd).flatten ~ (runs.map Prod.fst).flatten := by
    clear sorted apart mono
    induction runs with
    | nil => exact Perm.refl _
    | cons r rs ih =>
      simp only [map_cons, flatten_cons]
      exact (again r (by simp)).perm.append (ih fun s hs => again s (by simp [hs]))
  refine ⟨hp.trans sorted.perm, ?_⟩
  have hs := sorted.pairwise
  have across := hs
  rw [pairwise_flatten, pairwise_map] at across
  rw [pairwise_flatten, pairwise_map]
  constructor
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_map.1 ht
    refine (again r hr).pairwise.imp ?_
    intro a b hab
    refine ⟨hab.1, fun hba => ?_⟩
    have sub : [a, b] <+ (runs.map Prod.fst).flatten :=
      (hab.2 hba).trans (sublist_flatten_of_mem (mem_map_of_mem hr))
    have two := hs.sublist sub
    simp only [byKey, decide_eq_true_eq] at two hba
    simp only [pairwise_cons, mem_singleton, forall_eq] at two
    exact two.1.2 (mono b a hba)
  · refine (across.2.and apart).imp_of_mem ?_
    intro r s hr hs' h i hi j hj
    have hi' := (again r hr).perm.subset hi
    have hj' := (again s hs').perm.subset hj
    have le := (h.1 i hi' j hj').1
    have ne := h.2 i hi' j hj'
    simp only [byKey, decide_eq_true_eq] at le ⊢
    have not : ¬ key j ≤ key i := fun hji => ne (Nat.le_antisymm le (mono j i hji))
    exact ⟨by omega, fun h => absurd h not⟩

/-- **The patch.** Passes over the leading bits, then each run of equal bits sorted by the
whole key, give what every stable sort by the key gives. `l` holds the positions in any
order, as `lexsort` passes them. -/
theorem radix_eq {key : Nat → Nat} {l : List Nat} (nd : l.Nodup) {base p lo shift : Nat}
    (hb : 0 < base) (fits : ∀ i, (key i - lo) / 2 ^ shift < base ^ p)
    {runs : List (List Nat × List Nat)}
    (cut : (runs.map Prod.fst).flatten = passes (fun i => (key i - lo) / 2 ^ shift) base l p)
    (apart : runs.Pairwise fun r s => ∀ i ∈ r.1, ∀ j ∈ s.1,
      (key i - lo) / 2 ^ shift ≠ (key j - lo) / 2 ^ shift)
    (again : ∀ r ∈ runs, StableSort (byKey key) r.1 r.2) :
    (runs.map Prod.snd).flatten = l.mergeSort (byKey key) := by
  have h := passes_stable hb (fun i => (key i - lo) / 2 ^ shift) l p
  simp only [Nat.mod_eq_of_lt (fits _)] at h
  rw [← cut] at h
  exact (repair (lead_mono key lo shift) h apart again).unique nd
    (stableSort_mergeSort (preorder_key key) nd)

/-! ## The keys -/

/-- NumPy's order of two words of a float format. A NaN is after every number and not before
another NaN. `Format.rank` gives both zeros the same rank. -/
def less (f : Format) (reverse : Bool) (a b : Nat) : Bool :=
  match f.rank a, f.rank b with
  | none, _ => false
  | some _, none => true
  | some x, some y => if reverse then decide (y < x) else decide (x < y)

/-- The key of a word: its magnitude above or below the middle, or the largest word. -/
def floatKey (f : Format) (reverse : Bool) (b : Nat) : Nat :=
  let m := b % f.sign
  let k := if f.sign ≤ b then f.sign - m else f.sign + m
  if f.inf < m then 2 * f.sign - 1 else if reverse then 2 * f.sign - 1 - k else k

/-- Smaller keys belong to the words that NumPy sorts first, and equal keys to ties. -/
theorem floatKey_lt (f : Format) (reverse : Bool) (a b : Nat) :
    floatKey f reverse a < floatKey f reverse b ↔ less f reverse a b = true := by
  have room := f.nanSpace
  have ha := Nat.mod_lt a (Nat.lt_trans (Nat.succ_pos _) room)
  have hb := Nat.mod_lt b (Nat.lt_trans (Nat.succ_pos _) room)
  simp only [floatKey, less, Format.rank, Format.classify]
  by_cases a1 : f.inf < a % f.sign <;> by_cases b1 : f.inf < b % f.sign <;>
    by_cases a2 : f.sign ≤ a <;> by_cases b2 : f.sign ≤ b <;>
    by_cases a3 : a % f.sign = 0 <;> by_cases b3 : b % f.sign = 0 <;>
    cases reverse <;> simp [a1, b1, a2, b2, a3, b3] <;> omega

/-- The key of a 64-bit integer, a date or a time span, as a number from 0 to 2^64 - 1.
`x` is the signed value above the smallest one, so NaT is 0. -/
def dateKey (reverse : Bool) (x : Nat) : Nat :=
  if reverse then 2 ^ 64 - 1 - x else (x + (2 ^ 64 - 1)) % 2 ^ 64

/-- NaT is last in both directions. -/
theorem dateKey_lt (reverse : Bool) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    dateKey reverse x < dateKey reverse y
      ↔ x ≠ 0 ∧ (y = 0 ∨ if reverse then y < x else x < y) := by
  unfold dateKey
  cases reverse
  · simp only [Bool.false_eq_true, ite_false]
    omega
  · simp only [ite_true]
    omega

/-! ## Planted errors -/

/-- A pass that fills its buckets from the end is not stable. -/
theorem unstable_pass_differs :
    pass (fun _ => 0) 1 [0, 1].reverse ≠ [0, 1].mergeSort (byKey fun _ => 0) := by
  simp [pass, fill, range_succ, byKey]

/-- Without the last step two keys with equal leading bits can stay in the wrong order. -/
theorem without_repair_differs :
    let key := fun i => [1, 0].getD i 0
    passes (fun i => (key i - 0) / 2 ^ 1) 2 [0, 1] 1 ≠ [0, 1].mergeSort (byKey key) := by
  simp [passes, pass, fill, range_succ, byKey]

end AsIf.Optimizations.StableArgsort
