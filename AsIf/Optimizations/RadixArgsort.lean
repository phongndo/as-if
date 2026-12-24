import AsIf.Optimizations.StableArgsort

/-!
# The whole radix argsort

`StableArgsort.radix_eq` takes two things as given: that the passes return the buckets, and that each run of
equal leading bits is sorted by the whole key. This file follows `radix_argsort_` of
`benchmarks/numpy_argsort/argsort.patch` from the first line to the last and proves both. `argsort_eq`: for
fewer than 2^32 positions the function returns the list that a stable sort by the key returns.

That covers the number of passes and of bits, words of 64 bits, counters of 32 bits that become the places of
the buckets, the positions read back through the list (`lexsort` passes them in any order), the insertion sort
of short runs, the recursion for long ones and its end. The choice between the passes and timsort may be any
function (`leave`), so it also stands for a failed allocation.

`intKey_lt` and `dateWord_lt` give the order of the keys of signed and unsigned integers and of dates as words;
`StableArgsort.floatKey_lt` has the floats.

Not covered: timsort, which is taken to be stable, the two buffers and that one of them is the output itself,
and the C++ text.
-/

namespace AsIf.Optimizations.RadixArgsort
open List SortChain StableArgsort

/-! ## The number of bits -/

/-- One turn of the loop in `radix_bits`: `v` and `n`. -/
def halve (r : Nat × Nat) (s : Nat) : Nat × Nat := if r.1 >>> s ≠ 0 then (r.1 >>> s, r.2 + s) else r

def radixBits (v : Nat) : Nat :=
  let r := [32, 16, 8, 4, 2, 1].foldl halve (v, 0)
  r.2 + if r.1 ≠ 0 then 1 else 0

/-- What the loop keeps: `v` lost its last `n` bits, has at most `t` bits left, and is 0 only if it was. -/
structure Halved (v : Nat) (r : Nat × Nat) (t m : Nat) : Prop where
  value : r.1 = v / 2 ^ r.2
  small : r.1 < 2 ^ t
  pos : v ≠ 0 → r.1 ≠ 0
  shifts : r.2 ≤ m

theorem Halved.step {v t m : Nat} {r : Nat × Nat} (s : Nat) (h : Halved v r t m) (ht : t = s + s) :
    Halved v (halve r s) s (m + s) := by
  subst ht
  obtain ⟨a, b, c, d⟩ := h
  have small : r.1 >>> s < 2 ^ s := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]; exact b
  unfold halve
  split
  · rename_i h
    exact ⟨by dsimp only; rw [Nat.shiftRight_eq_div_pow, a, Nat.div_div_eq_div_mul, ← Nat.pow_add], small,
      fun _ => h, by dsimp only; omega⟩
  · rename_i h
    refine ⟨a, ?_, c, by omega⟩
    rw [Decidable.not_not, Nat.shiftRight_eq_div_pow] at h
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).mp h

theorem Halved.done {v m : Nat} {r : Nat × Nat} (h : Halved v r 1 m) :
    let n := r.2 + if r.1 ≠ 0 then 1 else 0
    v < 2 ^ n ∧ n ≤ m + 1 ∧ (v ≠ 0 → 0 < n ∧ 2 ^ (n - 1) ≤ v) := by
  obtain ⟨x, n⟩ := r
  obtain ⟨a, b, c, d⟩ := h
  dsimp only at a b c d ⊢
  have two := Nat.two_pow_pos n
  by_cases z : v = 0
  · subst z
    rw [Nat.zero_div] at a
    subst a
    exact ⟨two, by simp; omega, fun h => absurd rfl h⟩
  · have one : x = 1 := by have := c z; omega
    subst one
    have lo := Nat.div_mul_le_self v (2 ^ n)
    have hi := Nat.lt_mul_div_succ v two
    rw [← a] at lo hi
    simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, Nat.add_sub_cancel]
    exact ⟨by rw [Nat.pow_succ]; omega, by omega, fun _ => ⟨by omega, by omega⟩⟩

theorem radixBits_spec {v : Nat} (hv : v < 2 ^ 64) :
    v < 2 ^ radixBits v ∧ radixBits v ≤ 64 ∧ (v ≠ 0 → 0 < radixBits v ∧ 2 ^ (radixBits v - 1) ≤ v) :=
  have h : Halved v (v, 0) 64 0 := ⟨by simp, hv, fun h => h, Nat.le_refl _⟩
  ((((((h.step 32 rfl).step 16 rfl).step 8 rfl).step 4 rfl).step 2 rfl).step 1 rfl).done

/-! ## One pass with counters of 32 bits -/

/-- `x[d] = v` -/
def store (x : Nat → Nat) (d v : Nat) : Nat → Nat := fun e => if e = d then v else x e

/-- `count[digit(word)]++` for all words -/
def counts (digit : Nat → Nat) (l : List Nat) : Nat → Nat :=
  l.foldl (fun c w => store c (digit w) ((c (digit w) + 1) % 2 ^ 32)) fun _ => 0

/-- `sum` before the turn `d` of the loop that turns counts into places -/
def starts (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (starts count d + count d) % 2 ^ 32

/-- `b[start[digit(word)]++] = word` for all words: the places and `b`. -/
def scatter (digit : Nat → Nat) (l : List Nat) (s : (Nat → Nat) × (Nat → Nat)) : (Nat → Nat) × (Nat → Nat) :=
  l.foldl (fun s w => (store s.1 (digit w) ((s.1 (digit w) + 1) % 2 ^ 32), store s.2 (s.1 (digit w)) w)) s

theorem counts_eq (digit : Nat → Nat) (l : List Nat) (d : Nat) :
    counts digit l d = l.countP (fun w => digit w == d) % 2 ^ 32 := by
  suffices h : ∀ (l : List Nat) (c : Nat → Nat), (∀ d, c d < 2 ^ 32) →
      l.foldl (fun c w => store c (digit w) ((c (digit w) + 1) % 2 ^ 32)) c d =
        (c d + l.countP fun w => digit w == d) % 2 ^ 32 by
    have := h l (fun _ => 0) (fun _ => by omega)
    rwa [Nat.zero_add] at this
  intro l
  induction l with
  | nil => intro c hc; have := hc d; simp; omega
  | cons w l ih =>
    intro c hc
    rw [foldl_cons, ih _ fun e => by unfold store; have := hc e; split <;> omega, countP_cons]
    unfold store
    by_cases e : digit w = d
    · subst e; simp; omega
    · have e' : ¬ d = digit w := fun h => e h.symm
      simp [e, e']

/-- The number of words with a digit below `d` -/
def below (digit : Nat → Nat) (l : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => below digit l d + l.countP fun w => digit w == d

theorem below_mono (digit : Nat → Nat) (l : List Nat) {d e : Nat} (h : d < e) :
    below digit l d + l.countP (fun w => digit w == d) ≤ below digit l e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have := ih h; rw [below]; omega
    · subst h; exact Nat.le_refl _

theorem length_pass (digit : Nat → Nat) (l : List Nat) (base : Nat) :
    (pass digit base l).length = below digit l base := by
  induction base with
  | zero => rfl
  | succ b ih =>
    have : pass digit (b + 1) l = pass digit b l ++ fill digit l b := by simp [pass, range_succ, flatMap_append]
    rw [this, length_append, ih, below, fill_eq, countP_eq_length_filter]

theorem below_base {digit : Nat → Nat} {l : List Nat} {base : Nat} (h : ∀ w ∈ l, digit w < base) :
    below digit l base = l.length := by
  rw [← length_pass, (pass_stable h).perm.length_eq]

theorem starts_eq {digit : Nat → Nat} {l : List Nat} {base : Nat} (h : ∀ w ∈ l, digit w < base)
    (few : l.length < 2 ^ 32) {count : Nat → Nat} (hc : ∀ d, count d = l.countP (fun w => digit w == d) % 2 ^ 32) :
    ∀ d ≤ base, starts count d = below digit l d := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    have top := below_mono digit l (Nat.lt_of_succ_le hd)
    rw [below_base h] at top
    rw [starts, ih (by omega), hc, below]
    omega

theorem scatter_eq {digit : Nat → Nat} {l : List Nat} {base : Nat} (h : ∀ w ∈ l, digit w < base)
    (few : l.length < 2 ^ 32) {start : Nat → Nat} (hs : ∀ d < base, start d = below digit l d) (b : Nat → Nat) :
    (range l.length).map (scatter digit l (start, b)).2 = pass digit base l := by
  -- after the words `done`, bucket `d` holds its words among them
  have key : ∀ (rest done : List Nat) (s : (Nat → Nat) × (Nat → Nat)), done ++ rest = l →
      (∀ d < base, s.1 d = below digit l d + done.countP fun w => digit w == d) →
      (∀ d < base, ∀ j < done.countP (fun w => digit w == d),
        some (s.2 (below digit l d + j)) = (done.filter fun w => digit w == d)[j]?) →
      ∀ d < base, ∀ j < l.countP (fun w => digit w == d),
        some ((scatter digit rest s).2 (below digit l d + j)) = (l.filter fun w => digit w == d)[j]? := by
    intro rest
    induction rest with
    | nil => intro done s e _ filled; rw [append_nil] at e; subst e; exact filled
    | cons w rest ih =>
      intro done s e places filled
      have hw : digit w < base := h w (by rw [← e]; simp)
      have total (d : Nat) := congrArg (countP fun w => digit w == d) e
      simp only [countP_append, countP_cons] at total
      have tw := total (digit w)
      simp only [beq_self_eq_true, ite_true] at tw
      have mono := below_mono digit l hw
      rw [below_base h] at mono
      refine ih (done ++ [w]) _ (by simp [e]) (fun d hd => ?_) (fun d hd j hj => ?_)
      · dsimp only
        rw [countP_append, countP_singleton]
        by_cases q : d = digit w
        · subst q
          rw [store, ite_eq_left rfl, places _ hw]
          simp; omega
        · have q' : ¬ digit w = d := fun h => q h.symm
          rw [store, ite_eq_right q, places d hd]
          simp [q']
      · dsimp only
        rw [countP_append, countP_singleton] at hj
        rw [filter_append, places _ hw]
        by_cases q : d = digit w
        · subst q
          simp only [beq_self_eq_true, ite_true] at hj
          by_cases last : j = done.countP fun x => digit x == digit w
          · subst last
            rw [store, ite_eq_left rfl, getElem?_append_right (by rw [countP_eq_length_filter]; exact Nat.le_refl _),
              countP_eq_length_filter]
            simp
          · rw [store, ite_eq_right (by omega), filled _ hw j (by omega),
              getElem?_append_left (by rw [← countP_eq_length_filter]; omega)]
        · have q' : ¬ digit w = d := fun h => q h.symm
          simp only [beq_iff_eq, q', ite_false, Nat.add_zero] at hj
          have td := total d
          simp only [beq_iff_eq, q', ite_false] at td
          rw [store, ite_eq_right, filled d hd j hj]
          · simp [q']
          · rcases Nat.lt_or_gt_of_ne q with lt | gt
            · have := below_mono digit l lt; omega
            · have := below_mono digit l gt; omega
  have all := key l [] (start, b) rfl (fun d hd => by simp [hs d hd]) (fun d _ j hj => by simp at hj)
  rw [← below_base h]
  clear hs key
  have part : ∀ m ≤ base, (range (below digit l m)).map (scatter digit l (start, b)).2 = pass digit m l := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have split : pass digit (m + 1) l = pass digit m l ++ fill digit l m := by
        simp [pass, range_succ, flatMap_append]
      rw [below, range_add, map_append, ih (by omega), split, fill_eq, map_map]
      congr 1
      refine ext_getElem? fun j => ?_
      by_cases hj : j < l.countP fun w => digit w == m
      · rw [← all m (by omega) j hj, getElem?_map, getElem?_range hj]; rfl
      · rw [getElem?_eq_none (by simp; omega), getElem?_eq_none (by rw [← countP_eq_length_filter]; omega)]
  exact part base (Nat.le_refl _)

/-! ## The function -/

/-- `(word >> at) & 255` with `at = pbits + 8 * p`. The counts take the same bits before the shift by `pbits`. -/
def digitOf (pbits p w : Nat) : Nat := (w >>> (pbits + 8 * p)) &&& 255

/-- The passes. The counts of all of them come from the words before the first. `junk` is what `b` held. -/
def sortWords (junk : Nat → Nat → Nat) (pbits : Nat) (words : List Nat) : Nat → List Nat
  | 0 => words
  | p + 1 =>
    let a := sortWords junk pbits words p
    (range a.length).map (scatter (digitOf pbits p) a (starts (counts (digitOf pbits p) words), junk p)).2

/-- The runs of words with equal bits: `while (i < num && bits(a[i]) == bits(a[s])) ++i` -/
def runs (bits : Nat → Nat) : List Nat → List (List Nat)
  | [] => []
  | w :: rest => (w :: rest.takeWhile fun x => bits x == bits w) :: runs bits (rest.dropWhile fun x => bits x == bits w)
termination_by l => l.length
decreasing_by
  have := (dropWhile_sublist (l := rest) fun x => bits x == bits w).length_le
  simp only [length_cons]; omega

/-- One element of the insertion sort. The sorted part is held from its end: `run[k - 1]` first. -/
def insert (key : Nat → Nat) (idx : Nat) : List Nat → List Nat
  | [] => [idx]
  | x :: rest => if key idx < key x then x :: insert key idx rest else idx :: x :: rest

def insertion (key : Nat → Nat) (run : List Nat) : List Nat :=
  (run.foldl (fun sorted idx => insert key idx sorted) []).reverse

/-- `radix_argsort_`. `key i` is `radix_key(v[i])` and `top` the largest word of its type. `leave` is
`radix_leave_to_timsort_`, or no memory. No call has more turns than positions, so `[]` is never the answer. -/
def argsort (key : Nat → Nat) (top : Nat) (leave : List Nat → Bool) (junk : Nat → Nat → Nat) :
    Nat → List Nat → List Nat
  | 0, _ => []
  | fuel + 1, tosort =>
    let num := tosort.length
    if num < 512 ∨ 2 ^ 32 - 1 < num ∨ leave tosort then tosort.mergeSort (byKey key) else
    let lo := tosort.foldl (fun lo i => min lo (key i)) top
    let hi := tosort.foldl (fun hi i => max hi (key i)) 0
    if lo = hi then tosort else
    let pbits := radixBits (num - 1)
    let span := radixBits (hi - lo)
    let passes := (min span (min (64 - pbits) (pbits + 12)) + 7) / 8
    let kbits := min span (min (64 - pbits) (8 * passes))
    let shift := span - kbits
    let words := (range num).map fun i => (((key (tosort.getD i 0) - lo) >>> shift) <<< pbits ||| i) % 2 ^ 64
    let a := sortWords junk pbits words passes
    let out := fun w => tosort.getD (w &&& (2 ^ pbits - 1)) 0
    if shift = 0 then a.map out else
    ((runs (fun w => w >>> pbits) a).map fun r =>
      if 16 < (r.map out).length then argsort key top leave junk fuel (r.map out) else insertion key (r.map out)).flatten

/-! ## The passes sort the words -/

theorem digitOf_eq (pbits p w : Nat) : digitOf pbits p w = w / 2 ^ pbits / (2 ^ 8) ^ p % 2 ^ 8 := by
  have low : digitOf pbits p w = (w >>> (pbits + 8 * p)) % 2 ^ 8 := Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [low, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul]

theorem sortWords_eq (junk : Nat → Nat → Nat) (pbits : Nat) {words : List Nat} (few : words.length < 2 ^ 32) (p : Nat) :
    sortWords junk pbits words p = passes (fun w => w / 2 ^ pbits) (2 ^ 8) words p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have perm := (passes_stable (Nat.two_pow_pos 8) (fun w => w / 2 ^ pbits) words p).perm
    have small : ∀ w ∈ passes (fun w => w / 2 ^ pbits) (2 ^ 8) words p, digitOf pbits p w < 2 ^ 8 := fun w _ => by
      rw [digitOf_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos 8)
    have few' := few
    rw [← perm.length_eq] at few'
    have places := starts_eq small few' (count := counts (digitOf pbits p) words)
      fun d => by rw [counts_eq, perm.countP_eq]
    rw [sortWords, ih, passes]
    dsimp only
    rw [scatter_eq small few' fun d hd => places d (Nat.le_of_lt hd)]
    congr 1
    funext w
    exact digitOf_eq pbits p w

/-- Reading the positions from sorted words keeps a stable order. -/
theorem stable_map {le le' : Nat → Nat → Bool} {f : Nat → Nat} {l s : List Nat} (h : StableSort le l s)
    (same : ∀ a ∈ l, ∀ b ∈ l, le a b = le' (f a) (f b)) : StableSort le' (l.map f) (s.map f) where
  perm := h.perm.map f
  pairwise := pairwise_map.mpr (h.pairwise.imp_of_mem fun {a b} ha hb hab => by
    have ha := h.perm.subset ha
    have hb := h.perm.subset hb
    rw [← same a ha b hb, ← same b hb a ha]
    exact ⟨hab.1, fun q => (hab.2 q).map f⟩)

theorem stable_congr {le le' : Nat → Nat → Bool} {l s : List Nat} (h : StableSort le l s)
    (same : ∀ a ∈ l, ∀ b ∈ l, le a b = le' a b) : StableSort le' l s := by
  have := stable_map (f := id) h same
  rwa [map_id, map_id] at this

/-- The words hold the leading bits above the place in the list, they fit in 64 bits, and the passes sort them. -/
theorem words_sorted {key : Nat → Nat} {l : List Nat} {lo hi pbits shift kbits passes : Nat} (junk : Nat → Nat → Nat)
    (few : l.length < 2 ^ 32) (fit : l.length - 1 < 2 ^ pbits) (top : ∀ i ∈ l, key i ≤ hi)
    (hb : (hi - lo) / 2 ^ shift < 2 ^ kbits) (h64 : pbits + kbits ≤ 64) (hp : kbits ≤ 8 * passes) :
    let words := (range l.length).map fun i => (((key (l.getD i 0) - lo) >>> shift) <<< pbits ||| i) % 2 ^ 64
    let out := fun w => l.getD (w &&& (2 ^ pbits - 1)) 0
    StableSort (byKey fun w => w >>> pbits) words (sortWords junk pbits words passes) ∧ words.map out = l ∧
      ∀ w ∈ words, out w ∈ l ∧ w >>> pbits = (key (out w) - lo) / 2 ^ shift := by
  intro words out
  have one : ∀ i < l.length, ∀ w, w = (((key (l.getD i 0) - lo) >>> shift) <<< pbits ||| i) % 2 ^ 64 →
      w >>> pbits = (key (l.getD i 0) - lo) / 2 ^ shift ∧ w &&& (2 ^ pbits - 1) = i ∧ w >>> pbits < 2 ^ kbits := by
    intro i hi' w hw
    have mem : l.getD i 0 ∈ l := by rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi']; exact getElem_mem hi'
    have small : (key (l.getD i 0) - lo) / 2 ^ shift < 2 ^ kbits :=
      Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_right (top _ mem) lo)) hb
    have place : i < 2 ^ pbits := by omega
    rw [Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_add_eq_or_of_lt place, Nat.shiftLeft_eq] at hw
    generalize (key (l.getD i 0) - lo) / 2 ^ shift = b at small hw ⊢
    have room : b * 2 ^ pbits + i < 2 ^ 64 := by
      have h1 := Nat.mul_le_mul_right (2 ^ pbits) (Nat.succ_le_of_lt small)
      have h2 : 2 ^ (kbits + pbits) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.succ_mul] at h1
      rw [Nat.pow_add] at h2
      omega
    rw [Nat.mod_eq_of_lt room] at hw
    have q : w / 2 ^ pbits = b := by
      rw [hw, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt place, Nat.zero_add]
    rw [Nat.shiftRight_eq_div_pow, q, Nat.and_two_pow_sub_one_eq_mod, hw, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt place]
    exact ⟨rfl, rfl, small⟩
  have each : ∀ w ∈ words, ∃ i, i < l.length ∧ w = (((key (l.getD i 0) - lo) >>> shift) <<< pbits ||| i) % 2 ^ 64 := by
    intro w hw
    obtain ⟨i, hi', e⟩ := mem_map.mp hw
    exact ⟨i, mem_range.mp hi', e.symm⟩
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · rw [sortWords_eq junk pbits (by simpa [words] using few)]
    refine stable_congr (passes_stable (Nat.two_pow_pos 8) (fun w => w / 2 ^ pbits) words passes) fun a ha b hb' => ?_
    have small : ∀ w ∈ words, w / 2 ^ pbits % (2 ^ 8) ^ passes = w >>> pbits := by
      intro w hw
      obtain ⟨i, hi', e⟩ := each w hw
      rw [← Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (one i hi' w e).2.2 (Nat.pow_le_pow_right (by omega) hp))
    simp only [byKey, small a ha, small b hb']
  · refine ext_getElem (by simp [words]) fun i h1 h2 => ?_
    have := (one i h2 _ rfl).2.1
    simp only [words, out, getElem_map, getElem_range]
    rw [this, getD_eq_getElem?_getD, getElem?_eq_getElem h2]
    rfl
  · obtain ⟨i, hi', e⟩ := each w hw
    have ⟨a, b, _⟩ := one i hi' w e
    simp only [out]
    rw [b, a]
    refine ⟨?_, rfl⟩
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi']
    exact getElem_mem hi'

/-! ## The runs -/

theorem runs_flatten (bits : Nat → Nat) (l : List Nat) : (runs bits l).flatten = l := by
  induction l using runs.induct (bits := bits) with
  | case1 => simp [runs]
  | case2 w rest ih => rw [runs, flatten_cons, ih, cons_append, takeWhile_append_dropWhile]

theorem runs_same (bits : Nat → Nat) (l : List Nat) : ∀ r ∈ runs bits l, ∀ x ∈ r, ∀ y ∈ r, bits x = bits y := by
  induction l using runs.induct (bits := bits) with
  | case1 => simp [runs]
  | case2 w rest ih =>
    intro r hr
    rw [runs, mem_cons] at hr
    rcases hr with rfl | hr
    · have all : ∀ x ∈ w :: rest.takeWhile (fun x => bits x == bits w), bits x = bits w := by
        intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · rfl
        · have := all_eq_true.mp (all_takeWhile (l := rest) (p := fun x => bits x == bits w)) x hx
          simpa using this
      intro x hx y hy
      rw [all x hx, all y hy]
    · exact ih r hr

theorem dropWhile_ne {bits : Nat → Nat} {w : Nat} {l : List Nat} (h : ∀ x ∈ l, bits w ≤ bits x)
    (sorted : l.Pairwise fun a b => bits a ≤ bits b) : ∀ j ∈ l.dropWhile (fun x => bits x == bits w), bits j ≠ bits w := by
  induction l with
  | nil => simp
  | cons y t ih =>
    have ⟨hy, ht⟩ := pairwise_cons.mp sorted
    rw [dropWhile_cons]
    split
    · exact ih (fun x hx => h x (mem_cons_of_mem _ hx)) ht
    · rename_i ne
      have ne : bits y ≠ bits w := by simpa using ne
      have := h y mem_cons_self
      intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · exact ne
      · have := hy j hj; omega

theorem runs_apart (bits : Nat → Nat) (l : List Nat) (sorted : l.Pairwise fun a b => bits a ≤ bits b) :
    (runs bits l).Pairwise fun r s => ∀ i ∈ r, ∀ j ∈ s, bits i ≠ bits j := by
  induction l using runs.induct (bits := bits) with
  | case1 => simp [runs]
  | case2 w rest ih =>
    have ⟨hw, hr⟩ := pairwise_cons.mp sorted
    have same := runs_same bits (w :: rest)
    rw [runs] at same ⊢
    refine pairwise_cons.mpr ⟨fun s hs i hi j hj => ?_, ih (hr.sublist (dropWhile_sublist _))⟩
    rw [same _ mem_cons_self i hi w mem_cons_self]
    refine (dropWhile_ne hw hr j ?_).symm
    rw [← runs_flatten bits (rest.dropWhile _)]
    exact mem_flatten_of_mem hs hj

/-! ## The insertion sort -/

theorem insert_perm (key : Nat → Nat) (x : Nat) (l : List Nat) : insert key x l ~ x :: l := by
  induction l with
  | nil => exact .refl _
  | cons y t ih =>
    rw [insert]
    split
    · exact (ih.cons y).trans (.swap x y t)
    · exact .refl _

theorem insertion_stable (key : Nat → Nat) (run : List Nat) : StableSort (byKey key) run (insertion key run) := by
  -- `sorted` holds `done` from its end
  have go : ∀ (rest done sorted : List Nat), sorted ~ done →
      (sorted.Pairwise fun b a => key a ≤ key b ∧ (key b ≤ key a → [a, b] <+ done)) →
      (rest.foldl (fun sorted idx => insert key idx sorted) sorted) ~ done ++ rest ∧
      (rest.foldl (fun sorted idx => insert key idx sorted) sorted).Pairwise
        fun b a => key a ≤ key b ∧ (key b ≤ key a → [a, b] <+ done ++ rest) := by
    intro rest
    induction rest with
    | nil => intro done sorted p h; rw [append_nil]; exact ⟨p, h⟩
    | cons x rest ih =>
      intro done sorted p h
      have next := ih (done ++ [x]) (insert key x sorted)
        ((insert_perm key x sorted).trans ((p.cons x).trans (perm_append_singleton x done).symm)) ?_
      · rwa [append_assoc, singleton_append] at next
      have before : ∀ y ∈ sorted, [y, x] <+ done ++ [x] := fun y hy =>
        (singleton_sublist.mpr (p.subset hy)).append (Sublist.refl [x])
      replace h : sorted.Pairwise fun b a => key a ≤ key b ∧ (key b ≤ key a → [a, b] <+ done ++ [x]) :=
        h.imp fun q => ⟨q.1, fun e => (q.2 e).trans (sublist_append_left _ _)⟩
      clear p ih
      induction sorted with
      | nil => exact pairwise_singleton _ _
      | cons y t ih' =>
        have ⟨hy, ht⟩ := pairwise_cons.mp h
        rw [insert]
        split
        · rename_i lt
          refine pairwise_cons.mpr ⟨fun z hz => ?_, ih' (fun z hz => before z (mem_cons_of_mem _ hz)) ht⟩
          rcases mem_cons.mp ((insert_perm key x t).subset hz) with rfl | hz
          · exact ⟨by omega, fun e => by omega⟩
          · exact hy z hz
        · rename_i ge
          refine pairwise_cons.mpr ⟨fun z hz => ⟨?_, fun _ => before z hz⟩, h⟩
          rcases mem_cons.mp hz with rfl | hz
          · omega
          · have := (hy z hz).1; omega
  have ⟨p, h⟩ := go run [] [] (.refl _) .nil
  rw [nil_append] at p h
  refine ⟨(reverse_perm _).trans p, pairwise_reverse.mpr (h.imp fun q => ?_)⟩
  simpa [byKey] using q

/-! ## The whole function -/

theorem foldl_min (key : Nat → Nat) (l : List Nat) : ∀ top, let lo := l.foldl (fun lo i => min lo (key i)) top
    lo ≤ top ∧ (∀ i ∈ l, lo ≤ key i) ∧ (lo = top ∨ ∃ i ∈ l, key i = lo) := by
  induction l with
  | nil => intro top; simp
  | cons x l ih =>
    intro top
    have ⟨a, b, c⟩ := ih (min top (key x))
    simp only [foldl_cons] at a b c ⊢
    refine ⟨by omega, fun i hi => ?_, ?_⟩
    · rcases mem_cons.mp hi with rfl | hi
      · omega
      · exact b i hi
    · rcases c with c | ⟨i, hi, e⟩
      · by_cases h : top ≤ key x
        · left; omega
        · exact .inr ⟨x, mem_cons_self, by omega⟩
      · exact .inr ⟨i, mem_cons_of_mem _ hi, e⟩

theorem foldl_max (key : Nat → Nat) (l : List Nat) : ∀ low, let hi := l.foldl (fun hi i => max hi (key i)) low
    low ≤ hi ∧ (∀ i ∈ l, key i ≤ hi) ∧ (hi = low ∨ ∃ i ∈ l, key i = hi) := by
  induction l with
  | nil => intro low; simp
  | cons x l ih =>
    intro low
    have ⟨a, b, c⟩ := ih (max low (key x))
    simp only [foldl_cons] at a b c ⊢
    refine ⟨by omega, fun i hi => ?_, ?_⟩
    · rcases mem_cons.mp hi with rfl | hi
      · omega
      · exact b i hi
    · rcases c with c | ⟨i, hi, e⟩
      · by_cases h : key x ≤ low
        · left; omega
        · exact .inr ⟨x, mem_cons_self, by omega⟩
      · exact .inr ⟨i, mem_cons_of_mem _ hi, e⟩

theorem argsort_stable {key : Nat → Nat} {top : Nat} (ht : top < 2 ^ 64) (leave : List Nat → Bool)
    (junk : Nat → Nat → Nat) : ∀ (fuel : Nat) (l : List Nat), l.length ≤ fuel → l.Nodup → (∀ i ∈ l, key i ≤ top) →
      StableSort (byKey key) l (argsort key top leave junk fuel l) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hl nd _
    have : l = [] := length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨.refl _, .nil⟩
  | succ fuel ih =>
    intro l hl nd keys
    rw [argsort]
    dsimp only
    split
    · exact stableSort_mergeSort (preorder_key key) nd
    rename_i size
    simp only [not_or, Nat.not_lt] at size
    obtain ⟨many, few, -⟩ := size
    have ⟨_, lo_le, lo_at⟩ := foldl_min key l top
    have ⟨_, le_hi, hi_at⟩ := foldl_max key l 0
    generalize l.foldl (fun lo i => min lo (key i)) top = lo at *
    generalize l.foldl (fun hi i => max hi (key i)) 0 = hi at *
    have ⟨i0, m0⟩ := exists_mem_of_length_pos (l := l) (by omega)
    have lo_at : ∃ i ∈ l, key i = lo := lo_at.elim
      (fun e => ⟨i0, m0, by have := keys i0 m0; have := lo_le i0 m0; omega⟩) id
    have hi_at : ∃ i ∈ l, key i = hi := hi_at.elim (fun e => ⟨i0, m0, by have := le_hi i0 m0; omega⟩) id
    split
    · rename_i e
      refine ⟨.refl _, (in_order l).imp_of_mem fun {a b} ha hb h => ⟨?_, fun _ => h⟩⟩
      have := lo_le b hb; have := le_hi a ha
      simp only [byKey, decide_eq_true_eq]; omega
    rename_i ne
    obtain ⟨ilo, mlo, elo⟩ := lo_at
    obtain ⟨ihi, mhi, ehi⟩ := hi_at
    have lt : lo < hi := by have := le_hi ilo mlo; omega
    have hi_top := keys ihi mhi
    have ⟨p1, p2, p3⟩ := radixBits_spec (v := l.length - 1) (by omega)
    have ⟨s1, s2, s3⟩ := radixBits_spec (v := hi - lo) (by omega)
    generalize radixBits (l.length - 1) = pbits at *
    generalize radixBits (hi - lo) = span at *
    have ⟨p4, p5⟩ := p3 (by omega)
    have ⟨s4, s5⟩ := s3 (by omega)
    have pb : pbits ≤ 32 := by
      have : 2 ^ (pbits - 1) < 2 ^ 32 := by omega
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp this
      omega
    generalize hpass : (min span (min (64 - pbits) (pbits + 12)) + 7) / 8 = passes
    generalize hk : min span (min (64 - pbits) (8 * passes)) = kbits
    generalize hs : span - kbits = shift
    have hb : (hi - lo) / 2 ^ shift < 2 ^ kbits := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show kbits + shift = span by omega]
      exact s1
    have ⟨sorted, back, read⟩ := words_sorted (key := key) (l := l) (lo := lo) (hi := hi) (pbits := pbits) (shift := shift)
      (kbits := kbits) (passes := passes) junk (by omega) p1 le_hi hb (by omega) (by omega)
    generalize (range l.length).map _ = words at *
    generalize sortWords junk pbits words passes = a at *
    generalize hout : (fun w => l.getD (w &&& (2 ^ pbits - 1)) 0) = out at *
    have leading : StableSort (byKey fun i => (key i - lo) / 2 ^ shift) l (a.map out) := by
      have := stable_map (le' := byKey fun i => (key i - lo) / 2 ^ shift) (f := out) sorted
        fun x hx y hy => by simp only [byKey, (read x hx).2, (read y hy).2]
      rwa [back] at this
    split
    · rename_i zero
      refine stable_congr leading fun x hx y hy => ?_
      have := lo_le x hx; have := lo_le y hy
      simp only [byKey, zero, Nat.pow_zero, Nat.div_one, decide_eq_decide]
      omega
    rename_i shifted
    have flat := runs_flatten (fun w => w >>> pbits) a
    have ofRun {r : List Nat} (hr : r ∈ runs (fun w => w >>> pbits) a) : r <+ a := by
      have := sublist_flatten_of_mem hr
      rwa [flat] at this
    have bitsOf {r : List Nat} (hr : r ∈ runs (fun w => w >>> pbits) a) {w : Nat} (hw : w ∈ r) :
        (key (out w) - lo) / 2 ^ shift = w >>> pbits := (read w (sorted.perm.subset ((ofRun hr).subset hw))).2.symm
    have := repair (key := key) (bits := fun i => (key i - lo) / 2 ^ shift) (l := l)
      (runs := (runs (fun w => w >>> pbits) a).map fun r => (r.map out,
        if 16 < (r.map out).length then argsort key top leave junk fuel (r.map out) else insertion key (r.map out)))
      (lead_mono key lo shift) (by rw [map_map]; simpa [Function.comp_def, ← map_flatten, flat] using leading) ?_ ?_
    · rwa [map_map] at this
    · refine pairwise_map.mpr ((runs_apart _ a ?_).imp_of_mem fun {r s} hr hs h i hi j hj => ?_)
      · exact sorted.pairwise.imp fun q => by simpa [byKey] using q.1
      · obtain ⟨w, hw, rfl⟩ := mem_map.mp hi
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rw [bitsOf hr hw, bitsOf hs hx]
        exact h w hw x hx
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hq
      dsimp only
      split
      · have sub : r.map out <+ a.map out := (ofRun hr).map out
        refine ih _ ?_ (sub.nodup (leading.perm.nodup_iff.mpr nd)) fun i hi => keys i (leading.perm.subset (sub.subset hi))
        -- a run is shorter than the list, since the bits of `lo` and `hi` differ
        have len : (a.map out).length = l.length := leading.perm.length_eq
        have le := sub.length_le
        by_cases e : (r.map out).length = (a.map out).length
        · exfalso
          have all := (ofRun hr).eq_of_length (by simpa using e)
          subst all
          obtain ⟨w, hw, ew⟩ := mem_map.mp (leading.perm.symm.subset mlo)
          obtain ⟨x, hx, ex⟩ := mem_map.mp (leading.perm.symm.subset mhi)
          have same := runs_same _ _ _ hr w hw x hx
          rw [← bitsOf hr hw, ← bitsOf hr hx, ew, ex, elo, ehi, Nat.sub_self, Nat.zero_div] at same
          have : 2 ^ shift ≤ hi - lo := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) s5
          have := (Nat.div_pos_iff.mpr ⟨Nat.two_pow_pos shift, this⟩)
          omega
        · omega
      · exact insertion_stable key _

/-- **`radix_argsort_` returns what a stable sort by the key returns**, for positions in any order, any rule for
leaving a list to timsort, and any earlier contents of the buffers. -/
theorem argsort_eq {key : Nat → Nat} {top : Nat} (ht : top < 2 ^ 64) (leave : List Nat → Bool)
    (junk : Nat → Nat → Nat) {fuel : Nat} {l : List Nat} (hl : l.length ≤ fuel) (nd : l.Nodup) (keys : ∀ i ∈ l, key i ≤ top) :
    argsort key top leave junk fuel l = l.mergeSort (byKey key) :=
  (argsort_stable ht leave junk fuel l hl nd keys).unique nd (stableSort_mergeSort (preorder_key key) nd)

/-! ## Keys of integers and dates, from the word -/

/-- `u ^= sign` -/
theorem flip_eq {n u : Nat} (hu : u < 2 ^ (n + 1)) : u ^^^ 2 ^ n = if u < 2 ^ n then u + 2 ^ n else u - 2 ^ n := by
  have two := Nat.two_pow_pos n
  have q : (u ^^^ 2 ^ n) / 2 ^ n = u / 2 ^ n ^^^ 1 := by rw [Nat.xor_div_two_pow, Nat.div_self two]
  have r : (u ^^^ 2 ^ n) % 2 ^ n = u % 2 ^ n := by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have e := Nat.div_add_mod (u ^^^ 2 ^ n) (2 ^ n)
  rw [q, r] at e
  rw [Nat.pow_succ] at hu
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h] at e
    simp at e
    omega
  · have one : u / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have := Nat.div_add_mod u (2 ^ n)
    rw [one] at e this
    simp at e
    omega

/-- The number that a word of `n + 1` bits stands for -/
def value (signed : Bool) (n u : Nat) : Int := if signed ∧ 2 ^ n ≤ u then (u : Int) - 2 ^ (n + 1) else u

/-- `radix_key` for integers of `n + 1` bits -/
def intKey (signed reverse : Bool) (n u : Nat) : Nat :=
  let u := if signed then u ^^^ 2 ^ n else u
  if reverse then 2 ^ (n + 1) - 1 - u else u

theorem intKey_lt (signed reverse : Bool) {n u v : Nat} (hu : u < 2 ^ (n + 1)) (hv : v < 2 ^ (n + 1)) :
    intKey signed reverse n u < intKey signed reverse n v ↔
      if reverse then value signed n v < value signed n u else value signed n u < value signed n v := by
  have e : ((2 ^ (n + 1) : Nat) : Int) = 2 ^ (n + 1) := by simp
  simp only [intKey, value, flip_eq hu, flip_eq hv, ← e]
  rw [Nat.pow_succ] at hu hv ⊢
  generalize 2 ^ n = s at *
  cases signed <;> cases reverse <;> simp <;> (repeat' split) <;> omega

/-- `radix_key` for dates and time spans. NaT is the word `2 ^ 63`. -/
def dateWord (reverse : Bool) (u : Nat) : Nat := dateKey reverse (u ^^^ 2 ^ 63)

/-- NaT is last in both directions. -/
theorem dateWord_lt (reverse : Bool) {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    dateWord reverse u < dateWord reverse v ↔ u ≠ 2 ^ 63 ∧ (v = 2 ^ 63 ∨
      if reverse then value true 63 v < value true 63 u else value true 63 u < value true 63 v) := by
  have fu := flip_eq (n := 63) hu
  have fv := flip_eq (n := 63) hv
  rw [dateWord, dateWord, dateKey_lt reverse (by rw [fu]; split <;> omega) (by rw [fv]; split <;> omega), fu, fv]
  simp only [value]
  cases reverse <;> simp <;> (repeat' split) <;> omega

/-! ## Planted errors -/

/-- With `<=` in place of `<` the insertion sort is not stable. -/
def insertLate (key : Nat → Nat) (idx : Nat) : List Nat → List Nat
  | [] => [idx]
  | x :: rest => if key idx ≤ key x then x :: insertLate key idx rest else idx :: x :: rest

theorem insertLate_differs :
    ([0, 1].foldl (fun sorted idx => insertLate (fun _ => 0) idx sorted) []).reverse ≠ insertion (fun _ => 0) [0, 1] := by
  decide

/-- A counter that is too narrow puts two buckets in one place. Here it has 1 bit, for a list of 2 positions. -/
theorem narrow_counter_differs :
    (0 + [0, 0].countP fun w => w == 0) % 2 ^ 1 ≠ below id [0, 0] 1 := by
  decide

end AsIf.Optimizations.RadixArgsort
