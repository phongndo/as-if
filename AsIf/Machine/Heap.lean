import AsIf.Machine.Memory
import AsIf.Math64.C

/-!
The memory that a function works on, apart from its stack frame and the program: arrays of the
caller and blocks of `calloc`.

`h.words k p n` is the array of `n` elements of `k` bytes at `p`, and `h.fill k p l` is the heap
with the elements `l` there. `h.alloc p n` has a new block of `n` zero bytes, and `h.free p n` is
without it. A byte that cannot be read is 0 in a heap. So two heaps with the same bytes and
permissions are equal, and a function that frees all that it allocates gives back the heap that it
got (`free_alloc`, `free_fill`).
-/

namespace AsIf.Machine

open AsIf.Math64

/-- The memory of a state apart from a heap: what may be read and written there, and the blocks of
`calloc`. -/
structure Rest where
  rd : Nat → Bool
  wr : Nat → Bool
  live : Nat → Option Nat

/-- The state with only this part of its memory. -/
def Rest.of (R : Rest) (s : State) : State := { s with rd := R.rd, wr := R.wr, live := R.live }

structure Heap where
  mem : Mem
  rd : Nat → Bool
  wr : Nat → Bool
  /-- The size of the block of `calloc` at an address, until it is free. -/
  live : Nat → Option Nat
  out : ∀ a, rd a = false → mem a = 0#8
  sub : ∀ a, wr a = true → rd a = true

/-- `a` is one of the `n` addresses from `p` on. -/
def span (p n a : Nat) : Bool := Nat.ble p a && Nat.blt a (p+n)

theorem span_iff {p n a : Nat} : span p n a = true ↔ p ≤ a ∧ a < p + n := by
  simp only [span, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

theorem span_not {p n a : Nat} : span p n a = false ↔ a < p ∨ p + n ≤ a := by
  rw [← Bool.not_eq_true, span_iff]; omega

/-- Two ranges of addresses do not meet. -/
def Apart (p n q k : Nat) : Prop := p + n ≤ q ∨ q + k ≤ p

theorem Apart.symm {p n q k : Nat} (h : Apart p n q k) : Apart q k p n := Or.symm h

theorem Apart.not {p n q k a : Nat} (h : Apart p n q k) (i : span p n a = true) :
    span q k a = false := by
  rw [span_iff] at i
  rw [span_not]
  unfold Apart at h
  omega

namespace Heap

variable {h h' : Heap} {k p n q m : Nat} {w : Bool} {l l' : List W64}

theorem ext (e : ∀ a, h.mem a = h'.mem a) (r : ∀ a, h.rd a = h'.rd a) (v : ∀ a, h.wr a = h'.wr a)
    (u : ∀ a, h.live a = h'.live a) : h = h' := by
  cases h; cases h'
  cases funext e; cases funext r; cases funext v; cases funext u
  rfl

/-- A byte that cannot be read cannot be written. -/
theorem wr_out {a : Nat} (e : h.rd a = false) : h.wr a = false := by
  cases w : h.wr a with
  | false => rfl
  | true => rw [h.sub a w] at e; cases e

def empty : Heap := ⟨fun _ => 0#8, fun _ => false, fun _ => false, fun _ => none, fun _ _ => rfl,
  fun _ h => nomatch h⟩

/-- Byte `j` of an array with elements of `k` bytes. -/
def byteAt (k : Nat) (l : List W64) (j : Nat) : Byte :=
  BitVec.ofNat 8 ((l.getD (j/k) 0#64).toNat / 256^(j%k))

/-- The elements `l` of `k` bytes from `p` on, where the heap can be written. -/
def fill (k : Nat) (h : Heap) (p : Nat) (l : List W64) : Heap where
  mem := fun a => cond (h.wr a && span p (k*l.length) a) (byteAt k l (a-p)) (h.mem a)
  rd := h.rd
  wr := h.wr
  live := h.live
  out := fun a e => by rw [wr_out e]; exact h.out a e
  sub := h.sub

/-- The `n` low bytes of `v` from `p` on, where the heap can be written. -/
def store (h : Heap) (p n v : Nat) : Heap where
  mem := fun a => cond (h.wr a) (h.mem.write p n v a) (h.mem a)
  rd := h.rd
  wr := h.wr
  live := h.live
  out := fun a e => by rw [wr_out e]; exact h.out a e
  sub := h.sub

/-- The `n` elements of `k` bytes from `p` on. -/
def words (k : Nat) (h : Heap) (p n : Nat) : List W64 :=
  (List.range n).map fun i => BitVec.ofNat 64 (h.mem.read (p + k*i) k)

/-- The heap has `n` elements of `k` bytes at `p`, which can be written if `w`. -/
structure Array (k : Nat) (h : Heap) (p n : Nat) (w : Bool) : Prop where
  room : p + k*n ≤ 2^64
  ok : ∀ a, span p (k*n) a = true → cond w h.wr h.rd a = true

/-- With a new block of zeros. -/
def alloc (h : Heap) (p n : Nat) : Heap where
  mem := fun a => cond (span p n a) 0#8 (h.mem a)
  rd := fun a => span p n a || h.rd a
  wr := fun a => span p n a || h.wr a
  live := fun q => cond (Nat.beq q p) (some n) (h.live q)
  out := fun a e => by
    rw [Bool.or_eq_false_iff] at e
    rw [e.1, Bool.cond_false, h.out a e.2]
  sub := fun a e => by
    rw [Bool.or_eq_true] at e ⊢
    exact e.imp id (h.sub a)

/-- Without the block of `n` bytes at `p`. -/
def free (h : Heap) (p n : Nat) : Heap where
  mem := fun a => cond (span p n a) 0#8 (h.mem a)
  rd := fun a => !span p n a && h.rd a
  wr := fun a => !span p n a && h.wr a
  live := fun q => cond (Nat.beq q p) none (h.live q)
  out := fun a e => by
    cases i : span p n a with
    | true => rfl
    | false => rw [i, Bool.not_false, Bool.true_and] at e; exact h.out a e
  sub := fun a e => by
    rw [Bool.and_eq_true] at e ⊢
    exact ⟨e.1, h.sub a e.2⟩

/-- Nothing is at the `n` bytes from `p` on. -/
structure Fresh (h : Heap) (p n : Nat) : Prop where
  live : h.live p = none
  rd : ∀ a, span p n a = true → h.rd a = false

/-- The memory of `s` is `R` and the heap `h`, and they do not meet. -/
structure In (h : Heap) (R : Rest) (s : State) : Prop where
  mem : ∀ a, h.rd a = true → s.mem a = h.mem a
  rd : ∀ a, s.rd a = (R.rd a || h.rd a)
  wr : ∀ a, s.wr a = (R.wr a || h.wr a)
  live : ∀ p, s.live p = (h.live p).or (R.live p)
  apart : ∀ a, h.rd a = true → R.rd a = false
  old : ∀ p, (h.live p).isSome = true → R.live p = none

/-- Every state is itself with the empty heap. -/
theorem In.empty (s : State) : Heap.empty.In ⟨s.rd, s.wr, s.live⟩ s where
  mem := fun _ h => nomatch h
  rd := fun _ => (Bool.or_false _).symm
  wr := fun _ => (Bool.or_false _).symm
  live := fun _ => rfl
  apart := fun _ h => nomatch h
  old := fun _ h => nomatch h

theorem In.of_empty {s t : State} (h : Heap.empty.In ⟨s.rd, s.wr, s.live⟩ t) :
    t.rd = s.rd ∧ t.wr = s.wr ∧ t.live = s.live :=
  ⟨funext fun a => (h.rd a).trans (Bool.or_false _),
    funext fun a => (h.wr a).trans (Bool.or_false _), funext h.live⟩

theorem In.rd_rest {R : Rest} {s : State} (i : h.In R s) {a : Nat} (e : R.rd a = true) :
    s.rd a = true := by rw [i.rd, e]; rfl

theorem In.wr_rest {R : Rest} {s : State} (i : h.In R s) {a : Nat} (e : R.wr a = true) :
    s.wr a = true := by rw [i.wr, e]; rfl

theorem In.rd_heap {R : Rest} {s : State} (i : h.In R s) {a : Nat} (e : h.rd a = true) :
    s.rd a = true := by rw [i.rd, e]; exact Bool.or_true _

theorem In.wr_heap {R : Rest} {s : State} (i : h.In R s) {a : Nat} (e : h.wr a = true) :
    s.wr a = true := by rw [i.wr, e]; exact Bool.or_true _

/-- A byte of the rest is not in the heap. -/
theorem In.not_heap {R : Rest} {s : State} (i : h.In R s) {a : Nat} (e : R.rd a = true) :
    h.rd a = false := by
  cases g : h.rd a with
  | false => rfl
  | true => rw [i.apart a g] at e; cases e

/-- A chunk of the rest cannot be written through the heap. -/
theorem In.wr_not {R : Rest} {s : State} (i : h.In R s) {a : Nat} (r : R.rd a = true)
    (w : R.wr a = false) : s.wr a = false := by
  rw [i.wr, w, wr_out (i.not_heap r)]; rfl

/-- The relation is about the memory of a state only, and about its bytes in the heap. -/
theorem In.congr {R : Rest} {s t : State} (i : h.In R s) (rd : t.rd = s.rd) (wr : t.wr = s.wr)
    (live : t.live = s.live) (mem : ∀ a, h.rd a = true → t.mem a = s.mem a) : h.In R t where
  mem := fun a e => (mem a e).trans (i.mem a e)
  rd := by rw [rd]; exact i.rd
  wr := by rw [wr]; exact i.wr
  live := by rw [live]; exact i.live
  apart := i.apart
  old := i.old

/-- A store to the heap. -/
theorem In.store {R : Rest} {s : State} (i : h.In R s) {v : Nat}
    (al : allowed h.wr p n = true) :
    (h.store p n v).In R { s with mem := s.mem.write p n v } where
  mem := fun a e => by
    show s.mem.write p n v a = cond (h.wr a) (h.mem.write p n v a) (h.mem a)
    have m := i.mem a e
    by_cases g : p ≤ a ∧ a < p + n
    · rw [allowed_at al g.1 g.2, Bool.cond_true, Mem.write_in _ _ g.1 g.2, Mem.write_in _ _ g.1 g.2]
    · rw [Mem.write_out _ _ (by omega), Mem.write_out _ _ (by omega), m]
      cases h.wr a <;> rfl
  rd := i.rd
  wr := i.wr
  live := i.live
  apart := i.apart
  old := i.old

/-! ## Arrays -/

theorem Array.rd (a : h.Array k p n w) {x : Nat} (i : span p (k*n) x = true) : h.rd x = true := by
  have e := a.ok x i
  cases w with
  | false => exact e
  | true => exact h.sub x e

theorem Array.read (a : h.Array k p n w) : h.Array k p n false := ⟨a.room, fun _ i => a.rd i⟩

theorem elem_le {i : Nat} (lt : i < n) : k*i + k ≤ k*n := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k lt

/-- An access to one element. -/
theorem Array.get (a : h.Array k p n w) {i : Nat} (lt : i < n) :
    allowed (cond w h.wr h.rd) (p + k*i) k = true := by
  have e := elem_le (k := k) lt
  have r := a.room
  exact allowed_iff_range.2 ⟨by omega, fun x le g => a.ok x (span_iff.2 (by omega))⟩

theorem Array.fill (a : h.Array k p n w) : (h.fill m q l).Array k p n w := ⟨a.room, a.ok⟩

theorem Array.store (a : h.Array k p n w) {v : Nat} : (h.store q m v).Array k p n w :=
  ⟨a.room, a.ok⟩

@[simp] theorem words_length : (h.words k p n).length = n := by
  unfold words; rw [List.length_map, List.length_range]

theorem words_getD {i : Nat} (lt : i < n) :
    (h.words k p n).getD i 0#64 = BitVec.ofNat 64 (h.mem.read (p + k*i) k) := by
  unfold words
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]; rfl

theorem words_congr (e : ∀ a, span p (k*n) a = true → h.mem a = h'.mem a) :
    h.words k p n = h'.words k p n := by
  refine List.map_congr_left fun i m => ?_
  have lt := elem_le (k := k) (List.mem_range.1 m)
  exact congrArg _ (Mem.read_congr fun j g => e _ (span_iff.2 (by omega)))

/-- Writes elsewhere do not change an array. -/
theorem words_fill_apart {j : Nat} (a : Apart p (k*n) q (j*l.length)) :
    (h.fill j q l).words k p n = h.words k p n :=
  words_congr fun x i => by
    show cond (h.wr x && span q (j*l.length) x) _ _ = _
    rw [a.not i, Bool.and_false, Bool.cond_false]

theorem byteAt_elem {i j : Nat} (lt : j < k) :
    byteAt k l (k*i + j) = BitVec.ofNat 8 ((l.getD i 0#64).toNat / 256^j) := by
  unfold byteAt
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt lt]

theorem elem_split {x : Nat} (i : span p (k*n) x = true) :
    ∃ i j, i < n ∧ j < k ∧ x = p + (k*i + j) := by
  rw [span_iff] at i
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by subst z; omega
  refine ⟨(x-p)/k, (x-p)%k, Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ k0, ?_⟩
  rw [Nat.div_add_mod]; omega

theorem read_fill (a : h.Array k p l.length true) {i : Nat} (lt : i < l.length) :
    (h.fill k p l).mem.read (p + k*i) k = (l.getD i 0#64).toNat % 256^k := by
  have e := elem_le (k := k) lt
  refine Mem.read_eq fun j g => ?_
  have m : span p (k*l.length) (p + k*i + j) = true := span_iff.2 (by omega)
  show (cond (h.wr _ && span p (k*l.length) _) _ _ : Byte).toNat = _
  rw [show h.wr (p + k*i + j) = true from a.ok _ m, m, Bool.and_true, Bool.cond_true,
    show p + k*i + j - p = k*i + j by omega, byteAt_elem g, BitVec.toNat_ofNat]

/-- An array holds what was written, if the elements have at most `k` bytes. -/
theorem words_fill (a : h.Array k p l.length true) (b : ∀ x ∈ l, x.toNat < 256^k) :
    (h.fill k p l).words k p l.length = l := by
  refine List.ext_getElem words_length fun i g g' => ?_
  have e := words_getD (h := h.fill k p l) (k := k) (p := p) g'
  rw [read_fill a g', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem g, List.getElem?_eq_getElem g', Option.getD_some, Option.getD_some,
    Nat.mod_eq_of_lt (b _ (List.getElem_mem g'))] at e
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same for limbs. -/
theorem words_fill_limbs (a : h.Array 8 p l.length true) : (h.fill 8 p l).words 8 p l.length = l :=
  words_fill a fun x _ => by rw [pow256]; exact x.isLt

/-- An array with its own contents. -/
theorem fill_words (hk : k ≤ 8) : h.fill k p (h.words k p n) = h := by
  refine ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x && span p (k*(h.words k p n).length) x) _ _ = _
  rw [words_length]
  cases i : span p (k*n) x with
  | false => rw [Bool.and_false]; rfl
  | true =>
    cases h.wr x with
    | false => rfl
    | true =>
      obtain ⟨i, j, lt, g, rfl⟩ := elem_split i
      rw [Bool.and_true, Bool.cond_true, Nat.add_sub_cancel_left, byteAt_elem g, words_getD lt,
      Mem.toNat_read _ _ hk]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Mem.read_byte _ _ g, Nat.add_assoc]

/-- The last write counts. -/
theorem fill_fill (e : l.length = l'.length) : (h.fill k p l).fill k p l' = h.fill k p l' := by
  refine ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x && span p (k*l'.length) x) _ (cond (h.wr x && span p (k*l.length) x) _ _)
    = cond _ _ _
  rw [e]
  cases h.wr x && span p (k*l'.length) x <;> rfl

theorem fill_comm {j : Nat} (a : Apart p (k*l.length) q (j*l'.length)) :
    (h.fill k p l).fill j q l' = (h.fill j q l').fill k p l := by
  refine ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x && span q (j*l'.length) x) _ (cond (h.wr x && span p (k*l.length) x) _ _)
    = cond (h.wr x && span p (k*l.length) x) _ (cond (h.wr x && span q (j*l'.length) x) _ _)
  cases i : span p (k*l.length) x with
  | true => rw [a.not i]; cases h.wr x <;> rfl
  | false => cases h.wr x <;> rfl

/-- A write of one element. -/
theorem store_fill {i : Nat} (lt : i < l.length) (v : W64) :
    (h.fill k p l).store (p + k*i) k v.toNat = h.fill k p (l.set i v) := by
  refine ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x) (Mem.write _ _ _ _ x) (cond (h.wr x && span p (k*l.length) x) _ _)
    = cond (h.wr x && span p (k*(l.set i v).length) x) _ _
  rw [List.length_set]
  cases w : h.wr x with
  | false => rfl
  | true =>
  rw [Bool.true_and, Bool.cond_true]
  have le := elem_le (k := k) lt
  cases r : span p (k*l.length) x with
  | false =>
    rw [span_not] at r
    rw [Mem.write_out _ _ (by omega)]
    show cond (h.wr x && span p (k*l.length) x) _ _ = _
    rw [span_not.2 r, Bool.and_false]; rfl
  | true =>
    obtain ⟨i', j, lt', g, rfl⟩ := elem_split r
    rw [Bool.cond_true, Nat.add_sub_cancel_left, byteAt_elem g, List.getD_eq_getElem?_getD]
    by_cases e : i = i'
    · subst e
      rw [List.getElem?_set_self lt, Option.getD_some, ← Nat.add_assoc, Mem.write_add_apply _ _ _ g]
    · have far : p + (k*i' + j) < p + k*i ∨ p + k*i + k ≤ p + (k*i' + j) := by
        rcases Nat.lt_or_gt_of_ne e with c | c
        · have := elem_le (k := k) c; omega
        · have := elem_le (k := k) c; omega
      rw [List.getElem?_set_ne e, Mem.write_out _ _ far]
      show cond (h.wr _ && span p (k*l.length) _) _ _ = _
      rw [w, r, Bool.and_true, Bool.cond_true, Nat.add_sub_cancel_left, byteAt_elem g,
        List.getD_eq_getElem?_getD]

/-! ## Blocks -/

theorem Array.alloc (a : h.Array k p n w) : (h.alloc q m).Array k p n w :=
  ⟨a.room, fun x i => by
    have e := a.ok x i
    cases w with
    | false => exact Bool.or_eq_true_iff.2 (.inr e)
    | true => exact Bool.or_eq_true_iff.2 (.inr e)⟩

/-- The new block is an array. -/
theorem alloc_array (room : p + k*n ≤ 2^64) (w : Bool) : (h.alloc p (k*n)).Array k p n w :=
  ⟨room, fun x i => by cases w <;> exact Bool.or_eq_true_iff.2 (.inl i)⟩

theorem alloc_live : (h.alloc p n).live p = some n := by
  show cond (Nat.beq p p) _ _ = _
  rw [Nat.beq_refl]; rfl

theorem alloc_words : (h.alloc p (k*n)).words k p n = limbs n := by
  refine List.ext_getElem (by rw [words_length, limbs, List.length_replicate]) fun i g _ => ?_
  rw [words_length] at g
  have e := words_getD (h := h.alloc p (k*n)) (k := k) (p := p) g
  have z : (h.alloc p (k*n)).mem.read (p + k*i) k = 0 % 256^k := Mem.read_eq fun j lt => by
    have le := elem_le (k := k) g
    show (cond (span p (k*n) _) 0#8 _ : Byte).toNat = _
    rw [span_iff.2 (by omega), Nat.zero_div]; rfl
  rw [z, Nat.zero_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [words_length]),
    Option.getD_some] at e
  rw [e]
  simp only [limbs, List.getElem_replicate]

theorem alloc_words_apart (a : Apart q (k*n) p m) : (h.alloc p m).words k q n = h.words k q n :=
  words_congr fun x i => by
    show cond (span p m x) _ _ = _
    rw [a.not i]; rfl

/-- A new block does not meet an array. -/
theorem Fresh.apart (f : h.Fresh p m) (a : h.Array k q n w) (hm : 0 < m) (hn : 0 < k*n) :
    Apart p m q (k*n) := by
  unfold Apart
  refine Decidable.byContradiction fun c => ?_
  have r := f.rd (max p q) (span_iff.2 (by omega))
  rw [a.rd (span_iff.2 (by omega))] at r
  cases r

/-- `free` undoes `calloc`. -/
theorem free_alloc (f : h.Fresh p n) : (h.alloc p n).free p n = h := by
  refine ext (fun a => ?_) (fun a => ?_) (fun a => ?_) fun a => ?_
  · show cond (span p n a) _ (cond (span p n a) _ _) = _
    cases i : span p n a with
    | true => exact (h.out a (f.rd a i)).symm
    | false => rfl
  · show (!span p n a && (span p n a || h.rd a)) = _
    cases i : span p n a with
    | true => exact (f.rd a i).symm
    | false => rfl
  · show (!span p n a && (span p n a || h.wr a)) = _
    cases i : span p n a with
    | true => exact (wr_out (f.rd a i)).symm
    | false => rfl
  · show cond (Nat.beq a p) _ (cond (Nat.beq a p) _ _) = _
    cases e : Nat.beq a p with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact f.live.symm
    | false => rfl

/-- What was in a block does not matter after `free`. -/
theorem free_fill (le : k*l.length ≤ n) : (h.fill k p l).free p n = h.free p n := by
  refine ext (fun a => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (span p n a) _ (cond (h.wr a && span p (k*l.length) a) _ _) = cond _ _ _
  cases i : span p n a with
  | true => rfl
  | false =>
    rw [span_not] at i
    rw [show span p (k*l.length) a = false from span_not.2 (by omega), Bool.and_false]; rfl

/-- A write to another array can come first. -/
theorem free_fill_apart (a : Apart p n q (k*l.length)) :
    (h.fill k q l).free p n = (h.free p n).fill k q l := by
  refine ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (span p n x) _ (cond (h.wr x && span q (k*l.length) x) _ _)
    = cond ((!span p n x && h.wr x) && span q (k*l.length) x) _ (cond (span p n x) _ _)
  cases i : span p n x with
  | true => rw [a.not i, Bool.and_false]; rfl
  | false => rfl

theorem free_alloc_apart (a : Apart p n q m) (ne : p ≠ q) :
    (h.alloc q m).free p n = (h.free p n).alloc q m := by
  refine ext (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_
  · show cond (span p n x) _ (cond (span q m x) _ _) = cond (span q m x) _ (cond _ _ _)
    cases span p n x <;> cases span q m x <;> rfl
  · show (!span p n x && (span q m x || h.rd x)) = (span q m x || (!span p n x && h.rd x))
    cases i : span p n x with
    | true => rw [a.not i]; rfl
    | false => rfl
  · show (!span p n x && (span q m x || h.wr x)) = (span q m x || (!span p n x && h.wr x))
    cases i : span p n x with
    | true => rw [a.not i]; rfl
    | false => rfl
  · show cond (Nat.beq x p) _ (cond (Nat.beq x q) _ _) = cond (Nat.beq x q) _ (cond _ _ _)
    cases e : Nat.beq x p with
    | true =>
      rw [Nat.eq_of_beq_eq_true e]
      cases g : Nat.beq p q with
      | true => exact absurd (Nat.eq_of_beq_eq_true g) ne
      | false => rfl
    | false => rfl

end Heap

end AsIf.Machine
