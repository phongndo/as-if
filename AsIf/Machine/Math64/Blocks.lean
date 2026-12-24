import AsIf.Machine.Heap

/-!
A heap with several arrays of limbs at once.

`Blocks h bs K` says that the heap `K` is the heap `h` with the arrays `bs`: arrays of the caller,
which `h` has already, and own ones from `calloc`, which `h` does not have. Any two of them do not
meet. A function starts with the arrays of its caller (`start`, `borrow`), and each allocation,
call, store and `free` changes one entry of the list (`alloc`, `fill`, `store`, `free`). At the end
only the arrays of the caller are left, and `K` is `h` with their new contents (`give`, `nil`). The
order of the list has no meaning (`perm`).

The number `i` in these lemmas is a place in the list, and the proof that the list has a block there
is `rfl`. What a callee asks for comes from `part` (its array), `part_words` or `all_words` (the
contents) and `off` (two arrays do not meet). Use these with `have` and without an expected type, so
that `rfl` finds the block first. The `example` at the end of the file shows all of it.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- An array of limbs, and whether the function has allocated it. -/
structure Block where
  pos : Nat
  val : List W64
  own : Bool

namespace Block

/-- The number of bytes. -/
def size (b : Block) : Nat := 8*b.val.length

theorem size_mk {q n : Nat} {o : Bool} : (Block.mk q (limbs n) o).size = 8*n :=
  congrArg (8 * ·) List.length_replicate

/-- Two blocks do not meet. -/
def Off (b c : Block) : Prop := Apart b.pos b.size c.pos c.size

end Block

structure Blocks (h : Heap) (bs : List Block) (K : Heap) : Prop where
  array : ∀ b ∈ bs, K.Array 8 b.pos b.val.length true
  words : ∀ b ∈ bs, K.words 8 b.pos b.val.length = b.val
  apart : bs.Pairwise Block.Off
  some : ∀ b ∈ bs, 0 < b.size
  fresh : ∀ b ∈ bs, b.own = true → h.Fresh b.pos b.size
  live : ∀ b ∈ bs, b.own = true → K.live b.pos = Option.some b.size
  /-- The bytes outside of all blocks. -/
  mem : ∀ a, (∀ b ∈ bs, span b.pos b.size a = false) → K.mem a = h.mem a
  /-- The permissions outside of the own blocks. -/
  perms : ∀ a, (∀ b ∈ bs, b.own = true → span b.pos b.size a = false) →
    K.rd a = h.rd a ∧ K.wr a = h.wr a
  lives : ∀ q, (∀ b ∈ bs, b.own = true → q ≠ b.pos) → K.live q = h.live q

namespace Blocks

variable {h K : Heap} {b c : Block} {bs cs : List Block} {l : List W64} {q n m i j : Nat} {w : Bool}

theorem limbs_len {n : Nat} : (limbs n).length = n := List.length_replicate

theorem beq_no {i j : Nat} (e : i ≠ j) : Nat.beq i j = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact e

theorem erase_perm : ∀ {bs : List Block} {i : Nat}, bs[i]? = .some b →
    bs.Perm (b :: bs.eraseIdx i)
  | _::_, 0, g => by cases g; exact .refl _
  | a::_, _+1, g => ((erase_perm (by simpa using g)).cons a).trans (.swap b a _)

theorem set_perm : ∀ {bs : List Block} {i : Nat}, i < bs.length →
    (bs.set i c).Perm (c :: bs.eraseIdx i)
  | _::_, 0, _ => .refl _
  | a::_, _+1, g => ((set_perm (Nat.lt_of_succ_lt_succ g)).cons a).trans (.swap c a _)

theorem perm (e : bs.Perm cs) (v : Blocks h bs K) : Blocks h cs K where
  array := fun b m => v.array b (e.mem_iff.2 m)
  words := fun b m => v.words b (e.mem_iff.2 m)
  apart := (e.pairwise_iff fun a => Apart.symm a).1 v.apart
  some := fun b m => v.some b (e.mem_iff.2 m)
  fresh := fun b m => v.fresh b (e.mem_iff.2 m)
  live := fun b m => v.live b (e.mem_iff.2 m)
  mem := fun a f => v.mem a fun b m => f b (e.mem_iff.1 m)
  perms := fun a f => v.perms a fun b m => f b (e.mem_iff.1 m)
  lives := fun a f => v.lives a fun b m => f b (e.mem_iff.1 m)

/-- No block. -/
theorem start (h : Heap) : Blocks h [] h where
  array := fun _ m => nomatch m
  words := fun _ m => nomatch m
  apart := .nil
  some := fun _ m => nomatch m
  fresh := fun _ m => nomatch m
  live := fun _ m => nomatch m
  mem := fun _ _ => rfl
  perms := fun _ _ => ⟨rfl, rfl⟩
  lives := fun _ _ => rfl

theorem nil (v : Blocks h [] K) : K = h :=
  Heap.ext (fun a => v.mem a fun _ m => nomatch m) (fun a => (v.perms a fun _ m => nomatch m).1)
    (fun a => (v.perms a fun _ m => nomatch m).2) fun a => v.lives a fun _ m => nomatch m

/-! ### The first block -/

/-- One more array of the caller, with its contents. -/
theorem borrow (v : Blocks h bs K) (a : K.Array 8 q n true) (n0 : 0 < n)
    (o : ∀ b ∈ bs, Apart q (8*n) b.pos b.size) :
    Blocks h (⟨q, K.words 8 q n, false⟩ :: bs) K where
  array := List.forall_mem_cons.2 ⟨by rw [Heap.words_length]; exact a, v.array⟩
  words := List.forall_mem_cons.2 ⟨by rw [Heap.words_length], v.words⟩
  apart := List.pairwise_cons.2 ⟨fun b m => by
    unfold Block.Off Block.size
    rw [Heap.words_length]; exact o b m, v.apart⟩
  some := List.forall_mem_cons.2 ⟨by unfold Block.size; rw [Heap.words_length]; omega, v.some⟩
  fresh := List.forall_mem_cons.2 ⟨fun e => (nomatch e), v.fresh⟩
  live := List.forall_mem_cons.2 ⟨fun e => (nomatch e), v.live⟩
  mem := fun a f => v.mem a (List.forall_mem_cons.1 f).2
  perms := fun a f => v.perms a (List.forall_mem_cons.1 f).2
  lives := fun a f => v.lives a (List.forall_mem_cons.1 f).2

theorem alloc_first (v : Blocks h bs K) (f : K.Fresh q (8*n)) (n0 : 0 < n)
    (room : q + 8*n ≤ 2^64) : Blocks h (⟨q, limbs n, true⟩ :: bs) (K.alloc q (8*n)) := by
  have len : (limbs n).length = n := List.length_replicate
  have off (b : Block) (hb : b ∈ bs) : Apart q (8*n) b.pos b.size :=
    f.apart (v.array b hb) (by omega) (v.some b hb)
  have old (a : Nat) (e : span q (8*n) a = true) (b : Block) (hb : b ∈ bs) :
      span b.pos b.size a = false := (off b hb).not e
  have ne (b : Block) (hb : b ∈ bs) (o : b.own = true) : q ≠ b.pos := fun e => by
    have := v.live b hb o
    rw [← e, f.live] at this; cases this
  have fr : h.Fresh q (8*n) :=
    ⟨(v.lives q ne).symm.trans f.live, fun a e =>
      (v.perms a fun b hb _ => old a e b hb).1.symm.trans (f.rd a e)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a g => ?_, fun a g => ?_, fun a g => ?_⟩
  · refine List.forall_mem_cons.2 ⟨?_, fun b hb => (v.array b hb).alloc⟩
    rw [show (Block.mk q (limbs n) true).val.length = n from len]
    exact Heap.alloc_array room true
  · refine List.forall_mem_cons.2 ⟨?_, fun b hb => ?_⟩
    · rw [show (Block.mk q (limbs n) true).val.length = n from len]
      exact Heap.alloc_words
    · exact (Heap.alloc_words_apart (off b hb).symm).trans (v.words b hb)
  · refine List.pairwise_cons.2 ⟨fun b hb => ?_, v.apart⟩
    unfold Block.Off
    rw [Block.size_mk]
    exact off b hb
  · exact List.forall_mem_cons.2 ⟨by rw [Block.size_mk]; omega, v.some⟩
  · exact List.forall_mem_cons.2 ⟨fun _ => by rw [Block.size_mk]; exact fr, v.fresh⟩
  · refine List.forall_mem_cons.2 ⟨fun _ => ?_, fun b hb o => ?_⟩
    · rw [Block.size_mk]
      exact Heap.alloc_live
    · show cond (Nat.beq b.pos q) _ _ = _
      rw [beq_no (ne b hb o).symm]
      exact v.live b hb o
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    rw [Block.size_mk] at g0
    show cond (span q (8*n) a) _ _ = _
    rw [g0]
    exact v.mem a g
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    have g0 := g0 rfl
    rw [Block.size_mk] at g0
    show (span q (8*n) a || _) = _ ∧ (span q (8*n) a || _) = _
    rw [g0]
    exact v.perms a g
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    show cond (Nat.beq a q) _ _ = _
    rw [beq_no (g0 rfl)]
    exact v.lives a g

theorem fill_first (v : Blocks h (b :: bs) K) (e : l.length = b.val.length) :
    Blocks h (⟨b.pos, l, b.own⟩ :: bs) (K.fill 8 b.pos l) := by
  obtain ⟨a0, a⟩ := List.forall_mem_cons.1 v.array
  obtain ⟨-, wo⟩ := List.forall_mem_cons.1 v.words
  obtain ⟨p0, p⟩ := List.pairwise_cons.1 v.apart
  obtain ⟨s0, so⟩ := List.forall_mem_cons.1 v.some
  obtain ⟨f0, f⟩ := List.forall_mem_cons.1 v.fresh
  obtain ⟨l0, li⟩ := List.forall_mem_cons.1 v.live
  have sz : (Block.mk b.pos l b.own).size = b.size := congrArg (8 * ·) e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x g => ?_, fun x g => ?_, fun x g => ?_⟩
  · exact List.forall_mem_cons.2 ⟨Heap.Array.fill (by rw [e]; exact a0), fun c hc => (a c hc).fill⟩
  · refine List.forall_mem_cons.2 ⟨Heap.words_fill_limbs (by rw [e]; exact a0), fun c hc => ?_⟩
    refine (Heap.words_fill_apart ?_).trans (wo c hc)
    rw [e]; exact (p0 c hc).symm
  · refine List.pairwise_cons.2 ⟨fun c hc => ?_, p⟩
    unfold Block.Off; rw [sz]; exact p0 c hc
  · exact List.forall_mem_cons.2 ⟨by rw [sz]; exact s0, so⟩
  · exact List.forall_mem_cons.2 ⟨by rw [sz]; exact f0, f⟩
  · exact List.forall_mem_cons.2 ⟨by rw [sz]; exact l0, li⟩
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    show cond (K.wr x && span b.pos (8*l.length) x) _ _ = _
    rw [show span b.pos (8*l.length) x = false from g0, Bool.and_false]
    exact v.mem x (List.forall_mem_cons.2 ⟨by rw [← sz]; exact g0, g⟩)
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    exact v.perms x (List.forall_mem_cons.2 ⟨by rw [← sz]; exact g0, g⟩)
  · obtain ⟨g0, g⟩ := List.forall_mem_cons.1 g
    exact v.lives x (List.forall_mem_cons.2 ⟨g0, g⟩)

theorem free_first (v : Blocks h (b :: bs) K) (o : b.own = true) :
    Blocks h bs (K.free b.pos b.size) := by
  obtain ⟨a0, a⟩ := List.forall_mem_cons.1 v.array
  obtain ⟨-, wo⟩ := List.forall_mem_cons.1 v.words
  obtain ⟨p0, p⟩ := List.pairwise_cons.1 v.apart
  obtain ⟨f0, f⟩ := List.forall_mem_cons.1 v.fresh
  obtain ⟨-, li⟩ := List.forall_mem_cons.1 v.live
  obtain ⟨s0, so⟩ := List.forall_mem_cons.1 v.some
  have f0 := f0 o
  have ne (c : Block) (hc : c ∈ bs) (oc : c.own = true) : c.pos ≠ b.pos := fun e => by
    have o := p0 c hc
    have z := so c hc
    unfold Block.Off Apart at o
    omega
  refine ⟨fun c hc => ⟨(a c hc).room, fun x i => ?_⟩, fun c hc => ?_, p, so, f, fun c hc oc => ?_,
    fun x g => ?_, fun x g => ?_, fun x g => ?_⟩
  · show (!span b.pos b.size x && K.wr x) = true
    rw [(p0 c hc).symm.not i]
    exact (a c hc).ok x i
  · refine (Heap.words_congr fun x i => ?_).trans (wo c hc)
    show cond (span b.pos b.size x) _ _ = _
    rw [(p0 c hc).symm.not i]; rfl
  · show cond (Nat.beq c.pos b.pos) _ _ = _
    rw [beq_no (ne c hc oc)]
    exact li c hc oc
  · show cond (span b.pos b.size x) _ _ = _
    cases s : span b.pos b.size x with
    | true => exact (h.out x (f0.rd x s)).symm
    | false => exact v.mem x (List.forall_mem_cons.2 ⟨s, g⟩)
  · show (!span b.pos b.size x && K.rd x) = _ ∧ (!span b.pos b.size x && K.wr x) = _
    cases s : span b.pos b.size x with
    | true => exact ⟨(f0.rd x s).symm, (Heap.wr_out (f0.rd x s)).symm⟩
    | false => exact v.perms x (List.forall_mem_cons.2 ⟨fun _ => s, g⟩)
  · show cond (Nat.beq x b.pos) _ _ = _
    by_cases e : x = b.pos
    · rw [e, Nat.beq_refl]; exact f0.live.symm
    · rw [beq_no e]
      exact v.lives x (List.forall_mem_cons.2 ⟨fun _ => e, g⟩)

/-- An array of the caller goes back with its contents. -/
theorem give (v : Blocks h (b :: bs) K) (o : b.own = false) :
    Blocks (h.fill 8 b.pos b.val) bs K := by
  obtain ⟨a0, a⟩ := List.forall_mem_cons.1 v.array
  obtain ⟨w0, wo⟩ := List.forall_mem_cons.1 v.words
  obtain ⟨p0, p⟩ := List.pairwise_cons.1 v.apart
  obtain ⟨-, so⟩ := List.forall_mem_cons.1 v.some
  obtain ⟨-, f⟩ := List.forall_mem_cons.1 v.fresh
  obtain ⟨-, li⟩ := List.forall_mem_cons.1 v.live
  have no {P : Prop} (e : b.own = true) : P := by rw [o] at e; cases e
  refine ⟨a, wo, p, so, fun c hc oc => ⟨(f c hc oc).live, (f c hc oc).rd⟩, li,
    fun x g => ?_, fun x g => v.perms x (List.forall_mem_cons.2 ⟨no, g⟩),
    fun x g => v.lives x (List.forall_mem_cons.2 ⟨no, g⟩)⟩
  show _ = cond (h.wr x && span b.pos (8*b.val.length) x) _ _
  cases s : span b.pos (8*b.val.length) x with
  | false => rw [Bool.and_false]; exact v.mem x (List.forall_mem_cons.2 ⟨s, g⟩)
  | true =>
    have wk : K.wr x = true := a0.ok x s
    have wh : h.wr x = true := by
      refine ((v.perms x (List.forall_mem_cons.2 ⟨no, fun c hc _ => ?_⟩)).2).symm.trans wk
      exact (p0 c hc).not s
    have e : K.fill 8 b.pos b.val = K := by
      rw [← w0]; exact Heap.fill_words (Nat.le_refl 8)
    rw [wh, Bool.and_true, Bool.cond_true]
    refine (congrArg (fun H : Heap => H.mem x) e).symm.trans ?_
    show cond (K.wr x && span b.pos (8*b.val.length) x) _ _ = _
    rw [wk, s]; rfl

/-! ### Any block -/

theorem alloc (v : Blocks h bs K) (f : K.Fresh q (8*n)) (n0 : 0 < n) (room : q + 8*n ≤ 2^64) :
    Blocks h (bs ++ [⟨q, limbs n, true⟩]) (K.alloc q (8*n)) :=
  (v.alloc_first f n0 room).perm (List.perm_append_singleton _ _).symm

/-- A function writes the contents `l` to block `i`. -/
theorem fill (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (e : l.length = b.val.length) :
    Blocks h (bs.set i ⟨b.pos, l, b.own⟩) (K.fill 8 b.pos l) :=
  ((v.perm (erase_perm g)).fill_first e).perm
    (set_perm (List.getElem?_eq_some_iff.1 g).1).symm

theorem free (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (o : b.own = true) :
    Blocks h (bs.eraseIdx i) (K.free b.pos b.size) := (v.perm (erase_perm g)).free_first o

theorem mem_at (g : bs[i]? = .some b) : b ∈ bs := List.mem_of_getElem? g

/-- The first `m` limbs of block `i` are an array. -/
theorem part (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (le : m ≤ b.val.length)
    (w : Bool) : K.Array 8 b.pos m w := by
  have a := v.array b (mem_at g)
  have r := a.room
  refine ⟨by omega, fun x s => ?_⟩
  rw [span_iff] at s
  have t := a.ok x (span_iff.2 (by omega))
  cases w with
  | true => exact t
  | false => exact K.sub x t

theorem part_words (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (le : m ≤ b.val.length) :
    K.words 8 b.pos m = b.val.take m := by
  refine List.ext_getElem ?_ fun j lt lt' => ?_
  · rw [Heap.words_length, List.length_take, Nat.min_eq_left le]
  rw [Heap.words_length] at lt
  have e := Heap.words_getD (h := K) (k := 8) (p := b.pos) lt
  have e' := Heap.words_getD (h := K) (k := 8) (p := b.pos) (Nat.lt_of_lt_of_le lt le)
  rw [v.words b (mem_at g)] at e'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [Heap.words_length]),
    Option.getD_some] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at e'
  rw [e, List.getElem_take, e']

theorem all_words (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (e : b.val.length = m) :
    K.words 8 b.pos m = b.val := by rw [← e]; exact v.words b (mem_at g)

/-- Parts of two blocks do not meet. -/
theorem off (v : Blocks h bs K) (i j : Nat) (g : bs[i]? = .some b) (g' : bs[j]? = .some c)
    (ne : i ≠ j) (le : n ≤ b.val.length) (le' : m ≤ c.val.length) :
    Apart b.pos (8*n) c.pos (8*m) := by
  have key {i j : Nat} {b c : Block} (g : bs[i]? = .some b) (g' : bs[j]? = .some c) (lt : i < j) :
      b.Off c := by
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 g
    obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 g'
    exact List.pairwise_iff_getElem.1 v.apart i j l1 l2 lt
  have o : b.Off c := by
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact key g g' lt
    · exact Apart.symm (key g' g lt)
  unfold Block.Off Apart Block.size at o
  unfold Apart
  omega

/-- What `free` needs. -/
theorem free_ready (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (o : b.own = true) :
    K.live b.pos = Option.some b.size ∧ ∀ a, span b.pos b.size a = true → K.rd a = true :=
  ⟨v.live b (mem_at g) o, fun _ s => (v.array b (mem_at g)).rd s⟩

/-! ### One limb -/

theorem read (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (lt : j < b.val.length) :
    allowed K.rd (b.pos + 8*j) 8 = true ∧
      BitVec.ofNat 64 (K.mem.read (b.pos + 8*j) 8) = nth b.val j := by
  refine ⟨(v.array b (mem_at g)).read.get lt, ?_⟩
  rw [← Heap.words_getD lt, v.words b (mem_at g)]
  rfl

theorem store (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some b) (lt : j < b.val.length)
    (x : W64) : allowed K.wr (b.pos + 8*j) 8 = true ∧
      Blocks h (bs.set i ⟨b.pos, setNth b.val j x, b.own⟩) (K.store (b.pos + 8*j) 8 x.toNat) := by
  refine ⟨(v.array b (mem_at g)).get lt, ?_⟩
  have e : K.fill 8 b.pos b.val = K := by
    have w0 := v.words b (mem_at g)
    rw [← w0]; exact Heap.fill_words (Nat.le_refl 8)
  have s := Heap.store_fill (h := K) (k := 8) (p := b.pos) lt x
  rw [e] at s
  rw [s]
  exact v.fill i g List.length_set

/-- A function with the array `r` of its caller takes an own array at `q`, writes `l` there, writes
it to `r` too, and frees the own array. In all, `r` holds `l`. Between the two writes a callee can
read `q`, which does not meet `r`. -/
example {r : Nat} (a : h.Array 8 r n true) (n0 : 0 < n) (e : l.length = n)
    (f : h.Fresh q (8*n)) (room : q + 8*n ≤ 2^64)
    (hK : K = (h.alloc q (8*n)).fill 8 q l) :
    K.words 8 q n = l ∧ Apart r (8*n) q (8*n) ∧
      (K.fill 8 r l).free q (8*l.length) = h.fill 8 r l := by
  have len : (h.words 8 r n).length = n := Heap.words_length
  have v : Blocks h [⟨r, h.words 8 r n, false⟩] h :=
    (start h).borrow a n0 fun _ m => nomatch m
  have v : Blocks h [⟨r, h.words 8 r n, false⟩, ⟨q, limbs n, true⟩] _ := v.alloc f n0 room
  have v : Blocks h [⟨r, h.words 8 r n, false⟩, ⟨q, l, true⟩] _ :=
    v.fill 1 rfl (e.trans limbs_len.symm)
  rw [← hK] at v
  have w := v.all_words 1 rfl e
  have o := v.off 0 1 rfl rfl (by decide) (Nat.le_of_eq len.symm) (Nat.le_of_eq e.symm)
  refine ⟨w, o, ?_⟩
  have v : Blocks h [⟨r, l, false⟩, ⟨q, l, true⟩] (K.fill 8 r l) := v.fill 0 rfl (e.trans len.symm)
  have v : Blocks h [⟨r, l, false⟩] _ := v.free 1 rfl rfl
  exact (v.give rfl).nil

end Blocks

end AsIf.Machine
