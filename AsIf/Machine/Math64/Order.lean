import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbCalls

/-!
`asif_m64_order` for the proofs about its bytes: the heap of the caller with the array `d` of the
function, and the loop over this array.
-/

namespace AsIf.Machine.Order

open AsIf.Math64 AsIf.Math64.Defined AsIf.Machine.Sym

/-- `K` is the heap `h` with a new array at `d`, which has the contents `l`. -/
structure Own (h : Heap) (d n : Nat) (l : List W64) (K : Heap) : Prop where
  pos : 0 < n
  len : l.length = n
  room : d + 8*n ≤ 2^64
  fresh : h.Fresh d (8*n)
  heap : K = (h.alloc d (8*n)).fill 8 d l

namespace Own

variable {h K : Heap} {d n a i : Nat} {l l' : List W64}

theorem start (pos : 0 < n) (room : d + 8*n ≤ 2^64) (fresh : h.Fresh d (8*n)) :
    Own h d n (limbs n) (h.alloc d (8*n)) :=
  ⟨pos, List.length_replicate, room, fresh, by
    rw [← Heap.alloc_words (h := h) (p := d) (k := 8), Heap.fill_words (Nat.le_refl 8)]⟩

/-- A function writes the array. -/
theorem write (o : Own h d n l K) (e : l'.length = n) : Own h d n l' (K.fill 8 d l') :=
  ⟨o.pos, e, o.room, o.fresh, by rw [o.heap, Heap.fill_fill (o.len.trans e.symm)]⟩

theorem mine (o : Own h d n l K) : K.Array 8 d n true := by
  rw [o.heap]
  exact (Heap.alloc_array o.room true).fill

theorem words (o : Own h d n l K) : K.words 8 d n = l := by
  have r := o.room
  have len := o.len
  subst len
  rw [o.heap]
  exact Heap.words_fill_limbs (Heap.alloc_array r true)

theorem other (o : Own h d n l K) (x : h.Array 8 a n false) : K.Array 8 a n false := by
  rw [o.heap]
  exact x.alloc.fill

theorem apart (o : Own h d n l K) (x : h.Array 8 a n false) : Apart d (8*n) a (8*n) := by
  have := o.pos
  exact o.fresh.apart x (by omega) (by omega)

theorem other_words (o : Own h d n l K) (x : h.Array 8 a n false) :
    K.words 8 a n = h.words 8 a n := by
  have ap := o.apart x
  rw [o.heap, Heap.words_fill_apart (by rw [o.len]; exact ap.symm), Heap.alloc_words_apart ap.symm]

theorem read (o : Own h d n l K) (lt : i < n) :
    BitVec.ofNat 64 (K.mem.read (d + 8*i) 8) = nth l i := by
  rw [← Heap.words_getD (h := K) lt, o.words]; rfl

theorem live (o : Own h d n l K) : K.live d = some (8*n) := by
  rw [o.heap]
  exact Heap.alloc_live

theorem free (o : Own h d n l K) : K.free d (8*n) = h := by
  rw [o.heap, Heap.free_fill (by rw [o.len]; exact Nat.le_refl _), Heap.free_alloc o.fresh]

/-- What `asif_m64_free` needs. -/
theorem free_pre {p : W64} (o : Own h p.toNat n l K) (ne : p ≠ 0#64) : Free.pre [p] K :=
  ⟨ne, 8*n, o.live, fun a i => K.sub a (o.mine.ok a i)⟩

theorem free_post {p : W64} {K' : Heap} {vs : List W64} (o : Own h p.toNat n l K)
    (e : Free.post [p] K vs K') : K' = h := (e.2 _ o.live).trans o.free

/-! The calls of `copy(d, a, n)` and `sub(d, a, n)` -/

variable {r x m : W64} {vs : List W64} {K' : Heap}

theorem ready (o : Own h r.toNat m.toNat l K) (y : h.Array 8 x.toNat m.toNat false) :
    Copy.pre [r, x, m] K := ⟨o.mine, o.other y, o.apart y⟩

theorem copy (o : Own h r.toNat m.toNat l K) (y : h.Array 8 x.toNat m.toNat false)
    (e : Copy.post [r, x, m] K vs K') :
    Own h r.toNat m.toNat (asif_m64_copy l (h.words 8 x.toNat m.toNat) m.toNat) K' := by
  obtain ⟨_, rfl⟩ := e
  rw [o.words, o.other_words y]
  exact o.write (by rw [copy_length, o.len])

theorem sub (o : Own h r.toNat m.toNat l K) (y : h.Array 8 x.toNat m.toNat false) {v : W64}
    (e : Sub.post [r, x, m] K [v] K') :
    v = (asif_m64_sub l (h.words 8 x.toNat m.toNat) m.toNat).1 ∧
      Own h r.toNat m.toNat (asif_m64_sub l (h.words 8 x.toNat m.toNat) m.toNat).2 K' := by
  obtain ⟨e, rfl⟩ := e
  rw [o.words, o.other_words y] at e ⊢
  exact ⟨(List.cons.inj e).1, o.write (by rw [sub_length, o.len])⟩

end Own

/-- The first difference, with its borrow. -/
def sub1 (a b : List W64) (n : Nat) : W64 × List W64 :=
  asif_m64_sub (asif_m64_copy (limbs n) a n) b n

/-- The other one. -/
def sub2 (a b : List W64) (n : Nat) : List W64 :=
  (asif_m64_sub (asif_m64_copy (sub1 a b n).2 b n) a n).2

/-- The difference that is not negative. -/
def diff (a b : List W64) (n : Nat) : List W64 :=
  cond ((sub1 a b n).1 != 0#64) (sub2 a b n) (sub1 a b n).2

theorem diff_first {A B : List W64} {m : Nat} (e : (sub1 A B m).1 = 0#64) :
    diff A B m = (sub1 A B m).2 := by
  unfold diff
  rw [e]
  rfl

theorem diff_second {A B : List W64} {m : Nat} (e : (sub1 A B m).1 ≠ 0#64) :
    diff A B m = sub2 A B m := by
  unfold diff
  rw [bne_iff_ne.2 e]
  rfl

/-- The array after the first two calls, if the difference is not negative. -/
theorem Own.first {h K : Heap} {d n : Nat} {A B : List W64} {c : W64}
    (hc : c = (asif_m64_sub (asif_m64_copy (limbs n) A n) B n).1) (z : c = 0#64)
    (o : Own h d n (asif_m64_sub (asif_m64_copy (limbs n) A n) B n).2 K) :
    Own h d n (diff A B n) K := by
  rw [diff_first (hc.symm.trans z)]
  exact o

/-- The array after all four calls. -/
theorem Own.second {h K : Heap} {d n : Nat} {A B : List W64} {c : W64}
    (hc : c = (asif_m64_sub (asif_m64_copy (limbs n) A n) B n).1) (z : c ≠ 0#64)
    (o : Own h d n (asif_m64_sub (asif_m64_copy
      (asif_m64_sub (asif_m64_copy (limbs n) A n) B n).2 B n) A n).2 K) :
    Own h d n (diff A B n) K := by
  rw [diff_second fun e => z (hc.trans e)]
  exact o

/-- The limbs 1 to `k` in one word. -/
def far (l : List W64) (k : Nat) : W64 := loop (fun k f => f ||| nth l (1 + k)) k 0#64

theorem far_succ (l : List W64) (k : Nat) : far l (k+1) = far l k ||| nth l (1 + k) := rfl

theorem order_eq (a b : List W64) (n : Nat) : asif_m64_order a b n =
    cond (far (diff a b n) (n-1) == 0#64) 0#32 (cond ((sub1 a b n).1 == 0#64) 1#32 2#32) := rfl

/-- The state before limb `i` is read: the array `d`, the borrow `c` of the first difference, and
the limbs 1 to `i-1` in `f`. -/
structure At (h : Heap) (a b n d c i f : W64) (K : Heap) : Prop where
  ne : d ≠ 0#64
  own : Own h d.toNat n.toNat
    (diff (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat) K
  borrow : c = (sub1 (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat).1
  pos : 0 < i.toNat
  lt : i.toNat < n.toNat
  seen : f = far (diff (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat) (i.toNat-1)

variable {h K K' : Heap} {a b n d c i f x : W64} {A B : List W64}

/-- The result as a word. -/
theorem result (hc : c = (sub1 A B n.toNat).1) (hf : f = far (diff A B n.toNat) (n.toNat-1)) :
    up (asif_m64_order A B n.toNat) =
      cond (f == 0#64) 0#64 (cond (c == 0#64) 1#64 2#64) := by
  rw [order_eq, ← hc, ← hf]
  cases f == 0#64 <;> cases c == 0#64 <;> rfl

/-- An array of one limb. -/
theorem result_one (pos : 0 < n.toNat) (lt : n.toNat < 2) :
    up (asif_m64_order A B n.toNat) = 0#64 := by
  rw [result (n := n) rfl rfl, show n.toNat - 1 = 0 by omega]
  rfl

theorem At.start (ne : d ≠ 0#64) (o : Own h d.toNat n.toNat
      (diff (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat) K)
    (hc : c = (sub1 (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat).1)
    (two : 2 ≤ n.toNat) : At h a b n d c 1#64 0#64 K :=
  ⟨ne, o, hc, by decide, by show 1 < n.toNat; omega, rfl⟩

theorem At.limit (t : At h a b n d c i f K) : d.toNat + 8*i.toNat < 2^64 := by
  have := t.own.room
  have := t.lt
  omega

theorem At.rd (t : At h a b n d c i f K) : allowed K.rd (d.toNat + 8*i.toNat) 8 = true :=
  t.own.mine.read.get t.lt

/-- The limbs 1 to `i`. -/
theorem At.next (t : At h a b n d c i f K)
    (hx : x = BitVec.ofNat 64 (K.mem.read (d.toNat + 8*i.toNat) 8)) :
    f ||| x = far (diff (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat)
      i.toNat := by
  have p := t.pos
  rw [hx, t.own.read t.lt, t.seen]
  obtain ⟨k, e⟩ : ∃ k, i.toNat = k + 1 := ⟨i.toNat - 1, by omega⟩
  rw [e, far_succ, Nat.add_sub_cancel, Nat.add_comm 1 k]

theorem At.more (t : At h a b n d c i f K)
    (hx : x = BitVec.ofNat 64 (K.mem.read (d.toNat + 8*i.toNat) 8)) (ne : n ≠ i + 1#64) :
    At h a b n d c (i + 1#64) (f ||| x) K := by
  have s := Limb.succ t.lt
  have lt := t.lt
  refine ⟨t.ne, t.own, t.borrow, by omega, ?_, by rw [t.next hx, s, Nat.add_sub_cancel]⟩
  have : n.toNat ≠ (i + 1#64).toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
  omega

theorem At.last (t : At h a b n d c i f K)
    (hx : x = BitVec.ofNat 64 (K.mem.read (d.toNat + 8*i.toNat) 8)) (e : n = i + 1#64) :
    up (asif_m64_order (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat) =
      cond (f ||| x == 0#64) 0#64 (cond (c == 0#64) 1#64 2#64) := by
  refine result t.borrow ?_
  have s := Limb.succ t.lt
  rw [← e] at s
  rw [t.next hx, s, Nat.add_sub_cancel]

theorem up_small (w : BitVec 32) : (up w).toNat < 2^32 := by
  show (w.setWidth 64).toNat < _
  rw [BitVec.toNat_setWidth]
  have := w.isLt
  omega

/-- `cmp c, 1`, `mov eax, 2` and `sbb eax, 0`. -/
theorem x86_one_two (c : W64) : (Un.zext 32).eval (Bi.sub.eval 2#64 (Bi.ult.eval c 1#64)) =
    cond (c == 0#64) 1#64 2#64 := by
  have e : BitVec.ult c 1#64 = (c == 0#64) := by
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def, beq_iff_eq, ← BitVec.toNat_inj]
    exact Nat.lt_one_iff
  show (Un.zext 32).eval (Bi.sub.eval 2#64 (cond (BitVec.ult c 1#64) 1#64 0#64)) = _
  rw [e]
  cases c == 0#64 <;> decide

/-- `cmp c, 0` and `cinc`. -/
theorem arm_one_two (c : W64) : Tr.sel.eval (Bi.eq.eval c 0#64) 1#64 2#64 =
    cond (c == 0#64) 1#64 2#64 := by
  show Tr.sel.eval (cond (c == 0#64) 1#64 0#64) 1#64 2#64 = _
  cases c == 0#64 <;> decide

end AsIf.Machine.Order
