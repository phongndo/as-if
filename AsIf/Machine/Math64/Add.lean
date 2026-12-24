import AsIf.Machine.Word
import AsIf.Machine.Transforms
import AsIf.Math64.Source.Limbs

/-!
What `asif_m64_add` does to memory: `r` becomes `r + a`, limb by limb, and the result is the carry.
The two arrays do not meet, or they are the same.

After `i` steps the heap is the first one with the limbs that the loop of the source has then
(`At`). This does not depend on the architecture.
-/

namespace AsIf.Machine.Add

open AsIf.Math64

def pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, a, n] => h.Array 8 r.toNat n.toNat true ∧ h.Array 8 a.toNat n.toNat false ∧
      (Apart r.toNat (8*n.toNat) a.toNat (8*n.toNat) ∨ a = r)
  | _ => False

def post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, n] =>
    let (carry, l) := asif_m64_add (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat
    vs = [carry] ∧ h' = h.fill 8 r.toNat l
  | _ => False

/-- One step of the source: the sum of three limbs. -/
def sum (r a : List W64) (i : Nat) (c : W64) : W128 :=
  BitVec.setWidth 128 (nth r i) + BitVec.setWidth 128 (nth a i) + BitVec.setWidth 128 c

def steps (r a : List W64) (n : Nat) : List W64 × W64 :=
  loop (fun i (r, c) => (setNth r i (BitVec.setWidth 64 (sum r a i c)),
    BitVec.setWidth 64 (sum r a i c >>> 64))) n (r, 0#64)

theorem add_eq (r a : List W64) (n : Nat) :
    asif_m64_add r a n = ((steps r a n).2, (steps r a n).1) := rfl

theorem steps_length (r a : List W64) : ∀ n, (steps r a n).1.length = r.length
  | 0 => rfl
  | n+1 => List.length_set.trans (steps_length r a n)

/-- A limb does not change before its step. -/
theorem steps_later (r a : List W64) {j : Nat} :
    ∀ {n : Nat}, n ≤ j → (steps r a n).1.getD j 0#64 = r.getD j 0#64
  | 0, _ => rfl
  | n+1, le => by
    refine Eq.trans ?_ (steps_later r a (Nat.le_of_succ_le le))
    show (List.set _ n _).getD j 0#64 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    rfl

/-- The limb that a step stores, and its carry. -/
theorem low (x y c : W64) : BitVec.setWidth 64
    (BitVec.setWidth 128 x + BitVec.setWidth 128 y + BitVec.setWidth 128 c) = c + x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem high (x y c : W64) : (BitVec.setWidth 64
    ((BitVec.setWidth 128 x + BitVec.setWidth 128 y + BitVec.setWidth 128 c) >>> 64)).toNat =
      (c.toNat + x.toNat) / 2^64 + ((c + x).toNat + y.toNat) / 2^64 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The carry of a step, from the two carries of the code. -/
theorem carries (x y c : W64) :
    (Bi.add.eval (Tr.carry.eval c x 0#64) (Tr.carry.eval (Bi.add.eval c x) y 0#64)).toNat
      = (c.toNat + x.toNat) / 2^64 + ((c + x).toNat + y.toNat) / 2^64 := by
  show (BitVec.ofNat 64 ((c.toNat + x.toNat + 0) / 2^64) +
    BitVec.ofNat 64 (((c + x).toNat + y.toNat + 0) / 2^64)).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The address of a limb. -/
theorem limb_at {p i : W64} (h : p.toNat + 8*i.toNat < 2^64) :
    (Bi.add.eval p (Bi.shl.eval i 3#64)).toNat = p.toNat + 8*i.toNat := by
  show (p + i <<< (3 % 64)).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod,
    Nat.reducePow]
  omega

theorem step_at {p i : W64} (h : p.toNat + 8*i.toNat < 2^64) :
    (p + 8#64 * i).toNat = p.toNat + 8*i.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega

variable {h K : Heap} {r a n c : W64} {i : Nat}

/-- The carry and the heap after `i` steps. -/
structure At (h : Heap) (r a n : W64) (i : Nat) (c : W64) (K : Heap) : Prop where
  le : i ≤ n.toNat
  carry : c = (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i).2
  heap : K = h.fill 8 r.toNat (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i).1

theorem At.start (h : Heap) (r a n : W64) : At h r a n 0 0#64 h :=
  ⟨Nat.zero_le _, rfl, (Heap.fill_words (Nat.le_refl 8)).symm⟩

theorem At.done (t : At h r a n n.toNat c K) : post [r, a, n] h [c] K := by
  show [c] = [(steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat).2] ∧
    K = h.fill 8 r.toNat (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat).1
  exact ⟨congrArg (fun x => [x]) t.carry, t.heap⟩

theorem At.room (t : At h r a n i c K) (p : pre [r, a, n] h) (lt : i < n.toNat) :
    allowed K.wr (r.toNat + 8*i) 8 = true ∧ allowed K.rd (r.toNat + 8*i) 8 = true ∧
      allowed K.rd (a.toNat + 8*i) 8 = true := by
  rw [t.heap]
  exact ⟨p.1.get lt, p.1.read.get lt, p.2.1.get lt⟩

theorem limits (p : pre [r, a, n] h) {i : W64} (lt : i.toNat < n.toNat) :
    r.toNat + 8*i.toNat < 2^64 ∧ a.toNat + 8*i.toNat < 2^64 := by
  have := p.1.room
  have := p.2.1.room
  omega

theorem zero_iff {n : W64} : (Bi.eq.eval n 0#64 == 0#64) = false ↔ n = 0#64 := by
  show ((cond (n == 0#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [← beq_iff_eq (a := n)]
  cases n == 0#64 <;> decide

theorem zero_not {n : W64} : (Bi.eq.eval n 0#64 == 0#64) = true ↔ 0 < n.toNat := by
  rw [← Bool.not_eq_false, zero_iff, Nat.pos_iff_ne_zero, ne_eq, ← BitVec.toNat_inj]; rfl

theorem word_of {m v : Nat} {w : W64} (e : m = w.toNat % v) (hv : v = 256^8) :
    BitVec.ofNat 64 m = w := by
  subst hv
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  rw [BitVec.toNat_ofNat, e]
  omega

/-- The two limbs that step `i` reads. -/
theorem At.reads (t : At h r a n i c K) (p : pre [r, a, n] h) (lt : i < n.toNat) :
    BitVec.ofNat 64 (K.mem.read (r.toNat + 8*i) 8) =
      nth (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i).1 i ∧
    BitVec.ofNat 64 (K.mem.read (a.toNat + 8*i) 8) = nth (h.words 8 a.toNat n.toNat) i := by
  have len : (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i).1.length =
      n.toNat := (steps_length _ _ _).trans Heap.words_length
  have first : BitVec.ofNat 64 (K.mem.read (r.toNat + 8*i) 8) =
      nth (steps (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i).1 i := by
    rw [t.heap]
    exact word_of (Heap.read_fill (by rw [len]; exact p.1) (by rw [len]; exact lt)) rfl
  refine ⟨first, ?_⟩
  rcases p.2.2 with o | rfl
  · rw [← Heap.words_getD (h := K) lt, t.heap, Heap.words_fill_apart (by rw [len]; exact o.symm)]
    rfl
  · rw [first]
    exact steps_later _ _ (Nat.le_refl i)

/-- **One step.** The code reads the limbs `x` and `y`, and stores `c + x + y`. -/
theorem At.step (t : At h r a n i c K) (p : pre [r, a, n] h) (lt : i < n.toNat) {x y c' : W64}
    (hx : x = BitVec.ofNat 64 (K.mem.read (r.toNat + 8*i) 8))
    (hy : y = BitVec.ofNat 64 (K.mem.read (a.toNat + 8*i) 8))
    (hc : c'.toNat = (c.toNat + x.toNat) / 2^64 + ((c + x).toNat + y.toNat) / 2^64) :
    At h r a n (i+1) c' (K.store (r.toNat + 8*i) 8 (c + x + y).toNat) := by
  have ⟨e1, e2⟩ := t.reads p lt
  rw [e1] at hx
  rw [e2] at hy
  refine ⟨lt, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hc, hx, hy, t.carry]
    exact (high _ _ _).symm
  · rw [hx, hy, t.carry, ← low, t.heap]
    exact Heap.store_fill (by rw [steps_length, Heap.words_length]; exact lt) _

/-! The index as a word -/

theorem succ {i : W64} (lt : i.toNat < n.toNat) : (i + 1#64).toNat = i.toNat + 1 := by
  have := n.isLt
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)

/-- After a step that is not the last one. -/
theorem At.more {i : W64} (t : At h r a n (i.toNat+1) c K) (ne : n ≠ i + 1#64) :
    (i + 1#64).toNat < n.toNat ∧ At h r a n (i + 1#64).toNat c K := by
  have e := succ (i := i) t.le
  refine ⟨Nat.lt_of_le_of_ne (e ▸ t.le) fun g => ne (BitVec.eq_of_toNat_eq g.symm), ?_⟩
  rw [e]; exact t

/-- After the last step. -/
theorem At.last {i : W64} (t : At h r a n (i.toNat+1) c K) (e : n = i + 1#64) :
    post [r, a, n] h [c] K := by
  refine At.done ?_
  rw [show n.toNat = i.toNat+1 from (congrArg _ e).trans (succ (n := n) t.le)]
  exact t

end AsIf.Machine.Add
