import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbCalls

/-!
What `asif_m64_mul` does to memory: it clears the `2n` limbs of `r`, and then it adds `a[i] * b` at
limb `i` for each `i`. The arrays `a` and `b` do not meet `r`.

`Clear` is what holds in the first loop and `Inner` what holds in the two others, whose only head is
that of the inner loop. The registers of `Inner` are the same on both architectures. The measure is
`rest` there: the steps of the inner loop that are left, with one more for each row.
-/

namespace AsIf.Machine.MulLoops

open AsIf.Math64

/-! ## The loops of the source -/

def clear (l : List W64) (k : Nat) : List W64 := loop (fun i r => setNth r i 0#64) k l

/-- The sum of a step of the inner loop. It is below `2^128`. -/
def term (x y z c : W64) : W128 :=
  BitVec.setWidth 128 x * BitVec.setWidth 128 y + BitVec.setWidth 128 z + BitVec.setWidth 128 c

/-- The limbs and the carry after `j` steps of the inner loop. -/
def inner (a b : List W64) (i : Nat) (r : List W64) (j : Nat) : List W64 × W64 :=
  loop (fun j (r, c) => (
    setNth r (i+j) (BitVec.setWidth 64 (term (nth a i) (nth b j) (nth r (i+j)) c)),
    BitVec.setWidth 64 (term (nth a i) (nth b j) (nth r (i+j)) c >>> 64))) j (r, 0#64)

def row (a b : List W64) (n i : Nat) (r : List W64) : List W64 :=
  setNth (inner a b i r n).1 (i+n) (inner a b i r n).2

def rows (a b : List W64) (n : Nat) (r : List W64) (i : Nat) : List W64 := loop (row a b n) i r

theorem mul_eq (r a b : List W64) (n : Nat) :
    asif_m64_mul r a b n = rows a b n (clear r (2*n)) n := rfl

theorem clear_length (l : List W64) : ∀ k, (clear l k).length = l.length
  | 0 => rfl
  | k+1 => List.length_set.trans (clear_length l k)

theorem inner_length (a b : List W64) (i : Nat) (r : List W64) :
    ∀ j, (inner a b i r j).1.length = r.length
  | 0 => rfl
  | j+1 => List.length_set.trans (inner_length a b i r j)

theorem rows_length (a b : List W64) (n : Nat) (r : List W64) :
    ∀ i, (rows a b n r i).length = r.length
  | 0 => rfl
  | i+1 => (List.length_set.trans (inner_length a b i _ n)).trans (rows_length a b n r i)

/-! ## The arithmetic of a step -/

theorem term_toNat (x y z c : W64) :
    (term x y z c).toNat = x.toNat * y.toNat + z.toNat + c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hc := c.isLt
  have p : x.toNat * y.toNat ≤ (2^64-1) * (2^64-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have w (u : W64) : (BitVec.setWidth 128 u).toNat = u.toNat := by
    have := u.isLt
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  unfold term
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, w, w, w, w]
  generalize x.toNat * y.toNat = u at *
  omega

/-- The limb that a step stores. -/
theorem low (x y z c : W64) : BitVec.setWidth 64 (term x y z c) = z + c + y * x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, term_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.mul_comm y.toNat]
  generalize x.toNat * y.toNat = u
  omega

/-- The carry of a step, from the high word of the product and the two carries of the code. -/
theorem high (x y z c : W64) : (BitVec.setWidth 64 (term x y z c >>> 64)).toNat =
    y.toNat * x.toNat / 2^64 + (z.toNat + c.toNat) / 2^64 +
      ((z + c).toNat + (y * x).toNat) / 2^64 := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hc := c.isLt
  have p : x.toNat * y.toNat ≤ (2^64-1) * (2^64-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, term_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_mul, Nat.mul_comm y.toNat]
  generalize x.toNat * y.toNat = u at *
  omega

/-- The same as the code computes it. -/
theorem carries (x y z c : W64) :
    Bi.add.eval (Bi.add.eval (Tr.carry.eval z c 0#64) (Bi.mulhu.eval y x))
      (Tr.carry.eval (z + c) (y * x) 0#64) = BitVec.setWidth 64 (term x y z c >>> 64) := by
  apply BitVec.eq_of_toNat_eq
  have e := high x y z c
  have lt := (BitVec.setWidth 64 (term x y z c >>> 64)).isLt
  rw [e] at lt ⊢
  show (BitVec.ofNat 64 ((z.toNat + c.toNat + 0) / 2^64) +
    BitVec.ofNat 64 (y.toNat * x.toNat / 2^64) +
      BitVec.ofNat 64 (((z + c).toNat + (y * x).toNat + 0) / 2^64)).toNat = _
  simp only [BitVec.toNat_add (BitVec.ofNat _ _), BitVec.toNat_add (_ + _), BitVec.toNat_ofNat,
    Nat.add_zero]
  generalize y.toNat * x.toNat / 2^64 = u at *
  generalize (z.toNat + c.toNat) / 2^64 = v at *
  generalize ((z + c).toNat + (y * x).toNat) / 2^64 = w at *
  omega

/-! ## The heap after some steps -/

variable {h K : Heap} {r a b n c p q i j k : W64}

/-- The limbs after `i` rows. -/
def before (h : Heap) (r a b n : W64) (i : Nat) : List W64 :=
  rows (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat
    (clear (h.words 8 r.toNat (2*n.toNat)) (2*n.toNat)) i

/-- The limbs and the carry after `i` rows and `j` steps. -/
def now (h : Heap) (r a b n : W64) (i j : Nat) : List W64 × W64 :=
  inner (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) i (before h r a b n i) j

theorem before_length {i : Nat} : (before h r a b n i).length = 2*n.toNat :=
  ((rows_length _ _ _ _ _).trans (clear_length _ _)).trans Heap.words_length

theorem now_length {i j : Nat} : (now h r a b n i j).1.length = 2*n.toNat :=
  (inner_length _ _ _ _ _).trans before_length

theorem twice (P : Mul.pre [r, a, b, n] h) : 2*n.toNat ≤ 2^61 := limbs_le P.1

/-- After `k` steps of the first loop. -/
def Clear (h : Heap) (r n k : W64) (K : Heap) : Prop :=
  k.toNat < 2*n.toNat ∧ K = h.fill 8 r.toNat (clear (h.words 8 r.toNat (2*n.toNat)) k.toNat)

/-- After `i` rows and `j` steps of the next one. `p` and `q` are the addresses of the limbs `i` and
`n` of `r`. -/
def Inner (h : Heap) (r a b n p q i j c : W64) (K : Heap) : Prop :=
  p = r + 8#64 * i ∧ q = r + n <<< 3 ∧ i.toNat < n.toNat ∧ j.toNat < n.toNat ∧
    c = (now h r a b n i.toNat j.toNat).2 ∧
    K = h.fill 8 r.toNat (now h r a b n i.toNat j.toNat).1

/-- The steps that are left, with one more for each row. -/
def rest (n i j : Nat) : Nat := (n - i) * (n + 1) - j

theorem rest_split {n i : Nat} (lt : i < n) :
    (n - i) * (n + 1) = (n - (i+1)) * (n + 1) + (n + 1) := by
  rw [← Nat.succ_mul]; congr 1; omega

theorem rest_step {n i j : Nat} (li : i < n) (lj : j < n) : rest n i (j+1) < rest n i j := by
  unfold rest
  rw [rest_split li]
  omega

theorem rest_row {n i j : Nat} (li : i < n) (lj : j < n) : rest n (i+1) 0 < rest n i j := by
  unfold rest
  rw [rest_split li]
  omega

theorem rest_first (n : Nat) : rest n 0 0 < (n+1) * (n+1) := by
  unfold rest
  rw [Nat.succ_mul n (n+1)]
  simp only [Nat.sub_zero]
  omega

/-! ## The first loop -/

theorem Clear.start (h : Heap) (r : W64) (lt : 0 < 2*n.toNat) : Clear h r n 0#64 h :=
  ⟨lt, (Heap.fill_words (Nat.le_refl 8)).symm⟩

theorem Clear.room (g : Clear h r n k K) (P : Mul.pre [r, a, b, n] h) :
    allowed K.wr (r.toNat + 8*k.toNat) 8 = true := by
  rw [g.2]; exact P.1.get g.1

theorem Clear.succ (g : Clear h r n k K) (P : Mul.pre [r, a, b, n] h) :
    (k + 1#64).toNat = k.toNat + 1 := by
  have := twice P
  have := g.1
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)

theorem Clear.store (g : Clear h r n k K) : K.store (r.toNat + 8*k.toNat) 8 (0#64 : W64).toNat =
    h.fill 8 r.toNat (clear (h.words 8 r.toNat (2*n.toNat)) (k.toNat+1)) := by
  rw [g.2]
  exact Limb.store_same ((clear_length _ _).trans Heap.words_length) g.1 _

/-- After a step that is not the last one. -/
theorem Clear.more (g : Clear h r n k K) (P : Mul.pre [r, a, b, n] h)
    (ne : k.toNat + 1 ≠ 2*n.toNat) :
    Clear h r n (k + 1#64) (K.store (r.toNat + 8*k.toNat) 8 (0#64 : W64).toNat) := by
  have := g.1
  exact ⟨by rw [g.succ P]; omega, by rw [g.store, g.succ P]⟩

/-- The start of the two other loops, from the heap with `2n` zeros. -/
theorem Inner.start (P : 0 < n.toNat)
    (e : K = h.fill 8 r.toNat (clear (h.words 8 r.toNat (2*n.toNat)) (2*n.toNat))) :
    Inner h r a b n r (r + n <<< 3) 0#64 0#64 0#64 K :=
  ⟨(BitVec.add_zero r).symm, rfl, P, P, rfl, e⟩

theorem Clear.last (g : Clear h r n k K) (e : k.toNat + 1 = 2*n.toNat) :
    Inner h r a b n r (r + n <<< 3) 0#64 0#64 0#64
      (K.store (r.toNat + 8*k.toNat) 8 (0#64 : W64).toNat) :=
  Inner.start (by omega) (by rw [g.store, e])

/-- Without limbs there is nothing to do. -/
theorem nothing (h : Heap) (r a b : W64) : Mul.post [r, a, b, 0#64] h [] h :=
  ⟨rfl, (Heap.fill_words (n := 2 * (0#64 : W64).toNat) (Nat.le_refl 8)).symm⟩

/-! ## The two other loops -/

theorem Inner.room (g : Inner h r a b n p q i j c K) (P : Mul.pre [r, a, b, n] h) :
    allowed K.rd (a.toNat + 8*i.toNat) 8 = true ∧ allowed K.rd (b.toNat + 8*j.toNat) 8 = true ∧
      allowed K.rd (r.toNat + 8*(i.toNat+j.toNat)) 8 = true ∧
      allowed K.wr (r.toNat + 8*(i.toNat+j.toNat)) 8 = true ∧
      allowed K.wr (r.toNat + 8*(i.toNat+n.toNat)) 8 = true := by
  obtain ⟨-, -, li, lj, -, rfl⟩ := g
  exact ⟨P.2.1.get li, P.2.2.1.get lj, P.1.read.get (by omega), P.1.get (by omega),
    P.1.get (by omega)⟩

/-- The address of limb `i + j` of `r`. -/
theorem Inner.at_step (g : Inner h r a b n p q i j c K) (P : Mul.pre [r, a, b, n] h) :
    (p + j <<< 3).toNat = r.toNat + 8*(i.toNat+j.toNat) := by
  obtain ⟨rfl, -, li, lj, -, -⟩ := g
  have := P.1.room
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-- The address of limb `i + n` of `r`. -/
theorem Inner.at_row (g : Inner h r a b n p q i j c K) (P : Mul.pre [r, a, b, n] h) :
    (q + i <<< 3).toNat = r.toNat + 8*(i.toNat+n.toNat) := by
  obtain ⟨-, rfl, li, lj, -, -⟩ := g
  have := P.1.room
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **One step.** The code reads `x = a[i]`, `y = b[j]` and `z = r[i+j]`, and stores the low word of
`x y + z + c`. -/
theorem Inner.step (g : Inner h r a b n p q i j c K) (P : Mul.pre [r, a, b, n] h) {x y z : W64}
    (hx : x = BitVec.ofNat 64 (K.mem.read (a.toNat + 8*i.toNat) 8))
    (hy : y = BitVec.ofNat 64 (K.mem.read (b.toNat + 8*j.toNat) 8))
    (hz : z = BitVec.ofNat 64 (K.mem.read (r.toNat + 8*(i.toNat+j.toNat)) 8)) :
    BitVec.setWidth 64 (term x y z c >>> 64) = (now h r a b n i.toNat (j.toNat+1)).2 ∧
      K.store (r.toNat + 8*(i.toNat+j.toNat)) 8 (z + c + y * x).toNat =
        h.fill 8 r.toNat (now h r a b n i.toNat (j.toNat+1)).1 := by
  obtain ⟨-, -, li, lj, hc, rfl⟩ := g
  rw [Limb.read_apart (by rw [now_length]; exact P.2.2.2.1) li] at hx
  rw [Limb.read_apart (by rw [now_length]; exact P.2.2.2.2) lj] at hy
  rw [Limb.read_same P.1 now_length (by omega)] at hz
  have e : now h r a b n i.toNat (j.toNat+1) =
      (setNth (now h r a b n i.toNat j.toNat).1 (i.toNat+j.toNat)
          (BitVec.setWidth 64 (term x y z c)),
        BitVec.setWidth 64 (term x y z c >>> 64)) := by
    rw [hx, hy, hz, hc]; rfl
  refine ⟨by rw [e], ?_⟩
  rw [e, ← low]
  exact Limb.store_same now_length (by omega) _

/-- After a step that is not the last one of its row. -/
theorem Inner.more (g : Inner h r a b n p q i j c K) {c' : W64} {K' : Heap}
    (t : c' = (now h r a b n i.toNat (j.toNat+1)).2 ∧
      K' = h.fill 8 r.toNat (now h r a b n i.toNat (j.toNat+1)).1) (ne : n ≠ j + 1#64) :
    Inner h r a b n p q i (j + 1#64) c' K' ∧
      rest n.toNat i.toNat (j + 1#64).toNat < rest n.toNat i.toNat j.toNat := by
  obtain ⟨hp, hq, li, lj, -, -⟩ := g
  have e := Limb.succ lj
  have : (j + 1#64).toNat ≠ n.toNat := fun g => ne (BitVec.eq_of_toNat_eq g.symm)
  exact ⟨⟨hp, hq, li, by omega, by rw [e]; exact t.1, by rw [e]; exact t.2⟩,
    by rw [e]; exact rest_step li lj⟩

/-- The end of a row: the carry goes to limb `i + n`. -/
theorem Inner.row (g : Inner h r a b n p q i j c K) {c' : W64} {K' : Heap}
    (t : c' = (now h r a b n i.toNat (j.toNat+1)).2 ∧
      K' = h.fill 8 r.toNat (now h r a b n i.toNat (j.toNat+1)).1) (e : n = j + 1#64) :
    K'.store (r.toNat + 8*(i.toNat+n.toNat)) 8 c'.toNat =
      h.fill 8 r.toNat (before h r a b n (i.toNat+1)) := by
  obtain ⟨-, -, li, lj, -, -⟩ := g
  have s : j.toNat + 1 = n.toNat := by rw [← Limb.succ lj, ← e]
  rw [s] at t
  rw [t.1, t.2]
  exact Limb.store_same now_length (by omega) _

/-- After a row that is not the last one. -/
theorem Inner.next (g : Inner h r a b n p q i j c K) (ne : i + 1#64 ≠ n) :
    Inner h r a b n (p + 8#64) q (i + 1#64) 0#64 0#64
        (h.fill 8 r.toNat (before h r a b n (i.toNat+1))) ∧
      rest n.toNat (i + 1#64).toNat (0#64 : W64).toNat < rest n.toNat i.toNat j.toNat := by
  obtain ⟨rfl, hq, li, lj, -, -⟩ := g
  have e := Limb.succ li
  have : (i + 1#64).toNat ≠ n.toNat := fun g => ne (BitVec.eq_of_toNat_eq g)
  exact ⟨⟨Limb.mul_next r i, hq, by omega, Nat.zero_lt_of_lt lj, rfl, by rw [e]; rfl⟩,
    by rw [e]; exact rest_row li lj⟩

/-- After the last row. -/
theorem Inner.done (g : Inner h r a b n p q i j c K) (e : i + 1#64 = n) :
    Mul.post [r, a, b, n] h [] (h.fill 8 r.toNat (before h r a b n (i.toNat+1))) := by
  obtain ⟨-, -, li, -, -, -⟩ := g
  refine ⟨rfl, ?_⟩
  rw [← Limb.succ li, e, mul_eq]; rfl

end AsIf.Machine.MulLoops
