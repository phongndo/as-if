import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbCalls

/-!
The loops of `copy`, `sub`, `shr`, `mul_limb`, `part` and `whole`, without an architecture.

Step `i` of each loop stores one word in limb `i` of the array `r`. `Fills` says that, and gives
what a proof about the code needs at a step: the limbs from `i` on are still the first ones
(`Fills.load`), and a store of the right word makes the array of the next step (`Fills.store`).
Then each function has the list after `i` steps, and the word of step `i` as the code computes it.
-/

namespace AsIf.Machine.LimbLoops

open AsIf.Math64

/-- From the list `l` with `n` limbs a loop makes `f i` in `i` steps. Step `i` stores `v i`. -/
structure Fills (l : List W64) (n : Nat) (f : Nat → List W64) (v : Nat → W64) : Prop where
  length : l.length = n
  zero : f 0 = l
  step : ∀ i, f (i+1) = setNth (f i) i (v i)

section
variable {l : List W64} {f : Nat → List W64} {v : Nat → W64} {h : Heap} {r a m n i j : Nat}

theorem Fills.len (s : Fills l n f v) : ∀ i, (f i).length = n
  | 0 => by rw [s.zero, s.length]
  | i+1 => by rw [s.step]; exact List.length_set.trans (s.len i)

/-- A limb does not change before its step. -/
theorem Fills.later (s : Fills l n f v) : ∀ {i : Nat}, i ≤ j → nth (f i) j = nth l j
  | 0, _ => by rw [s.zero]
  | i+1, le => by
    refine Eq.trans ?_ (s.later (Nat.le_of_succ_le le))
    rw [s.step]
    show (List.set _ i _).getD j _ = List.getD _ j _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

variable (s : Fills (h.words 8 r n) n f v) (p : h.Array 8 r n true)
include s

/-- The heap before the first step. -/
theorem Fills.start : h = h.fill 8 r (f 0) := by
  rw [s.zero]; exact (Heap.fill_words (Nat.le_refl 8)).symm

include p in
/-- A load of limb `j` before its step. -/
theorem Fills.load (le : i ≤ j) (lt : j < n) :
    BitVec.ofNat 64 ((h.fill 8 r (f i)).mem.read (r + 8*j) 8) = nth (h.words 8 r n) j :=
  (Limb.read_same p (s.len i) lt).trans (s.later le)

include p in
/-- A load of limb `i` at its step. -/
theorem Fills.same (lt : i < n) :
    BitVec.ofNat 64 ((h.fill 8 r (f i)).mem.read (r + 8*i) 8) = nth (f i) i :=
  Limb.read_same p (s.len i) lt

/-- A load from another array. -/
theorem Fills.other (o : Apart r (8*n) a (8*m)) (lt : j < m) :
    BitVec.ofNat 64 ((h.fill 8 r (f i)).mem.read (a + 8*j) 8) = nth (h.words 8 a m) j :=
  Limb.read_apart (by rw [s.len]; exact o) lt

/-- The store of step `i`. -/
theorem Fills.store (lt : i < n) {x : W64} (e : x = v i) :
    (h.fill 8 r (f i)).store (r + 8*i) 8 x.toNat = h.fill 8 r (f (i+1)) := by
  rw [Limb.store_same (s.len i) lt, s.step, e]

end

/-! The number of a step as a word -/

section
variable {n i : W64}

/-- There is another step. -/
theorem more (lt : i.toNat < n.toNat) (ne : n ≠ i + 1#64) : (i + 1#64).toNat < n.toNat := by
  have e := Limb.succ (n := n) lt
  exact Nat.lt_of_le_of_ne (e ▸ lt) fun g => ne (BitVec.eq_of_toNat_eq g.symm)

/-- That was the last step. -/
theorem last (lt : i.toNat < n.toNat) (e : n = i + 1#64) : n.toNat = i.toNat + 1 :=
  (congrArg _ e).trans (Limb.succ (n := n) lt)

theorem left_up (lt : i.toNat < n.toNat) : n.toNat - (i + 1#64).toNat < n.toNat - i.toNat := by
  rw [Limb.succ (n := n) lt]; omega

theorem left_down (lt : i.toNat < n.toNat) :
    (n - i + 18446744073709551615#64).toNat < (n - i).toNat := by
  have e := Limb.succ (n := n) lt
  rw [Limb.sub_next, BitVec.toNat_sub_of_le (show i + 1#64 ≤ n by rw [BitVec.le_def, e]; exact lt),
    BitVec.toNat_sub_of_le (Nat.le_of_lt lt), e]
  omega

theorem sub_one (n i : W64) : (n - i == 1#64) = (n == i + 1#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h
  · rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
  · rw [h, BitVec.add_comm, BitVec.add_sub_cancel]

theorem bit_false {b : Bool} : (bit64 b == 0#64) = false ↔ b = true := by cases b <;> decide

/-- `cmp n - i, 1` and `b.eq`. -/
theorem arm_end : (Bi.eq.eval (n - i) 1#64 == 0#64) = false ↔ n = i + 1#64 := by
  show (bit64 _ == _) = _ ↔ _
  rw [bit_false, sub_one, beq_iff_eq]

theorem arm_on : (Bi.eq.eval (n - i) 1#64 == 0#64) = true ↔ n ≠ i + 1#64 := by
  rw [← Bool.not_eq_false, arm_end]

/-- `dec n - i` and `je`. -/
theorem x86_end :
    (Bi.eq.eval (n - i + 18446744073709551615#64) 0#64 == 0#64) = false ↔ n = i + 1#64 := by
  show (bit64 _ == _) = _ ↔ _
  rw [Limb.sub_next, bit_false, beq_iff_eq]
  constructor <;> intro h
  · rw [← BitVec.sub_add_cancel n (i + 1#64), h, BitVec.zero_add]
  · rw [← h, BitVec.sub_self]

theorem x86_on :
    (Bi.eq.eval (n - i + 18446744073709551615#64) 0#64 == 0#64) = true ↔ n ≠ i + 1#64 := by
  rw [← Bool.not_eq_false, x86_end]

/-- `cmp` and a branch for `x < n`. -/
theorem below : (Bi.ult.eval i n == 0#64) = false ↔ i.toNat < n.toNat := by
  show (bit64 _ == _) = _ ↔ _
  rw [bit_false, BitVec.ult, decide_eq_true_iff]

theorem above : (Bi.ult.eval i n == 0#64) = true ↔ ¬ i.toNat < n.toNat := by
  rw [← Bool.not_eq_false, below]

theorem x86_above : (Bi.xor.eval (Bi.ult.eval i n) 1#64 == 0#64) = false ↔ ¬ i.toNat < n.toNat := by
  show ((bit64 (BitVec.ult i n)) ^^^ 1#64 == 0#64) = false ↔ _
  rw [← decide_eq_true_iff (p := i.toNat < n.toNat)]
  show _ ↔ ¬ BitVec.ult i n = true
  cases BitVec.ult i n <;> decide

theorem x86_below : (Bi.xor.eval (Bi.ult.eval i n) 1#64 == 0#64) = true ↔ i.toNat < n.toNat := by
  rw [← Bool.not_eq_false, x86_above, Decidable.not_not]

theorem arm_below : (Bi.eq.eval (Bi.xor.eval (Bi.ult.eval i n) 1#64) 0#64 == 0#64) = false ↔
    i.toNat < n.toNat := by
  show (bit64 _ == _) = _ ↔ _
  rw [bit_false, x86_below]

theorem arm_above : (Bi.eq.eval (Bi.xor.eval (Bi.ult.eval i n) 1#64) 0#64 == 0#64) = true ↔
    ¬ i.toNat < n.toNat := by
  rw [← Bool.not_eq_false, arm_below]

end

/-! ## `copy` -/

def copied (r a : List W64) (i : Nat) : List W64 := loop (fun k r => setNth r k (nth a k)) i r

theorem copy_fills {r a : List W64} {n : Nat} (e : r.length = n) :
    Fills r n (copied r a) (nth a ·) := ⟨e, rfl, fun _ => rfl⟩

theorem copy_run (r a : List W64) (n : Nat) : asif_m64_copy r a n = copied r a n := rfl

/-! ## `part` -/

def taken (r a : List W64) (low i : Nat) : List W64 :=
  loop (fun k r => setNth r k (nth a (low + k))) i r

theorem part_fills {r a : List W64} {low n : Nat} (e : r.length = n) :
    Fills r n (taken r a low) (fun k => nth a (low + k)) := ⟨e, rfl, fun _ => rfl⟩

theorem part_run (r a : List W64) (low n : Nat) : asif_m64_part r a low n = taken r a low n := rfl

/-- The address of the first limb, as both codes compute it. -/
def origin (a low : W64) : W64 := Bi.add.eval a (Bi.shl.eval low 3#64)

theorem part_at {a low i : W64} {m : Nat} (h : a.toNat + 8*m ≤ 2^64)
    (lt : low.toNat + i.toNat < m) :
    (origin a low + 8#64 * i).toNat = a.toNat + 8*(low.toNat + i.toNat) := by
  show (a + low <<< (3 % 64) + 8#64 * i).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  omega

theorem shl_three (i : W64) : Bi.shl.eval i 3#64 = 8#64 * i := by
  apply BitVec.eq_of_toNat_eq
  show (i <<< (3 % 64)).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.reduceMod, Nat.reducePow]
  omega

/-! ## `whole` -/

def zeros (r : List W64) (i : Nat) : List W64 := loop (fun k r => setNth r k 0#64) i r

theorem whole_fills {r : List W64} {n : Nat} (e : r.length = n) :
    Fills r n (zeros r) (fun _ => 0#64) := ⟨e, rfl, fun _ => rfl⟩

theorem whole_run (r : List W64) (c : W64) (n : Nat) :
    asif_m64_whole r c n = setNth (zeros r n) (n - 1) c := rfl

/-- The address of the last limb. The array may end at `2^64`. -/
theorem end_at {r n : W64} (h : r.toNat + 8*n.toNat ≤ 2^64) (pos : 0 < n.toNat) :
    (Bi.add.eval r (Bi.shl.eval n 3#64) + 18446744073709551608#64).toNat =
      r.toNat + 8*(n.toNat - 1) := by
  rw [show (18446744073709551608#64 : W64) = -(8#64) from by decide, ← BitVec.sub_eq_add_neg]
  show (r + n <<< (3 % 64) - 8#64).toNat = _
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  have := r.isLt
  omega

/-! ## `mul_limb` -/

/-- One step: a product and a carry. -/
def product (x c k : W64) : W128 := x.setWidth 128 * c.setWidth 128 + k.setWidth 128

/-- The array and the carry after `i` steps. -/
def scaled (r : List W64) (c : W64) (i : Nat) : List W64 × W64 :=
  loop (fun k (r, t) => (setNth r k ((product (nth r k) c t).setWidth 64),
    (product (nth r k) c t >>> 64).setWidth 64)) i (r, 0#64)

theorem mul_limb_fills {r : List W64} {c : W64} {n : Nat} (e : r.length = n) :
    Fills r n (fun i => (scaled r c i).1)
      (fun i => (product (nth (scaled r c i).1 i) c (scaled r c i).2).setWidth 64) :=
  ⟨e, rfl, fun _ => rfl⟩

theorem product_nat (x c k : W64) :
    x.toNat * c.toNat ≤ (2^64 - 1) * (2^64 - 1) ∧ (product x c k).toNat =
      (x.toNat * c.toNat + k.toNat) % 2^128 := by
  have hx := x.isLt
  have hc := c.isLt
  have hk := k.isLt
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hc)
  refine ⟨this, ?_⟩
  unfold product
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := c.toNat) (by omega),
    Nat.mod_eq_of_lt (a := k.toNat) (by omega), Nat.mod_add_mod]

/-- The limb that a step stores. -/
theorem product_low (x c k : W64) :
    (product x c k).setWidth 64 = Bi.add.eval (Bi.mul.eval c x) k := by
  apply BitVec.eq_of_toNat_eq
  show _ = (c * x + k).toNat
  rw [BitVec.toNat_setWidth, (product_nat x c k).2, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.mul_comm c.toNat]
  omega

/-- The carry of a step. -/
theorem product_high (x c k : W64) : (product x c k >>> 64).setWidth 64 =
    Bi.add.eval (Bi.mulhu.eval c x) (Tr.carry.eval (Bi.mul.eval c x) k 0#64) := by
  apply BitVec.eq_of_toNat_eq
  have ⟨b, e⟩ := product_nat x c k
  have hk := k.isLt
  show _ = (BitVec.ofNat 64 (c.toNat * x.toNat / 2^64) +
    BitVec.ofNat 64 (((c * x).toNat + k.toNat + 0) / 2^64)).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_mul,
    Nat.mul_comm c.toNat]
  omega

theorem mul_limb_post {h K : Heap} {r n c k : W64} {j : Nat} (e : n.toNat = j)
    (hk : k = (scaled (h.words 8 r.toNat n.toNat) c j).2)
    (hK : K = h.fill 8 r.toNat (scaled (h.words 8 r.toNat n.toNat) c j).1) :
    MulLimb.post [r, n, c] h [k] K := by
  subst e; exact ⟨congrArg (fun x => [x]) hk, hK⟩

/-! ## `sub` -/

/-- One step: a difference and a borrow. -/
def difference (x y b : W64) : W128 := x.setWidth 128 - y.setWidth 128 - b.setWidth 128

/-- The array and the borrow after `i` steps. -/
def lowered (r a : List W64) (i : Nat) : List W64 × W64 :=
  loop (fun k (r, b) => (setNth r k ((difference (nth r k) (nth a k) b).setWidth 64),
    (difference (nth r k) (nth a k) b >>> 64).setWidth 64 &&& 1#64)) i (r, 0#64)

theorem sub_fills {r a : List W64} {n : Nat} (e : r.length = n) :
    Fills r n (fun i => (lowered r a i).1)
      (fun i => (difference (nth (lowered r a i).1 i) (nth a i) (lowered r a i).2).setWidth 64) :=
  ⟨e, rfl, fun _ => rfl⟩

theorem difference_nat (x y b : W64) : (difference x y b).toNat =
    (x.toNat + (2^128 - y.toNat) + (2^128 - b.toNat)) % 2^128 := by
  have hx := x.isLt
  have hy := y.isLt
  have hb := b.isLt
  unfold difference
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

/-- The limb that a step stores. -/
theorem difference_low (x y b : W64) :
    (difference x y b).setWidth 64 = Bi.sub.eval x (Bi.add.eval b y) := by
  apply BitVec.eq_of_toNat_eq
  have hy := y.isLt
  have hb := b.isLt
  show _ = (x - (b + y)).toNat
  rw [BitVec.toNat_setWidth, difference_nat, BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- The borrow is odd if one of the two parts of the code borrows, but not both. -/
theorem difference_high (x y b : W64) : (difference x y b >>> 64).setWidth 64 &&& 1#64 =
    bit64 (decide (2^64 ≤ b.toNat + y.toNat) ^^ BitVec.ult x (b + y)) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hb := b.isLt
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, difference_nat, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
    BitVec.ult, BitVec.toNat_add]
  by_cases c : 2^64 ≤ b.toNat + y.toNat <;>
    by_cases d : x.toNat < (b.toNat + y.toNat) % 2^64 <;>
    simp only [c, d, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, bit64, Bool.cond_true, Bool.cond_false, BitVec.toNat_ofNat] <;>
    omega

theorem carry_bit (b y : W64) :
    Tr.carry.eval b y 0#64 = bit64 (decide (2^64 ≤ b.toNat + y.toNat)) := by
  have hy := y.isLt
  have hb := b.isLt
  show BitVec.ofNat 64 ((b.toNat + y.toNat + 0) / 2^64) = _
  by_cases c : 2^64 ≤ b.toNat + y.toNat
  · rw [decide_eq_true c, show (b.toNat + y.toNat + 0) / 2^64 = 1 by omega]; rfl
  · rw [decide_eq_false c, show (b.toNat + y.toNat + 0) / 2^64 = 0 by omega]; rfl

theorem sub_post {h K : Heap} {r a n b : W64} {j : Nat} (e : n.toNat = j)
    (hb : b = (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) j).2)
    (hK : K = h.fill 8 r.toNat
      (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) j).1) :
    Sub.post [r, a, n] h [b] K := by
  subst e; exact ⟨congrArg (fun x => [x]) hb, hK⟩

/-- `adc`, `sub`, `sbb` and `and`. -/
theorem x86_borrow (x y b : W64) : Bi.and.eval (Un.eval (.zext 32) (Bi.sub.eval
      (Bi.sub.eval 0#64 (Tr.carry.eval b y 0#64)) (Bi.ult.eval x (Bi.add.eval b y)))) 1#64 =
    (difference x y b >>> 64).setWidth 64 &&& 1#64 := by
  rw [difference_high, carry_bit]
  show Bi.and.eval (Un.eval (.zext 32) (Bi.sub.eval _ (bit64 (BitVec.ult x (b + y))))) _ = _
  cases decide (2^64 ≤ b.toNat + y.toNat) <;> cases BitVec.ult x (b + y) <;> rfl

/-- `adds`, `cset`, `subs`, `ngc` and `and`. -/
theorem arm_borrow (x y b : W64) : Bi.and.eval (Bi.add.eval (Bi.xor.eval (Tr.sel.eval
      (Bi.eq.eval (Tr.carry.eval b y 0#64) 0#64) 0#64 1#64) 18446744073709551615#64)
      (Bi.xor.eval (Bi.ult.eval x (Bi.add.eval b y)) 1#64)) 1#64 =
    (difference x y b >>> 64).setWidth 64 &&& 1#64 := by
  rw [difference_high, carry_bit]
  show Bi.and.eval (Bi.add.eval _ (Bi.xor.eval (bit64 (BitVec.ult x (b + y))) _)) _ = _
  cases decide (2^64 ≤ b.toNat + y.toNat) <;> cases BitVec.ult x (b + y) <;> rfl

theorem product_comm (x c k : W64) : product x c k = product c x k := by
  unfold product; rw [BitVec.mul_comm]

/-- `adds` and `cinc`. -/
theorem arm_carry (x c k : W64) : (product x c k >>> 64).setWidth 64 =
    Tr.sel.eval (Bi.eq.eval (Tr.carry.eval (Bi.mul.eval x c) k 0#64) 0#64) (Bi.mulhu.eval x c)
      (Bi.mulhu.eval x c + 1#64) := by
  rw [product_comm, product_high, carry_bit]
  cases decide (2^64 ≤ (Bi.mul.eval x c).toNat + k.toNat)
  · exact BitVec.add_zero _
  · rfl

/-! ## `shr` -/

/-- Limb `j`, or zero after the last one. -/
def limb (r : List W64) (n j : Nat) : W64 := cond (Nat.blt j n) (nth r j) 0#64

/-- Two limbs, shifted down by `b`. -/
def joined (low high : W64) (b : W) : W64 :=
  cond (b == 0#32) low (low >>> b.toNat ||| high <<< (64#32 - b).toNat)

/-- The word of step `k`, from the array `r` before the step. -/
def shrWord (r : List W64) (n : Nat) (s : W) (k : Nat) : W64 :=
  joined (limb r n (k + (udiv s 64#32).toNat)) (limb r n (k + (udiv s 64#32).toNat + 1))
    (urem s 64#32)

/-- The array after `i` steps. -/
def shifted (r : List W64) (n : Nat) (s : W) (i : Nat) : List W64 :=
  loop (fun k r => setNth r k (shrWord r n s k)) i r

/-- A step reads limbs that have not changed. -/
theorem shr_fills {r : List W64} {n : Nat} {s : W} (e : r.length = n) :
    Fills r n (shifted r n s) (shrWord r n s) := by
  have f : Fills r n (shifted r n s) (fun k => shrWord (shifted r n s k) n s k) :=
    ⟨e, rfl, fun _ => rfl⟩
  refine ⟨e, rfl, fun i => (f.step i).trans ?_⟩
  unfold shrWord limb
  rw [f.later (Nat.le_add_right i _), f.later (Nat.le_succ_of_le (Nat.le_add_right i _))]

theorem shr_run (r : List W64) (n : Nat) (s : W) : asif_m64_shr r n s = shifted r n s n := rfl

theorem limb_in {r : List W64} {n j : Nat} (lt : j < n) : limb r n j = nth r j := by
  unfold limb; rw [show Nat.blt j n = true from Nat.ble_eq_true_of_le lt]; rfl

theorem limb_out {r : List W64} {n j : Nat} (ge : ¬ j < n) : limb r n j = 0#64 := by
  unfold limb
  rw [show Nat.blt j n = false from Bool.eq_false_iff.2 fun e => ge (Nat.le_of_ble_eq_true e)]; rfl

/-- The word of a step, with an amount below 64 in both shifts. -/
theorem joined_eq (low high : W64) (s : W) : joined low high (urem s 64#32) =
    low >>> (s.toNat % 64) ||| high <<< 1 <<< (63 - s.toNat % 64) := by
  have e : (urem s 64#32).toNat = s.toNat % 64 := BitVec.toNat_umod
  have lt := Nat.mod_lt s.toNat (show 0 < 64 by decide)
  unfold joined
  by_cases z : s.toNat % 64 = 0
  · rw [show urem s 64#32 = 0#32 from BitVec.eq_of_toNat_eq (e.trans z), z, ← BitVec.shiftLeft_add]
    show low = low >>> 0 ||| high <<< 64
    rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_eq_zero (Nat.le_refl 64), BitVec.or_zero]
  · rw [show (urem s 64#32 == 0#32) = false from
        beq_eq_false_iff_ne.2 fun c => z (by rw [← e, c]; rfl),
      ← BitVec.shiftLeft_add, e, BitVec.toNat_sub, e]
    show _ ||| high <<< _ = _
    rw [show (2^32 - s.toNat % 64 + (64#32).toNat) % 2^32 = 1 + (63 - s.toNat % 64) by
      rw [show (64#32).toNat = 64 from rfl]; omega]

/-- The number of whole limbs in the shift, as the code has it. -/
def skipped (s : W64) : W64 := Bi.shr.eval (Un.eval (.zext 32) s) 6#64

theorem lo_nat (s : W64) : (Un.eval (.zext 32) s).toNat = (lo s).toNat := by
  have := (lo s).isLt
  show ((lo s).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth]
  omega

theorem skipped_nat (s : W64) :
    (skipped s).toNat = (udiv (lo s) 64#32).toNat ∧ (skipped s).toNat < 2^26 := by
  have := (lo s).isLt
  have e : (skipped s).toNat = (lo s).toNat / 2^6 := by
    show ((Un.eval (.zext 32) s) >>> (6 % 64)).toNat = _
    rw [BitVec.toNat_ushiftRight, lo_nat, Nat.shiftRight_eq_div_pow]
  refine ⟨by unfold udiv; rw [BitVec.toNat_udiv, e]; rfl, ?_⟩
  omega

variable {r n s i : W64} {h : Heap}

/-- The number of the first limb of a step does not wrap. -/
theorem skip_nat (p : r.toNat + 8*n.toNat ≤ 2^64) (lt : i.toNat < n.toNat) :
    (skipped s + i).toNat = i.toNat + (udiv (lo s) 64#32).toNat ∧
      (skipped s + i + 1#64).toNat = i.toNat + (udiv (lo s) 64#32).toNat + 1 := by
  have ⟨e, b⟩ := skipped_nat s
  rw [← e]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem skip_at (p : r.toNat + 8*n.toNat ≤ 2^64)
    (lt : i.toNat + (udiv (lo s) 64#32).toNat < n.toNat) :
    (Bi.add.eval (r + 8#64 * i) (Bi.shl.eval (skipped s) 3#64)).toNat =
      r.toNat + 8*(i.toNat + (udiv (lo s) 64#32).toNat) := by
  rw [shl_three]
  rw [← (skipped_nat s).1] at lt ⊢
  show (r + 8#64 * i + 8#64 * skipped s).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem skip_next (p : r.toNat + 8*n.toNat ≤ 2^64)
    (lt : i.toNat + (udiv (lo s) 64#32).toNat + 1 < n.toNat) :
    (Bi.add.eval (r + 8#64 * i) (Bi.shl.eval (skipped s) 3#64) + 8#64).toNat =
      r.toNat + 8*(i.toNat + (udiv (lo s) 64#32).toNat + 1) := by
  rw [BitVec.toNat_add, skip_at p (Nat.lt_of_succ_lt lt), show (8#64).toNat = 8 from rfl]
  omega

theorem six_bits (w : W64) : w.toNat % 64 = (w.setWidth 6).toNat := (BitVec.toNat_setWidth 6 w).symm

theorem flip_six : ∀ w : BitVec 6, (w ^^^ 63#6).toNat = 63 - w.toNat := by decide

/-- `shrd`, with an amount that the code takes modulo 64. -/
theorem x86_joined {low high x y : W64} (hx : x = low) (hy : y = high) :
    Bi.or.eval (Bi.shr.eval x (Bi.and.eval (Un.eval (.zext 32) (Un.eval (.zext 32) s)) 63#64))
      (Bi.shl.eval (Bi.shl.eval y 1#64)
        (Bi.sub.eval 63#64 (Bi.and.eval (Un.eval (.zext 32) (Un.eval (.zext 32) s)) 63#64))) =
      joined low high (urem (lo s) 64#32) := by
  subst hx hy
  have e : (Bi.and.eval (Un.eval (.zext 32) (Un.eval (.zext 32) s)) 63#64).toNat =
      (lo s).toNat % 64 := by
    show ((lo (Un.eval (.zext 32) s)).setWidth 64 &&& 63#64).toNat = _
    rw [show lo (Un.eval (.zext 32) s) = lo s from BitVec.eq_of_toNat_eq (by
      have := (lo s).isLt
      rw [← lo_nat, lo_nat (Un.eval (.zext 32) s), ← lo_nat s]
      show (Un.eval (.zext 32) s).toNat % 2^32 = _
      rw [lo_nat]; omega)]
    rw [BitVec.toNat_and, show (63#64).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact congrArg (· % 2^6) (lo_nat s)
  rw [joined_eq]
  show x >>> (BitVec.toNat _ % 64) ||| y <<< (1 % 64) <<< ((63#64 - _).toNat % 64) = _
  rw [BitVec.toNat_sub, e, Nat.mod_mod, show (63#64).toNat = 63 from rfl,
    show (2^64 - (lo s).toNat % 64 + 63) % 2^64 % 64 = 63 - (lo s).toNat % 64 by omega]

/-- `lsl`, `lsr` and `orr`, with the complement of the amount. -/
theorem arm_joined {low high x y : W64} (hx : x = low) (hy : y = high) :
    Bi.or.eval (Bi.shl.eval (Bi.shl.eval y 1#64)
        (Bi.xor.eval (Un.eval (.zext 32) s) 4294967295#64))
      (Bi.shr.eval x (Un.eval (.zext 32) s)) = joined low high (urem (lo s) 64#32) := by
  subst hx hy
  rw [joined_eq, BitVec.or_comm]
  show y <<< (1 % 64) <<< (BitVec.toNat (_ ^^^ _) % 64) ||| x >>> (BitVec.toNat _ % 64) = _
  rw [six_bits, BitVec.setWidth_xor, show (4294967295#64 : W64).setWidth 6 = 63#6 from rfl,
    flip_six, ← six_bits, lo_nat]

end AsIf.Machine.LimbLoops
