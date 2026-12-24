import AsIf.Machine.Basic

/-!
Reads and writes of memory, and the check `allowed`.

An address is a natural number here, so ranges do not wrap. The two facts from which the others
follow are `read_eq_iff`, which gives a read by its bytes, and `write_apply`, which gives the bytes
after a write. The end of the file is about arrays of 64-bit limbs.
-/

namespace AsIf.Machine

open AsIf.Math64

theorem pow256 (n : Nat) : 256^n = 2^(8*n) := by rw [Nat.pow_mul]

theorem pow256_pos (n : Nat) : 0 < 256^n := Nat.pow_pos (by decide)

namespace Mem

variable {m m' : Mem} {a b n k v v' : Nat}

/-! Reads -/

theorem read_zero (m : Mem) (a : Nat) : m.read a 0 = 0 := rfl

theorem read_succ (m : Mem) (a n : Nat) :
    m.read a (n+1) = (m a).toNat + 256 * m.read (a+1) n := rfl

theorem read_one (m : Mem) (a : Nat) : m.read a 1 = (m a).toNat := rfl

/-- Two reads of equal bytes, also at different addresses. -/
theorem read_congr_at (h : ∀ i, i < n → m (a+i) = m' (b+i)) : m.read a n = m'.read b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have e : m a = m' b := h 0 (Nat.succ_pos _)
    rw [read_succ, read_succ, e, ih (a := a+1) (b := b+1) fun i lt => by
      have e := h (i+1) (Nat.succ_lt_succ lt)
      rwa [Nat.add_right_comm a 1 i, Nat.add_right_comm b 1 i]]

theorem read_congr (h : ∀ i, i < n → m (a+i) = m' (a+i)) : m.read a n = m'.read a n :=
  read_congr_at h

theorem read_lt (m : Mem) (a n : Nat) : m.read a n < 256^n := by
  induction n generalizing a with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih (a+1)
    have := (m a).isLt
    rw [read_succ, Nat.pow_succ]
    omega

theorem read_mod (m : Mem) (a n : Nat) : m.read a n % 256^n = m.read a n :=
  Nat.mod_eq_of_lt (m.read_lt a n)

/-- At most 8 bytes fit a 64-bit word. -/
theorem read_lt_word (m : Mem) (a : Nat) (h : n ≤ 8) : m.read a n < 2^64 :=
  Nat.lt_of_lt_of_le (m.read_lt a n) (Nat.pow_le_pow_right (n := 256) (by decide) h)

theorem toNat_read (m : Mem) (a : Nat) (h : n ≤ 8) :
    (BitVec.ofNat 64 (m.read a n)).toNat = m.read a n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (m.read_lt_word a h)]

/-- Two ranges that follow each other. -/
theorem read_add (m : Mem) (a n k : Nat) :
    m.read a (n+k) = m.read a n + 256^n * m.read (a+n) k := by
  induction n generalizing a with
  | zero => simp [read_zero]
  | succ n ih =>
    rw [Nat.add_right_comm, read_succ, read_succ, ih, Nat.pow_succ, Nat.add_right_comm a 1 n,
      Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256^n) 256, Nat.mul_assoc]
    exact (Nat.add_assoc _ _ _).symm

/-- The first bytes are the low digits, and the rest are the high digits. -/
theorem read_prefix (m : Mem) (a : Nat) (h : k ≤ n) : m.read a k = m.read a n % 256^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [read_add, Nat.add_mul_mod_self_left, read_mod]

theorem read_drop (m : Mem) (a : Nat) (h : k ≤ n) :
    m.read (a+k) (n-k) = m.read a n / 256^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [read_add, Nat.add_mul_div_left _ _ (pow256_pos k), Nat.div_eq_of_lt (m.read_lt a k),
    Nat.zero_add, Nat.add_sub_cancel_left]

/-- Bytes in the middle. -/
theorem read_part (m : Mem) (a : Nat) {i : Nat} (h : i + k ≤ n) :
    m.read (a+i) k = m.read a n / 256^i % 256^k := by
  rw [← read_drop m a (Nat.le_trans (Nat.le_add_right i k) h),
    ← read_prefix m (a+i) (Nat.le_sub_of_add_le' h)]

theorem read_byte (m : Mem) (a : Nat) {i : Nat} (h : i < n) :
    m.read a n / 256^i % 256 = (m (a+i)).toNat := by
  rw [← read_one, read_part m a (n := n) h]

/-- A read by its bytes. -/
theorem read_eq (h : ∀ i, i < n → (m (a+i)).toNat = v / 256^i % 256) : m.read a n = v % 256^n := by
  induction n generalizing a v with
  | zero => rw [read_zero, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    have e := h 0 (Nat.succ_pos _)
    rw [Nat.pow_zero, Nat.div_one, Nat.add_zero] at e
    rw [read_succ, e, ih (v := v / 256) fun i lt => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, h (i+1) (Nat.succ_lt_succ lt), Nat.pow_succ,
        Nat.mul_comm, Nat.div_div_eq_div_mul], Nat.pow_succ, Nat.mul_comm (256^n) 256, Nat.mod_mul]

theorem read_eq_iff : m.read a n = v % 256^n ↔ ∀ i, i < n → (m (a+i)).toNat = v / 256^i % 256 := by
  refine ⟨fun h i lt => ?_, read_eq⟩
  rw [← read_byte m a lt, h, pow256, pow256, show 8*n = 8*i + 8*(n-i) by omega, Nat.pow_add,
    Nat.mod_mul_right_div_self, show 8*(n-i) = 8 + 8*(n-i-1) by omega, Nat.pow_add]
  exact Nat.mod_mul_right_mod _ _ _

/-- Reads that agree have the same bytes. -/
theorem read_inj (h : m.read a n = m'.read a n) {x : Nat} (le : a ≤ x) (lt : x < a + n) :
    m x = m' x := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  apply BitVec.eq_of_toNat_eq
  rw [← read_byte m a (n := n) (by omega), h, read_byte m' a (by omega)]

/-! Writes -/

theorem write_apply (m : Mem) (a n v x : Nat) :
    m.write a n v x = if a ≤ x ∧ x < a + n then BitVec.ofNat 8 (v / 256^(x-a)) else m x := rfl

theorem write_in (m : Mem) (v : Nat) {x : Nat} (le : a ≤ x) (lt : x < a + n) :
    m.write a n v x = BitVec.ofNat 8 (v / 256^(x-a)) := ite_eq_left ⟨le, lt⟩

theorem write_out (m : Mem) (v : Nat) {x : Nat} (h : x < a ∨ a + n ≤ x) :
    m.write a n v x = m x := ite_eq_right (by omega)

theorem write_zero (m : Mem) (a v : Nat) : m.write a 0 v = m :=
  funext fun x => m.write_out v (by omega)

theorem write_add_apply (m : Mem) (a v : Nat) {i : Nat} (h : i < n) :
    m.write a n v (a+i) = BitVec.ofNat 8 (v / 256^i) := by
  rw [write_in m v (Nat.le_add_right a i) (by omega), Nat.add_sub_cancel_left]

/-- Only the low `n` bytes of the value count. -/
theorem write_mod (m : Mem) (a n v : Nat) : m.write a n (v % 256^n) = m.write a n v := by
  funext x
  by_cases h : a ≤ x ∧ x < a + n
  · rw [write_in _ _ h.1 h.2, write_in _ _ h.1 h.2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, pow256, pow256,
      show 8*n = 8*(x-a) + 8*(n-(x-a)) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
      show 8*(n-(x-a)) = 8 + 8*(n-(x-a)-1) by omega, Nat.pow_add]
    exact Nat.mod_mul_right_mod _ _ _
  · rw [write_out _ _ (by omega), write_out _ _ (by omega)]

theorem write_congr (m : Mem) (a : Nat) (h : v % 256^n = v' % 256^n) :
    m.write a n v = m.write a n v' := by rw [← write_mod, h, write_mod]

/-- A part of what was just written. -/
theorem read_write_part (m : Mem) (a v : Nat) {i : Nat} (h : i + k ≤ n) :
    (m.write a n v).read (a+i) k = v / 256^i % 256^k := by
  refine read_eq fun j lt => ?_
  rw [Nat.add_assoc, write_add_apply m a v (by omega), BitVec.toNat_ofNat, Nat.pow_add,
    Nat.div_div_eq_div_mul]

theorem read_write_prefix (m : Mem) (a v : Nat) (h : k ≤ n) :
    (m.write a n v).read a k = v % 256^k := by
  have e := read_write_part m a v (i := 0) (k := k) (n := n) (by omega)
  rwa [Nat.add_zero, Nat.pow_zero, Nat.div_one] at e

theorem read_write_same (m : Mem) (a n v : Nat) : (m.write a n v).read a n = v % 256^n :=
  read_write_prefix m a v (Nat.le_refl n)

theorem read_write_apart (m : Mem) (v : Nat) (h : a + n ≤ b ∨ b + k ≤ a) :
    (m.write b k v).read a n = m.read a n :=
  read_congr fun i lt => write_out m v (by omega)

/-- Writing back what is there. -/
theorem write_read (m : Mem) (a n : Nat) : m.write a n (m.read a n) = m := by
  funext x
  by_cases h : a ≤ x ∧ x < a + n
  · exact read_inj (a := a) (n := n) (by rw [read_write_same, read_mod]) h.1 h.2
  · exact write_out _ _ (by omega)

/-- A write hides an earlier one in its range. -/
theorem write_write (m : Mem) (v v' : Nat) (h : b ≤ a) (g : a + k ≤ b + n) :
    (m.write a k v).write b n v' = m.write b n v' := by
  funext x
  by_cases e : b ≤ x ∧ x < b + n
  · rw [write_in _ _ e.1 e.2, write_in _ _ e.1 e.2]
  · rw [write_out _ _ (by omega), write_out _ _ (by omega), write_out _ _ (by omega)]

theorem write_write_same (m : Mem) (a n v v' : Nat) :
    (m.write a n v).write a n v' = m.write a n v' :=
  write_write m v v' (Nat.le_refl _) (Nat.le_refl _)

/-- Writes to ranges that do not meet can change places. -/
theorem write_comm (m : Mem) (v v' : Nat) (h : a + n ≤ b ∨ b + k ≤ a) :
    (m.write a n v).write b k v' = (m.write b k v').write a n v := by
  funext x
  by_cases e : a ≤ x ∧ x < a + n
  · rw [write_out _ _ (by omega), write_in _ _ e.1 e.2, write_in _ _ e.1 e.2]
  · rw [write_out (a := a) _ _ (by omega)]
    by_cases f : b ≤ x ∧ x < b + k
    · rw [write_in _ _ f.1 f.2, write_in _ _ f.1 f.2]
    · rw [write_out _ _ (by omega), write_out _ _ (by omega), write_out _ _ (by omega)]

/-- One write as two. -/
theorem write_add (m : Mem) (a n k v : Nat) :
    m.write a (n+k) v = (m.write a n v).write (a+n) k (v / 256^n) := by
  funext x
  by_cases e : a + n ≤ x ∧ x < a + n + k
  · rw [write_in _ _ (by omega) (by omega), write_in _ _ e.1 e.2, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show n + (x - (a+n)) = x - a by omega]
  · rw [write_out (a := a+n) _ _ (by omega)]
    by_cases f : a ≤ x ∧ x < a + n
    · rw [write_in _ _ f.1 (by omega), write_in _ _ f.1 f.2]
    · rw [write_out _ _ (by omega), write_out _ _ (by omega)]

/-! Arrays of 64-bit limbs: limb `i` of the array at `a` is `m.read (a + 8*i) 8`. -/

theorem read_limb_same (m : Mem) (a i : Nat) (v : W64) :
    (m.write (a + 8*i) 8 v.toNat).read (a + 8*i) 8 = v.toNat := by
  rw [read_write_same]
  exact Nat.mod_eq_of_lt v.isLt

theorem read_limb_ne (m : Mem) (a : Nat) {i j : Nat} (v : Nat) (h : i ≠ j) :
    (m.write (a + 8*j) 8 v).read (a + 8*i) 8 = m.read (a + 8*i) 8 :=
  read_write_apart m v (by omega)

theorem read_limb (m : Mem) (a i j : Nat) (v : W64) :
    (m.write (a + 8*j) 8 v.toNat).read (a + 8*i) 8 =
      if i = j then v.toNat else m.read (a + 8*i) 8 := by
  by_cases h : i = j
  · rw [ite_eq_left h, h, read_limb_same]
  · rw [ite_eq_right h, read_limb_ne m a _ h]

/-- A limb as a part of the number in the whole array. -/
theorem limb_eq (m : Mem) (a : Nat) {i n : Nat} (h : i < n) :
    m.read (a + 8*i) 8 = m.read a (8*n) / 2^(64*i) % 2^64 := by
  rw [read_part m a (n := 8*n) (by omega), pow256, ← Nat.mul_assoc]

/-- An array by its first limb and by its last. -/
theorem read_limbs_succ (m : Mem) (a n : Nat) :
    m.read a (8*(n+1)) = m.read a 8 + 2^64 * m.read (a+8) (8*n) := by
  rw [Nat.mul_succ, Nat.add_comm (8*n), read_add]

theorem read_limbs_last (m : Mem) (a n : Nat) :
    m.read a (8*(n+1)) = m.read a (8*n) + 2^(64*n) * m.read (a + 8*n) 8 := by
  rw [Nat.mul_succ, read_add, pow256, ← Nat.mul_assoc]

/-- An array gets one more limb. -/
theorem read_limbs_push (m : Mem) (a n : Nat) (v : W64) :
    (m.write (a + 8*n) 8 v.toNat).read a (8*(n+1)) = m.read a (8*n) + 2^(64*n) * v.toNat := by
  rw [read_limbs_last, read_limb_same, read_write_apart m _ (Or.inl (Nat.le_refl _))]

theorem ofNat_read_limb (m : Mem) (a i : Nat) (v : W64) :
    BitVec.ofNat 64 ((m.write (a + 8*i) 8 v.toNat).read (a + 8*i) 8) = v := by
  rw [read_limb_same, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The address of a limb as a word. -/
theorem limb_address (p : W64) {i n : Nat} (room : p.toNat + 8*n ≤ 2^64) (h : i < n) :
    (p + BitVec.ofNat 64 (8*i)).toNat = p.toNat + 8*i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem read_limbs_congr {n : Nat} (h : ∀ i, i < n → m.read (a + 8*i) 8 = m'.read (b + 8*i) 8) :
    m.read a (8*n) = m'.read b (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read_limbs_last, read_limbs_last, ih fun i lt => h i (Nat.lt_succ_of_lt lt),
      h n (Nat.lt_succ_self n)]

end Mem

/-! The check of an access -/

variable {p q : Nat → Bool} {a b n k : Nat}

theorem allowed_iff : allowed p a n = true ↔ a + n ≤ 2^64 ∧ ∀ i, i < n → p (a+i) = true := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]

/-- The same with the addresses themselves. -/
theorem allowed_iff_range :
    allowed p a n = true ↔ a + n ≤ 2^64 ∧ ∀ x, a ≤ x → x < a + n → p x = true := by
  rw [allowed_iff]
  refine and_congr_right fun _ => ⟨fun h x le lt => ?_, fun h i lt => h _ (by omega) (by omega)⟩
  have e := h (x-a) (by omega)
  rwa [Nat.add_sub_cancel' le] at e

theorem allowed_room (h : allowed p a n = true) : a + n ≤ 2^64 := (allowed_iff.1 h).1

theorem allowed_at (h : allowed p a n = true) {x : Nat} (le : a ≤ x) (lt : x < a + n) :
    p x = true := (allowed_iff_range.1 h).2 x le lt

/-- A range inside of an allowed range. -/
theorem allowed_sub (h : allowed p a n = true) (le : a ≤ b) (ge : b + k ≤ a + n) :
    allowed p b k = true :=
  allowed_iff_range.2 ⟨Nat.le_trans ge (allowed_room h),
    fun _ l g => allowed_at h (Nat.le_trans le l) (Nat.lt_of_lt_of_le g ge)⟩

theorem allowed_le (h : allowed p a n = true) (le : k ≤ n) : allowed p a k = true :=
  allowed_sub h (Nat.le_refl a) (Nat.add_le_add_left le a)

theorem allowed_add : allowed p a (n+k) = true ↔ allowed p a n = true ∧ allowed p (a+n) k = true :=
  ⟨fun h => ⟨allowed_le h (by omega), allowed_sub h (by omega) (by omega)⟩, fun h =>
    allowed_iff_range.2 ⟨by have := allowed_room h.2; omega, fun x le lt => by
      by_cases g : x < a + n
      · exact allowed_at h.1 le g
      · exact allowed_at h.2 (by omega) (by omega)⟩⟩

theorem allowed_mono (h : allowed p a n = true) (g : ∀ x, p x = true → q x = true) :
    allowed q a n = true :=
  allowed_iff.2 ⟨allowed_room h, fun i lt => g _ ((allowed_iff.1 h).2 i lt)⟩

theorem allowed_zero (h : a ≤ 2^64) : allowed p a 0 = true :=
  allowed_iff.2 ⟨h, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- A limb of an allowed array. -/
theorem allowed_limb {i : Nat} (h : allowed p a (8*n) = true) (lt : i < n) :
    allowed p (a + 8*i) 8 = true := allowed_sub h (by omega) (by omega)

/-- What is read depends on the allowed bytes only. -/
theorem Mem.read_allowed {m m' : Mem} (h : allowed p a n = true)
    (g : ∀ x, p x = true → m x = m' x) : m.read a n = m'.read a n :=
  Mem.read_congr fun i lt => g _ ((allowed_iff.1 h).2 i lt)

end AsIf.Machine
