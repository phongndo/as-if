import AsIf.Machine.ArithWord

/-!
Reading a table of constants. `Flat c off n t` says that the chunk `c` holds the list `t` of `n`
words from the offset `off` on, and `Rows c off n k t` the same for `n` rows of `k` words. Both
are one comparison of two numbers, so the kernel checks a whole table at once.

`Flat.read` and `Rows.read` turn `c.get 8 p` into `get t i` and `get (get t i) j`. The address `p`
is given by its number. `word_nat` proves that equation for the addresses of compiled code.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- The `n` words `t` are in `c` from the offset `off` on. -/
def Flat (c : Chunk) (off n : Nat) (t : List W64) : Prop :=
  (Nat.beq t.length n && Nat.ble c.off off &&
    Nat.ble (off + 8 * t.length) (c.off + c.size) &&
    Nat.beq (Nat.shiftRight c.data (8 * (off - c.off)) % 2^(64 * t.length)) (big t)) = true

instance {c : Chunk} {off n : Nat} {t : List W64} : Decidable (Flat c off n t) :=
  inferInstanceAs (Decidable (_ = true))

/-- The `n` rows `t` of `k` words each are in `c` from the offset `off` on. -/
def Rows (c : Chunk) (off n k : Nat) (t : List (List W64)) : Prop :=
  (Nat.beq t.length n && t.all fun r => Nat.beq r.length k) = true ∧
    Flat c off (n * k) t.flatten

instance {c : Chunk} {off n k : Nat} {t : List (List W64)} : Decidable (Rows c off n k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem big_word {t : List W64} {i : Nat} (h : i < t.length) :
    big t / 2^(64 * i) % 2^64 = (t.getD i 0#64).toNat := by
  induction t generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x l ih =>
    have hx := x.isLt
    cases i with
    | zero =>
      simp only [big, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
    | succ i =>
      rw [List.getD_cons_succ, ← ih (Nat.lt_of_succ_lt_succ h),
        show 64 * (i+1) = 64 + 64 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      simp only [big]
      omega

theorem Flat.word {c : Chunk} {off n : Nat} {t : List W64} (h : Flat c off n t) {i : Nat}
    (hi : i < n) {p : W64} (hp : p.toNat = off + 8 * i) :
    c.get 8 p = t.getD i 0#64 ∧ c.Has 8 p := by
  unfold Flat at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hn, h0⟩, h1⟩, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true hn] at hi
  have h2 := Nat.eq_of_beq_eq_true h2
  refine ⟨?_, by unfold Chunk.Has; omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [← big_word hi, ← h2]
  unfold Chunk.get
  have e : (256 : Nat) = 2^8 := rfl
  rw [BitVec.toNat_ofNat, hp, show off + 8 * i - c.off = off - c.off + 8 * i by omega, e,
    ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  change _ = (c.data >>> (8 * (off - c.off))) % 2^(64 * t.length) / 2^(64 * i) % 2^64
  rw [Nat.shiftRight_eq_div_pow, show 64 * t.length = 64 * i + 64 * (t.length - i) by omega,
    Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (t.length - i) by omega)),
    show 8 * (8 * i) = 64 * i by omega]

/-- The machine reads the entry `i`. -/
theorem Flat.read {c : Chunk} {off n : Nat} {t : List W64} (h : Flat c off n t) {m : Nat}
    (i : BitVec m) {p : W64} (hp : p.toNat = off + 8 * i.toNat) (hi : i.toNat < n) :
    c.get 8 p = get t i := (h.word hi hp).1

theorem Flat.has {c : Chunk} {off n : Nat} {t : List W64} (h : Flat c off n t) {m : Nat}
    (i : BitVec m) {p : W64} (hp : p.toNat = off + 8 * i.toNat) (hi : i.toNat < n) : c.Has 8 p :=
  (h.word hi hp).2

theorem flatten_row {k : Nat} : ∀ {t : List (List W64)},
    (t.all fun r => Nat.beq r.length k) = true →
    t.flatten.length = k * t.length ∧ ∀ {i j : Nat}, i < t.length → j < k →
      t.flatten.getD (k * i + j) 0#64 = (t.getD i []).getD j 0#64
  | [], _ => ⟨rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | r::l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hr := Nat.eq_of_beq_eq_true h.1
    obtain ⟨e, f⟩ := flatten_row h.2
    refine ⟨?_, fun {i j} hi hj => ?_⟩
    · rw [List.flatten_cons, List.length_append, e, hr, List.length_cons, Nat.mul_succ,
        Nat.add_comm]
    · rw [List.flatten_cons]
      cases i with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      | succ i =>
        rw [List.getD_cons_succ, ← f (Nat.lt_of_succ_lt_succ hi) hj, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hr, Nat.mul_succ]; omega),
          ← List.getD_eq_getElem?_getD]
        congr 1
        rw [hr, Nat.mul_succ]; omega

theorem Rows.word {c : Chunk} {off n k : Nat} {t : List (List W64)} (h : Rows c off n k t)
    {i j : Nat} (hi : i < n) (hj : j < k) {p : W64} (hp : p.toNat = off + 8 * (k * i + j)) :
    c.get 8 p = (t.getD i []).getD j 0#64 ∧ c.Has 8 p := by
  have h1 := h.1
  rw [Bool.and_eq_true] at h1
  obtain ⟨-, f⟩ := flatten_row h1.2
  rw [← f (Nat.eq_of_beq_eq_true h1.1 ▸ hi) hj]
  refine h.2.word ?_ hp
  have := Nat.mul_le_mul_left k (show i + 1 ≤ n from hi)
  rw [Nat.mul_succ] at this
  rw [Nat.mul_comm n]
  omega

/-- The machine reads the word `j` of the row `i`. -/
theorem Rows.read {c : Chunk} {off n k : Nat} {t : List (List W64)} (h : Rows c off n k t)
    {m l : Nat} (i : BitVec m) (j : BitVec l) {p : W64}
    (hp : p.toNat = off + 8 * (k * i.toNat + j.toNat))
    (hi : i.toNat < n) (hj : j.toNat < k := by decide) : c.get 8 p = get (get t i) j :=
  (h.word hi hj hp).1

theorem Rows.has {c : Chunk} {off n k : Nat} {t : List (List W64)} (h : Rows c off n k t)
    {m l : Nat} (i : BitVec m) (j : BitVec l) {p : W64}
    (hp : p.toNat = off + 8 * (k * i.toNat + j.toNat))
    (hi : i.toNat < n) (hj : j.toNat < k := by decide) : c.Has 8 p :=
  (h.word hi hj hp).2

/-- An index that the code bounds by a constant. -/
theorem clamp_toNat {w : Nat} (a n : BitVec w) :
    (bif BitVec.ult a n then a else n).toNat = min a.toNat n.toNat := by
  rw [ult_toNat]
  by_cases h : a.toNat < n.toNat
  · rw [decide_eq_true h, Bool.cond_true]; omega
  · rw [decide_eq_false h, Bool.cond_false]; omega

/-- Prove a relation of the numbers of words by `omega`, after the operations of the words are
written as operations of numbers. The bounds are hypotheses on `i.toNat`. -/
macro "word_nat" : tactic => `(tactic| (
  try simp only [toNat_up, clamp_toNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
  first
  | omega
  | (simp only [lo_toNat] at *; omega)))

end AsIf.Machine
