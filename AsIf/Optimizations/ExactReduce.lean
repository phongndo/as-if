import AsIf.Float.IEEE754

/-!
Floating-point reductions whose terms are integers. While every partial sum
stays within `2 * n = 2^p` in magnitude, no addition rounds, so the serial
result is the integer sum and its order is irrelevant. Rounding is to nearest,
ties to even. `Holds` says that a word is an integer in a format. The sign of a
zero term is free. The accumulator is never negative zero.
-/

namespace AsIf.Optimizations.ExactReduce
open Grid Format Fused IEEE754

/-- The integers up to `2^p` are finite in `f`. -/
def Fits (f : Format) : Prop := 2 * f.n * 2 ^ f.q ≤ value f.n f.last

theorem fits32 : Fits binary32 := by unfold Fits; decide

set_option exponentiation.threshold 2048 in
theorem fits64 : Fits binary64 := by unfold Fits; decide

/-- Word `b` is the integer `k`. Negative zero also holds zero. -/
def Holds (f : Format) (b : Nat) (k : Int) : Prop :=
  ∃ z, Fused.read f b = .finite (k * ↑(2 ^ f.q : Nat)) z

/-- Conversion of an integer, with zero positive. -/
def ofInt (f : Format) (k : Int) : Nat :=
  writeMode f .rn 0 (.finite (k * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat)) false)

private theorem pow_pos (q : Nat) : 0 < 2 ^ q := Nat.pow_pos (by decide)

/-- Every multiple of a grid step with at most `p` significant bits is a
grid point. -/
theorem grid {n : Nat} (hn : 0 < n) (e k : Nat) (hk : k ≤ 2 * n) :
    ∃ i, value n i = k * 2 ^ e := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · refine ⟨n * (e + 1) + n, ?_⟩
    rw [(Dyadic.encoding hn (by omega) (Or.inr (Nat.le_refl n))).1, Nat.pow_succ,
      Nat.mul_comm (2 ^ e), ← Nat.mul_assoc, Nat.mul_comm n]
  induction e generalizing k with
  | zero => exact ⟨n * 0 + k, (Dyadic.encoding hn hk (Or.inl rfl)).1⟩
  | succ e ih =>
    by_cases h : n ≤ k
    · exact ⟨n * (e + 1) + k, (Dyadic.encoding hn hk (Or.inr h)).1⟩
    · obtain ⟨i, hi⟩ := ih (2 * k) (by omega) (by omega)
      exact ⟨i, by rw [hi, Nat.pow_succ, Nat.mul_comm 2 k, Nat.mul_assoc, Nat.mul_comm 2]⟩

private theorem word {f : Format} (hf : Fits f) {k : Nat} (hk : k ≤ 2 * f.n) :
    ∃ i, i < f.inf ∧ value f.n i = k * 2 ^ f.q ∧
      round f (2 ^ f.q) (k * 2 ^ f.q * 2 ^ f.q) = i := by
  obtain ⟨i, hi⟩ := grid f.nt f.q k hk
  have hv : value f.n i ≤ value f.n f.last :=
    hi ▸ Nat.le_trans (Nat.mul_le_mul_right _ hk) hf
  have hl : i ≤ f.last := Nat.le_of_not_gt fun h =>
    Nat.not_lt_of_le hv (increasing f.nt h)
  have lt : i < f.inf := Nat.lt_of_le_of_lt hl (Nat.sub_lt f.pos (by decide))
  refine ⟨i, lt, hi, ?_⟩
  rw [← hi, Nat.mul_comm]
  exact round_exact f (pow_pos _) (Nat.le_of_lt lt)

private theorem scaled_neg (k : Int) (q : Nat) :
    (k * ↑(2 ^ q : Nat) < 0 ↔ k < 0) ∧ (k * ↑(2 ^ q : Nat) = 0 ↔ k = 0) := by
  have h : (0 : Int) < ↑(2 ^ q : Nat) := Int.natCast_pos.mpr (pow_pos q)
  constructor
  · constructor
    · intro hk
      exact Int.lt_of_not_ge fun ge => Int.not_lt.mpr (Int.mul_nonneg ge (Int.le_of_lt h)) hk
    · exact fun hk => Int.mul_neg_of_neg_of_pos hk h
  · rw [Int.mul_eq_zero]
    omega

private theorem negative_scaled (k : Int) (z : Bool) (q : Nat) :
    negative (k * ↑(2 ^ q : Nat)) z = negative k z := by
  simp only [negative, (scaled_neg k q).1, (scaled_neg k q).2]

private theorem natAbs_scaled (k : Int) (q : Nat) :
    (k * ↑(2 ^ q : Nat)).natAbs = k.natAbs * 2 ^ q := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]

/-- An exact integer result is written without rounding. Only a zero
result depends on the sign flag. -/
theorem write {f : Format} (hf : Fits f) (nan : Nat) {k : Int} (hk : k.natAbs ≤ 2 * f.n)
    (z : Bool) :
    Holds f (writeMode f .rn nan (.finite (k * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat)) z)) k ∧
      (negative k z = negative k false →
        writeMode f .rn nan (.finite (k * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat)) z) =
          ofInt f k) := by
  obtain ⟨i, lt, hv, hr⟩ := word hf hk
  have hs := Nat.lt_trans lt f.room
  have out (nan : Nat) (z : Bool) :
      writeMode f .rn nan (.finite (k * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat)) z) =
        f.pack (negative k z) i := by
    simp only [writeMode, roundMag, negative_scaled, natAbs_scaled, hr]
  constructor
  · refine ⟨negative k z, ?_⟩
    rw [out, read_pack _ hs]
    simp only [Nat.not_lt.mpr (Nat.le_of_lt lt), Nat.ne_of_lt lt, ↓reduceIte, hv]
    congr 1
    rw [Int.natCast_mul]
    rcases Int.lt_trichotomy k 0 with h | h | h
    · have : negative k z = true := by simp [negative, h]
      rw [this, ite_eq_left rfl, ← Int.neg_mul]
      congr 1
      omega
    · subst h
      simp
    · have : negative k z = false := by simp [negative]; omega
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega
  · intro h
    rw [out, ofInt, out, h]

theorem ofInt_holds {f : Format} (hf : Fits f) {k : Int} (hk : k.natAbs ≤ 2 * f.n) :
    Holds f (ofInt f k) k := (write hf 0 hk false).1

private theorem read_ofInt {f : Format} (hf : Fits f) {k : Int} (hk : k.natAbs ≤ 2 * f.n) :
    ∃ z, Fused.read f (ofInt f k) = .finite (k * ↑(2 ^ f.q : Nat)) z ∧
      (k = 0 → z = false) := by
  obtain ⟨z, hz⟩ := ofInt_holds hf hk
  refine ⟨z, hz, ?_⟩
  rintro rfl
  obtain ⟨i, lt, hv, hr⟩ := word hf (k := 0) (Nat.zero_le _)
  have hw : ofInt f 0 = i := by
    simp only [Nat.zero_mul] at hr
    simp [ofInt, writeMode, roundMag, negative, Format.pack, hr]
  have hd : ¬ f.sign ≤ i := Nat.not_le.mpr (Nat.lt_trans lt f.room)
  rw [hw, Fused.read] at hz
  simp only [Nat.mod_eq_of_lt (Nat.lt_trans lt f.room), Nat.not_lt.mpr (Nat.le_of_lt lt),
    Nat.ne_of_lt lt, ↓reduceIte, Exact.finite.injEq] at hz
  simpa [hd] using hz.2.symm

/-- One addition. The accumulator is an integer word with a positive zero,
the term any integer word. -/
theorem step {f : Format} (hf : Fits f) (nan : Nat) {t : Nat} {k x : Int}
    (ht : Holds f t x) (hk : k.natAbs ≤ 2 * f.n) (hs : (k + x).natAbs ≤ 2 * f.n) :
    fadd f .rn nan (ofInt f k) t = ofInt f (k + x) := by
  obtain ⟨z, hz, zero⟩ := read_ofInt hf hk
  obtain ⟨y, hy⟩ := ht
  rw [fadd, hz, hy]
  simp only [addExact, Exact.scale, reduceCtorEq, ↓reduceIte, negative_scaled, ← Int.add_mul]
  apply (write hf nan hs _).2
  simp only [negative]
  by_cases h0 : k + x = 0
  · rcases Int.lt_trichotomy k 0 with h | h | h
    · have : ¬ x < 0 := by omega
      have : x ≠ 0 := by omega
      simp [*]
    · simp [h, zero h]
    · have : ¬ k < 0 := by omega
      have : k ≠ 0 := by omega
      simp [*]
  · simp [h0]

/-- Exact products of integer words. -/
theorem mul {f : Format} (hf : Fits f) (nan : Nat) {a b : Nat} {x y : Int}
    (ha : Holds f a x) (hb : Holds f b y) (h : (x * y).natAbs ≤ 2 * f.n) :
    Holds f (fmul f .rn nan a b) (x * y) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  rw [fmul, hz, hw]
  simp only [Exact.mul]
  rw [show x * ↑(2 ^ f.q : Nat) * (y * ↑(2 ^ f.q : Nat)) =
    x * y * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat) by
      simp only [Int.mul_assoc, Int.mul_left_comm]]
  exact (write hf nan h _).1

/-- Exact sums of integer words, such as a difference of two pixels. -/
theorem add {f : Format} (hf : Fits f) (nan : Nat) {a b : Nat} {x y : Int}
    (ha : Holds f a x) (hb : Holds f b y) (h : (x + y).natAbs ≤ 2 * f.n) :
    Holds f (fadd f .rn nan a b) (x + y) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  rw [fadd, hz, hw]
  simp only [addExact, Exact.scale, ← Int.add_mul]
  exact (write hf nan h _).1

/-- A fused update. The product by itself need not be representable. -/
theorem fused {f : Format} (hf : Fits f) (nan : Nat) {a b : Nat} {k x y : Int}
    (ha : Holds f a x) (hb : Holds f b y) (hk : k.natAbs ≤ 2 * f.n)
    (hs : (k + x * y).natAbs ≤ 2 * f.n) :
    IEEE754.fma f .rn nan a b (ofInt f k) = ofInt f (k + x * y) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  obtain ⟨u, hu, zero⟩ := read_ofInt hf hk
  rw [IEEE754.fma]
  simp only [Bool.false_eq_true, ↓reduceIte, hz, hw, hu, Exact.mul, Exact.scale, addExact,
    reduceCtorEq]
  rw [show x * ↑(2 ^ f.q : Nat) * (y * ↑(2 ^ f.q : Nat)) + k * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat) =
    (k + x * y) * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat) by
      simp only [Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.add_comm]]
  apply (write hf nan hs _).2
  simp only [negative_scaled]
  by_cases h0 : k + x * y = 0
  · rcases Int.lt_trichotomy k 0 with h | h | h
    · have hp : 0 < x * y := by omega
      have hq : 0 < x * ↑(2 ^ f.q : Nat) * (y * ↑(2 ^ f.q : Nat)) := by
        rw [show x * ↑(2 ^ f.q : Nat) * (y * ↑(2 ^ f.q : Nat)) =
          x * y * ↑(2 ^ f.q : Nat) * ↑(2 ^ f.q : Nat) by
            simp only [Int.mul_assoc, Int.mul_left_comm]]
        have := Int.natCast_pos.mpr (pow_pos f.q)
        exact Int.mul_pos (Int.mul_pos hp this) this
      simp only [negative, h0, Int.not_lt.mpr (Int.le_of_lt hq), Int.ne_of_gt hq]
      simp
    · simp [h, zero h, negative]
    · have : negative k u = false := by
        simp [negative]
        omega
      rw [this, h0]
      simp [negative]
  · simp [negative, h0]

/-- The loop as written: one addition per term, left to right. -/
def serial (f : Format) (nan s : Nat) (ts : List Nat) : Nat :=
  ts.foldl (fadd f .rn nan) s

/-- Words and the integers they hold, in the same order. -/
inductive Terms (f : Format) : List Nat → List Int → Prop
  | nil : Terms f [] []
  | cons {t x ts xs} : Holds f t x → Terms f ts xs → Terms f (t :: ts) (x :: xs)

/-- Every partial sum from `k` is an integer of the format. -/
def Within (f : Format) : Int → List Int → Prop
  | k, [] => k.natAbs ≤ 2 * f.n
  | k, x :: xs => k.natAbs ≤ 2 * f.n ∧ Within f (k + x) xs

theorem Within.start {f : Format} {k : Int} {xs : List Int} (h : Within f k xs) :
    k.natAbs ≤ 2 * f.n := by
  cases xs with
  | nil => exact h
  | cons => exact h.1

/-- The serial loop returns the converted integer sum. -/
theorem exact {f : Format} (hf : Fits f) (nan : Nat) {ts : List Nat} {xs : List Int}
    (h : Terms f ts xs) {k : Int} (hw : Within f k xs) :
    serial f nan (ofInt f k) ts = ofInt f (k + xs.sum) := by
  induction h generalizing k with
  | nil => simp [serial]
  | cons ht _ ih =>
    rw [serial, List.foldl_cons, step hf nan ht hw.1 hw.2.start]
    have := ih hw.2
    rw [serial] at this
    rw [this, List.sum_cons, Int.add_assoc]

/-- The test before a chunk: `|S| + K * M ≤ 2^p` with `|t| ≤ M`. -/
theorem before {f : Format} {M : Nat} {xs : List Int} (hx : ∀ x ∈ xs, x.natAbs ≤ M)
    {k : Int} {K : Nat} (len : xs.length ≤ K) (h : k.natAbs + K * M ≤ 2 * f.n) :
    Within f k xs := by
  induction xs generalizing k K with
  | nil => exact Nat.le_trans (Nat.le_add_right ..) h
  | cons x xs ih =>
    refine ⟨Nat.le_trans (Nat.le_add_right ..) h, ?_⟩
    obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by simp at len; omega⟩
    apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (K := K) (by simpa using len)
    have := hx x (List.mem_cons_self ..)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem sum_nonneg {xs : List Int} (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := hx x (List.mem_cons_self ..)
    have := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons]
    omega

/-- The test after a chunk: no term is negative and `S + chunk ≤ 2^p`. The
start may be negative, because the partial sums lie between it and the total. -/
theorem after {f : Format} {xs : List Int} (hx : ∀ x ∈ xs, 0 ≤ x) {k : Int}
    (hk : -(2 * f.n : Int) ≤ k)
    (h : k + xs.sum ≤ 2 * f.n) : Within f k xs := by
  induction xs generalizing k with
  | nil =>
    simp only [List.sum_nil] at h
    show k.natAbs ≤ 2 * f.n
    omega
  | cons x xs ih =>
    have h0 := hx x (List.mem_cons_self ..)
    have hs := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have := sum_nonneg hs
    rw [List.sum_cons] at h
    exact ⟨by omega, ih hs (by omega) (by omega)⟩

/-- Refusing a chunk resumes the original loop at the converted total. -/
theorem resume {f : Format} (hf : Fits f) (nan : Nat) {ts : List Nat} {xs : List Int}
    (h : Terms f ts xs) {k : Int} (hw : Within f k xs) (rest : List Nat) :
    serial f nan (ofInt f k) (ts ++ rest) = serial f nan (ofInt f (k + xs.sum)) rest := by
  have := exact hf nan h hw
  rw [serial] at this
  rw [serial, List.foldl_append, this, serial]

/-- Admitted integers may be added in any order. -/
theorem order {f : Format} (hf : Fits f) (nan : Nat) {ts : List Nat} {xs ys : List Int}
    (h : Terms f ts xs) {k : Int} (hw : Within f k xs) (perm : ys.Perm xs) :
    serial f nan (ofInt f k) ts = ofInt f (k + ys.sum) := by
  have eq : ys.sum = xs.sum := by
    clear h hw
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  rw [exact hf nan h hw, eq]

/-- A two's complement accumulator that wraps between steps still ends at
the sum, if the sum itself fits. -/
theorem lanes {w : Nat} (xs : List Int) (lo : -(2 ^ w : Int) ≤ xs.sum) (hi : xs.sum < 2 ^ w) :
    (xs.foldl (fun a x => a + BitVec.ofInt (w + 1) x) 0).toInt = xs.sum := by
  have fold (a : Int) : xs.foldl (fun a x => a + BitVec.ofInt (w + 1) x) (BitVec.ofInt (w + 1) a) =
      BitVec.ofInt (w + 1) (a + xs.sum) := by
    clear lo hi
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ← BitVec.ofInt_add, ih, List.sum_cons, Int.add_assoc]
  have h := fold 0
  rw [Int.zero_add] at h
  rw [show (0 : BitVec (w + 1)) = BitVec.ofInt (w + 1) 0 by simp, h, BitVec.toInt_ofInt]
  have two : ((2 ^ (w + 1) : Nat) : Int) = 2 * 2 ^ w := by
    rw [Nat.pow_succ, Int.natCast_mul, Int.natCast_pow]
    exact Int.mul_comm ..
  apply Int.bmod_eq_of_le <;> rw [two] <;> omega

/-- The total that the test after a chunk reads. It is the true total only if
the chunk cannot leave the lane, so its length `K` must satisfy
`2^p + K * M < 2^w`. -/
theorem total {w B K M : Nat} {k : Int} {xs : List Int} (hx : ∀ x ∈ xs, x.natAbs ≤ M)
    (hk : k.natAbs ≤ B) (len : xs.length ≤ K) (h : B + K * M < 2 ^ w) :
    (BitVec.ofInt (w + 1) k +
      xs.foldl (fun a x => a + BitVec.ofInt (w + 1) x) 0).toInt = k + xs.sum := by
  have size : xs.sum.natAbs ≤ K * M := by
    clear h
    induction xs generalizing K with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by simp at len; omega⟩
      have := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (K := K) (by simpa using len)
      have := hx x (List.mem_cons_self ..)
      rw [List.sum_cons, Nat.add_mul, Nat.one_mul]
      omega
  have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := Int.natCast_pow 2 w
  have h' : ((B + K * M : Nat) : Int) < 2 ^ w := cast ▸ Int.ofNat_lt.mpr h
  have part := lanes (w := w) xs (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := xs.foldl _ 0), part, ← BitVec.ofInt_add, BitVec.toInt_ofInt]
  have two : ((2 ^ (w + 1) : Nat) : Int) = 2 * 2 ^ w := by
    rw [Nat.pow_succ, Int.natCast_mul, Int.natCast_pow]
    exact Int.mul_comm ..
  apply Int.bmod_eq_of_le <;> rw [two] <;> omega

namespace Witness

/-- Without that limit the test reads nonsense: 4096 terms of 2^52 wrap to 0
in 64 bits, which is within the bound of binary64. -/
theorem wraps : BitVec.ofInt 64 (4096 * 2^52) = 0 := by decide +kernel

/-- One past the bound fails: 2048 + 1 + 1 stays at 2048 in binary16,
where the integer sum is 2050. -/
theorem sharp : serial binary16 0 (ofInt binary16 2048) [ofInt binary16 1, ofInt binary16 1] =
      ofInt binary16 2048 ∧ ofInt binary16 2048 ≠ ofInt binary16 2050 := by decide +kernel

/-- A one-sided upper bound misses the same failure on negative inputs. -/
theorem negative_limit :
    serial binary16 0 (ofInt binary16 (-2048)) [ofInt binary16 (-1), ofInt binary16 (-1)] =
      ofInt binary16 (-2048) ∧ ofInt binary16 (-2048) ≠ ofInt binary16 (-2050) := by
  decide +kernel

/-- Zero must start positive. From negative zero the loop can keep it. -/
theorem negative_start : serial binary16 0 0x8000 [0x8000] = 0x8000 ∧
    ofInt binary16 0 = 0 := by decide +kernel

end Witness
end AsIf.Optimizations.ExactReduce
