/-!
# Counting the ones of up to 31 words at a time

`count_bytes` and `sum_bytes` of `distance_bits.h` in the patch for SciPy's boolean distances. A byte
of `count_bytes v` holds the number of ones in that byte of `v`. It has room for the ones of 31
words, at most 8 in each. `sum_bytes` then adds the eight bytes. `common_eq` proves that the loop over
blocks of 31 words gives the number of ones in all words. Integers are those of 64 bits in C.
-/

namespace AsIf.Optimizations.ByteCounts

open List

abbrev Word := BitVec 64

def count_bytes (v : Word) : Word :=
  let v := v - ((v >>> 1) &&& 0x5555555555555555#64)
  let v := (v &&& 0x3333333333333333#64) + ((v >>> 2) &&& 0x3333333333333333#64)
  (v + (v >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64

def sum_bytes (v : Word) : Word :=
  let v := (v &&& 0x00ff00ff00ff00ff#64) + ((v >>> 8) &&& 0x00ff00ff00ff00ff#64)
  let v := v + (v >>> 16)
  let v := v + (v >>> 32)
  v &&& 0xffff#64

/-- The number of ones -/
def ones (v : Word) : Nat := (range 64).countP v.toNat.testBit

/-- `count_common`, for the words that both rows have in common -/
def common (ws : List Word) : Nat :=
  if ws = [] then 0
  else (sum_bytes (((ws.take 31).map count_bytes).foldl (· + ·) 0)).toNat + common (ws.drop 31)
termination_by ws.length
decreasing_by
  rename_i h
  have := length_pos_iff.mpr h
  simp only [length_drop]; omega

/-! Numbers as lists of bytes, the lowest first -/

def of : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * of bs

def Bytes (bs : List Nat) : Prop := ∀ b ∈ bs, b < 256

theorem and_split {l m h k : Nat} (hl : l < 256) (hm : m < 256) :
    (l + 256 * h) &&& (m + 256 * k) = (l &&& m) + 256 * (h &&& k) := by
  have low : ((l + 256 * h) &&& (m + 256 * k)) % 2^8 = l &&& m := by
    rw [Nat.and_mod_two_pow]; congr 1 <;> omega
  have high : ((l + 256 * h) &&& (m + 256 * k)) / 2^8 = h &&& k := by
    rw [Nat.and_div_two_pow]; congr 1 <;> omega
  omega

theorem and_of {m : Nat} (hm : m < 256) : ∀ {bs : List Nat}, Bytes bs →
    of bs &&& of (bs.map fun _ => m) = of (bs.map (· &&& m))
  | [], _ => by simp [of]
  | b :: bs, h => by
    have rest := and_of hm (bs := bs) fun c hc => h c (mem_cons_of_mem _ hc)
    simp only [map_cons, of]
    rw [and_split (h b mem_cons_self) hm, rest]

/-- A mask without the bits that come from the next byte -/
theorem and_low {x m k : Nat} (hm : m < 2^k) : x &&& m = x % 2^k &&& m := by
  have a := Nat.and_mod_two_pow (a := x) (b := m) (n := k)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hm), Nat.mod_eq_of_lt hm] at a
  exact a

theorem shift_of {m s : Nat} (hs : s = 1 ∨ s = 2) (hm : m * 2^s < 256) : ∀ {bs : List Nat}, Bytes bs →
    of bs / 2^s &&& of (bs.map fun _ => m) = of (bs.map fun b => b / 2^s &&& m)
  | [], _ => by simp [of]
  | b :: bs, h => by
    have rest := shift_of hs hm (bs := bs) fun c hc => h c (mem_cons_of_mem _ hc)
    have hb := h b mem_cons_self
    simp only [map_cons, of]
    rw [← rest]
    rcases hs with rfl | rfl
    · rw [show (b + 256 * of bs) / 2^1 = (b / 2^1 + 128 * (of bs % 2)) + 256 * (of bs / 2^1) by omega,
        and_split (by omega) (by omega), and_low (k := 7) (by omega), and_low (x := b / 2^1) (k := 7) (by omega)]
      congr 2; omega
    · rw [show (b + 256 * of bs) / 2^2 = (b / 2^2 + 64 * (of bs % 4)) + 256 * (of bs / 2^2) by omega,
        and_split (by omega) (by omega), and_low (k := 6) (by omega), and_low (x := b / 2^2) (k := 6) (by omega)]
      congr 2; omega

theorem add_of (f g : Nat → Nat) : ∀ bs : List Nat,
    of (bs.map f) + of (bs.map g) = of (bs.map fun b => f b + g b)
  | [] => rfl
  | b :: bs => by
    have := add_of f g bs
    simp only [map_cons, of]; omega

theorem sub_of (f : Nat → Nat) : ∀ {bs : List Nat}, (∀ b ∈ bs, f b ≤ b) →
    of (bs.map f) ≤ of bs ∧ of bs - of (bs.map f) = of (bs.map fun b => b - f b)
  | [], _ => ⟨Nat.le_refl _, rfl⟩
  | b :: bs, h => by
    have ⟨le, eq⟩ := sub_of f (bs := bs) fun c hc => h c (mem_cons_of_mem _ hc)
    have hb := h b mem_cons_self
    simp only [map_cons, of]
    constructor <;> omega

theorem of_lt : ∀ {bs : List Nat}, Bytes bs → of bs < 256 ^ bs.length
  | [], _ => by simp [of]
  | b :: bs, h => by
    have rest := of_lt (bs := bs) fun c hc => h c (mem_cons_of_mem _ hc)
    have hb := h b mem_cons_self
    simp only [of, length_cons, Nat.pow_succ]; omega

/-- Two digits of four bits, each at most 4, added to one another -/
theorem nibbles : ∀ {bs : List Nat}, (∀ b ∈ bs, b % 16 ≤ 4 ∧ b / 16 ≤ 4) →
    (of bs + of bs / 16) &&& of (bs.map fun _ => 15) = of (bs.map fun b => b % 16 + b / 16)
  | [], _ => rfl
  | b :: bs, h => by
    have rest := nibbles (bs := bs) fun c hc => h c (mem_cons_of_mem _ hc)
    have hb := h b mem_cons_self
    have next : of bs % 16 ≤ 4 := by
      cases bs with
      | nil => simp [of]
      | cons c cs =>
        have := h c (by simp)
        simp only [of]; omega
    simp only [map_cons, of]
    rw [← rest, show b + 256 * of bs + (b + 256 * of bs) / 16 =
      (b + b / 16 + 16 * (of bs % 16)) + 256 * (of bs + of bs / 16) by omega,
      and_split (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod (n := 4)]
    omega

/-! `count_bytes` -/

def digits (v : Nat) : List Nat := (range 8).map fun k => v / 256^k % 256

theorem of_digits {v : Nat} (h : v < 2^64) : of (digits v) = v := by
  simp only [digits, show range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, map_cons, map_nil, of]
  omega

theorem digits_bytes (v : Nat) : Bytes (digits v) := by
  intro b hb
  obtain ⟨k, -, rfl⟩ := mem_map.mp hb
  exact Nat.mod_lt _ (by decide)

theorem digits_length (v : Nat) : (digits v).length = 8 := by simp [digits]

def pop (b : Nat) : Nat := (range 8).countP b.testBit

def first (b : Nat) : Nat := b - (b / 2^1 &&& 0x55)
def second (b : Nat) : Nat := (b &&& 0x33) + (b / 2^2 &&& 0x33)

theorem table : ∀ b < 256, (b / 2^1 &&& 0x55) ≤ b ∧ first b < 256 ∧
    second (first b) % 16 ≤ 4 ∧ second (first b) / 16 ≤ 4 ∧ second (first b) < 256 ∧
    second (first b) % 16 + second (first b) / 16 = pop b ∧ pop b ≤ 8 := by decide +kernel

private theorem mask (m : Nat) {bs : List Nat} (h : bs.length = 8) :
    of (bs.map fun _ => m) = m * 0x0101010101010101 := by
  match bs, h with
  | [_, _, _, _, _, _, _, _], _ => simp only [map_cons, map_nil, of]; omega

theorem count_bytes_eq (v : Word) : (count_bytes v).toNat = of ((digits v.toNat).map pop) := by
  have hv := of_digits v.isLt
  have bytes := digits_bytes v.toNat
  have len := digits_length v.toNat
  generalize digits v.toNat = bs at *
  have t (b) (hb : b ∈ bs) := table b (bytes b hb)
  have room {cs : List Nat} (hc : Bytes cs) (l : cs.length = 8) : of cs < 2^64 := by
    have := of_lt hc
    rw [l] at this
    exact this
  -- the first step
  obtain ⟨le1, eq1⟩ := sub_of (fun b => b / 2^1 &&& 0x55) (bs := bs) fun b hb => (t b hb).1
  have s1 : ((v >>> 1) &&& 0x5555555555555555#64).toNat =
      of (bs.map fun b => b / 2^1 &&& 0x55) := by
    rw [← shift_of (.inl rfl) (by decide) bytes, mask _ len, hv, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have e1 : (v - ((v >>> 1) &&& 0x5555555555555555#64)).toNat = of (bs.map first) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, s1, ← hv]; exact le1), s1, ← hv, eq1]
    rfl
  have b1 : Bytes (bs.map first) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hc
    exact (t b hb).2.1
  have l1 : (bs.map first).length = 8 := by rw [length_map, len]
  unfold count_bytes
  dsimp only
  generalize v - ((v >>> 1) &&& 0x5555555555555555#64) = w at *
  -- the second step
  have b2 : Bytes ((bs.map first).map second) := by
    intro c hc
    rw [map_map] at hc
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hc
    exact (t b hb).2.2.2.2.1
  have l2 : ((bs.map first).map second).length = 8 := by rw [length_map, l1]
  have e2 : ((w &&& 0x3333333333333333#64) + ((w >>> 2) &&& 0x3333333333333333#64)).toNat =
      of ((bs.map first).map second) := by
    have p : (w &&& 0x3333333333333333#64).toNat = of ((bs.map first).map (· &&& 0x33)) := by
      rw [← and_of (by decide) b1, mask _ l1, BitVec.toNat_and, e1]
      rfl
    have q : ((w >>> 2) &&& 0x3333333333333333#64).toNat =
        of ((bs.map first).map fun b => b / 2^2 &&& 0x33) := by
      rw [← shift_of (.inr rfl) (by decide) b1, mask _ l1, BitVec.toNat_and,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1]
      rfl
    rw [BitVec.toNat_add, p, q, add_of]
    exact Nat.mod_eq_of_lt (room b2 l2)
  generalize (w &&& 0x3333333333333333#64) + ((w >>> 2) &&& 0x3333333333333333#64) = u at *
  -- the third step
  have small : ∀ c ∈ (bs.map first).map second, c % 16 ≤ 4 ∧ c / 16 ≤ 4 := by
    intro c hc
    rw [map_map] at hc
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hc
    exact ⟨(t b hb).2.2.1, (t b hb).2.2.2.1⟩
  have n := nibbles small
  have top : of ((bs.map first).map second) + of ((bs.map first).map second) / 16 < 2^64 := by
    match bs, len, small with
    | [_, _, _, _, _, _, _, _], _, small =>
      simp only [map_cons, map_nil, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
      simp only [map_cons, map_nil, of]
      omega
  rw [mask _ l2] at n
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e2,
    Nat.mod_eq_of_lt top]
  refine n.trans ?_
  rw [map_map, map_map]
  congr 1
  exact map_congr_left fun b hb => (t b hb).2.2.2.2.2.1

/-! `sum_bytes` -/

/-- Four sums of 16 bits, folded twice -/
private theorem folded {p q r t : Nat} (hp : p ≤ 510) (hq : q ≤ 510) (hr : r ≤ 510) (ht : t ≤ 510) :
    let x := (p + 65536 * (q + 65536 * (r + 65536 * t))) % 2^64
    let y := (x + x / 2^16) % 2^64
    (y + y / 2^32) % 2^64 % 2^16 = p + q + r + t := by
  have last : ((p + q) + 65536 * ((q + r) + 65536 * ((r + t) + 65536 * t)) +
      ((r + t) + 65536 * t)) % 2^64 % 2^16 = p + q + r + t := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]; omega
  intro x y
  have hx : x = p + 65536 * (q + 65536 * (r + 65536 * t)) := Nat.mod_eq_of_lt (by omega)
  have sx : x / 2^16 = q + 65536 * (r + 65536 * t) := by rw [hx]; omega
  have hy : y = (p + q) + 65536 * ((q + r) + 65536 * ((r + t) + 65536 * t)) := by
    show (x + x / 2^16) % 2^64 = _
    rw [sx, hx, Nat.mod_eq_of_lt (by omega)]; omega
  have sy : y / 2^32 = (r + t) + 65536 * t := by rw [hy]; omega
  rw [sy, hy]; exact last

theorem sum_bytes_eq {v : Word} {bs : List Nat} (len : bs.length = 8) (h : Bytes bs)
    (e : v.toNat = of bs) : (sum_bytes v).toNat = bs.sum := by
  match bs, len with
  | [a, b, c, d, i, j, k, l], _ =>
    simp only [Bytes, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    have full {x : Nat} (hx : x < 256) : x &&& 255 = x := by
      rw [Nat.and_two_pow_sub_one_eq_mod (n := 8)]; omega
    have even : v.toNat &&& 0x00ff00ff00ff00ff = of [a, 0, c, 0, i, 0, k, 0] := by
      rw [e, show 0x00ff00ff00ff00ff = of [255, 0, 255, 0, 255, 0, 255, 0] from rfl]
      simp only [of]
      repeat rw [and_split (by omega) (by omega)]
      simp only [Nat.and_zero, full h.1, full h.2.2.1, full h.2.2.2.2.1, full h.2.2.2.2.2.2.1]
    have odd : v.toNat / 2^8 &&& 0x00ff00ff00ff00ff = of [b, 0, d, 0, j, 0, l, 0] := by
      rw [e, show of [a, b, c, d, i, j, k, l] / 2^8 = of [b, c, d, i, j, k, l, 0] by
          simp only [of]; omega,
        show 0x00ff00ff00ff00ff = of [255, 0, 255, 0, 255, 0, 255, 0] from rfl]
      simp only [of]
      repeat rw [and_split (by omega) (by omega)]
      simp only [Nat.and_zero, full h.2.1, full h.2.2.2.1, full h.2.2.2.2.2.1, full h.2.2.2.2.2.2.2]
    unfold sum_bytes
    dsimp only
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [show (0x00ff00ff00ff00ff : Nat) % 2^64 = 0x00ff00ff00ff00ff by decide, even, odd,
      show (0xffff : Nat) % 2^64 = 2^16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show of [a, 0, c, 0, i, 0, k, 0] + of [b, 0, d, 0, j, 0, l, 0] =
        (a + b) + 65536 * ((c + d) + 65536 * ((i + j) + 65536 * (k + l))) by simp only [of]; omega]
    refine (folded (by omega) (by omega) (by omega) (by omega)).trans ?_
    simp only [sum_cons, sum_nil]
    omega

/-! The sum over a block -/

theorem sum_zipWith : ∀ {as bs : List Nat}, as.length = bs.length →
    (zipWith (· + ·) as bs).sum = as.sum + bs.sum ∧ of (zipWith (· + ·) as bs) = of as + of bs
  | [], [], _ => ⟨rfl, rfl⟩
  | a :: as, b :: bs, h => by
    obtain ⟨s, o⟩ := sum_zipWith (as := as) (bs := bs) (by simpa using h)
    simp only [zipWith_cons_cons, sum_cons, of]
    constructor <;> omega

theorem zip_le {m k : Nat} : ∀ {as bs : List Nat}, (∀ a ∈ as, a ≤ m) → (∀ b ∈ bs, b ≤ k) →
    ∀ c ∈ zipWith (· + ·) as bs, c ≤ m + k
  | [], _, _, _, c, hc => by simp at hc
  | _ :: _, [], _, _, c, hc => by simp at hc
  | a :: as, b :: bs, ha, hb, c, hc => by
    rw [zipWith_cons_cons, mem_cons] at hc
    rcases hc with rfl | hc
    · exact Nat.add_le_add (ha a mem_cons_self) (hb b mem_cons_self)
    · exact zip_le (fun x h => ha x (mem_cons_of_mem _ h)) (fun x h => hb x (mem_cons_of_mem _ h)) c hc

theorem ones_eq (v : Word) : ((digits v.toNat).map pop).sum = ones v := by
  unfold ones digits
  rw [show range 64 = (range 8).flatMap fun k => (range 8).map (8 * k + ·) by decide,
    countP_flatMap, map_map]
  congr 1
  apply map_congr_left
  intro k _
  simp only [Function.comp, pop, countP_map]
  apply countP_congr
  intro i hi
  have hi := mem_range.mp hi
  rw [show 256^k = 2^(8*k) by rw [Nat.pow_mul], show (256 : Nat) = 2^8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hi, Nat.add_comm]

theorem fold {ws : List Word} : ∀ {acc : Word} {as : List Nat} {n : Nat}, as.length = 8 →
    (∀ a ∈ as, a ≤ 8 * n) → acc.toNat = of as → n + ws.length ≤ 31 →
    ∃ bs, bs.length = 8 ∧ Bytes bs ∧ ((ws.map count_bytes).foldl (· + ·) acc).toNat = of bs ∧
      bs.sum = as.sum + (ws.map ones).sum := by
  induction ws with
  | nil =>
    intro acc as n len le e h
    refine ⟨as, len, fun a ha => ?_, e, by simp⟩
    have := le a ha
    simp only [length_nil] at h
    omega
  | cons w ws ih =>
    intro acc as n len le e h
    simp only [length_cons] at h
    have l : ((digits w.toNat).map pop).length = 8 := by rw [length_map, digits_length]
    obtain ⟨s, o⟩ := sum_zipWith (as := as) (bs := (digits w.toNat).map pop) (by rw [len, l])
    have bound : ∀ a ∈ zipWith (· + ·) as ((digits w.toNat).map pop), a ≤ 8 * (n + 1) := by
      intro a ha
      have eight : ∀ q ∈ (digits w.toNat).map pop, q ≤ 8 := by
        intro q hq
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hq
        exact (table b (digits_bytes _ b hb)).2.2.2.2.2.2
      exact zip_le le eight a ha
    have l' : (zipWith (· + ·) as ((digits w.toNat).map pop)).length = 8 := by
      rw [length_zipWith, len, l]; rfl
    have e' : (acc + count_bytes w).toNat = of (zipWith (· + ·) as ((digits w.toNat).map pop)) := by
      rw [BitVec.toNat_add, e, count_bytes_eq, ← o]
      apply Nat.mod_eq_of_lt
      have := of_lt (bs := zipWith (· + ·) as ((digits w.toNat).map pop)) fun a ha => by
        have := bound a ha; omega
      rw [l'] at this
      exact this
    obtain ⟨bs, h1, h2, h3, h4⟩ := ih l' bound e' (by omega)
    refine ⟨bs, h1, h2, h3, ?_⟩
    rw [h4, s, ones_eq, map_cons, sum_cons, Nat.add_assoc]

theorem block {ws : List Word} (h : ws.length ≤ 31) :
    (sum_bytes ((ws.map count_bytes).foldl (· + ·) 0)).toNat = (ws.map ones).sum := by
  obtain ⟨bs, len, bytes, e, s⟩ := fold (ws := ws) (acc := 0) (as := replicate 8 0) (n := 0) rfl
    (by simp) (by decide) (by omega)
  rw [sum_bytes_eq len bytes e, s]
  simp

/-- The loop over blocks counts the ones of all words. -/
theorem common_eq (ws : List Word) : common ws = (ws.map ones).sum := by
  rw [common]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h
    have := length_pos_iff.mpr h
    rw [block (by simp only [length_take]; omega), common_eq (ws.drop 31), ← sum_append, ← map_append,
      take_append_drop]
termination_by ws.length
decreasing_by simp only [length_drop]; omega

/-- 32 words are too many: a byte then has to hold 256. -/
theorem too_long :
    (sum_bytes (((replicate 32 (-1#64)).map count_bytes).foldl (· + ·) 0)).toNat ≠
      ((replicate 32 (-1#64)).map ones).sum := by decide +kernel

end AsIf.Optimizations.ByteCounts
