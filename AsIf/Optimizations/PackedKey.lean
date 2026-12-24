import AsIf.Float.Ordered
import AsIf.Optimizations.SortChain

/-!
Sort keys as plain words. A float becomes one word whose unsigned order is the
order of cuDF: -0 equals +0, every NaN is equal and above infinity. Descending is
the complement of the word. 0 and the largest word stay free for a null, first or
last. Words side by side in a wider word sort like the tuple of them. So one
stable sort for each wide word, the last first, is the stable sort by all keys.
Used by the kernels in `benchmarks/cudf_sorts`.

Scope: `floatKey`, `intKey` and `beside` are written as the C of the kernels, for
every width. That cuDF orders floats and nulls as `floatLe` and `cellLe` say is in
`NullableKey`, from the text of its comparator. Not covered: the C++ around them and
the radix sort of CUB.
-/

namespace AsIf.Optimizations.PackedKey

open List SortChain

variable {α : Type _}

/-! Several keys in one word. -/

def byWord (k : α → Nat) (a b : α) : Bool := decide (k a ≤ k b)

theorem lex_assoc (a b c : α → α → Bool) : lex (lex a b) c = lex a (lex b c) := by
  funext x y
  simp only [SortChain.lex]
  cases a x y <;> cases a y x <;> cases b x y <;> cases b y x <;> cases c x y <;> rfl

theorem lexAll_append (l r : List (α → α → Bool)) :
    lexAll (l ++ r) = lex (lexAll l) (lexAll r) := by
  induction l with
  | nil => funext x y; simp [lexAll, SortChain.lex]
  | cons a l ih => rw [cons_append, lexAll, lexAll, ih, lex_assoc]

/-- Keys may be compared in groups. -/
theorem lexAll_flatten (gs : List (List (α → α → Bool))) :
    lexAll (gs.map lexAll) = lexAll gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [map_cons, lexAll, ih, flatten_cons, lexAll_append]

/-- Words of `w` bits side by side, the first on top. -/
def pack (w : Nat) : List (α → Nat) → α → Nat
  | [], _ => 0
  | k :: ks, a => k a * 2^(w * ks.length) + pack w ks a

theorem pack_lt {w : Nat} {ks : List (α → Nat)} (h : ∀ k ∈ ks, ∀ a, k a < 2^w) (a : α) :
    pack w ks a < 2^(w * ks.length) := by
  induction ks with
  | nil => simp [pack]
  | cons k ks ih =>
    have low := ih fun k m => h k (mem_cons_of_mem _ m)
    have top := Nat.mul_le_mul_right (2^(w * ks.length)) (h k (by simp) a)
    rw [Nat.succ_mul, ← Nat.pow_add] at top
    rw [pack, length_cons, Nat.mul_succ, Nat.add_comm (w * ks.length)]
    omega

theorem side_by_side {m a b c d : Nat} (hb : b < m) (hd : d < m) :
    a * m + b ≤ c * m + d ↔ a < c ∨ a = c ∧ b ≤ d := by
  rcases Nat.lt_trichotomy a c with h | h | h
  · have := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at this
    omega
  · subst h; omega
  · have := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at this
    omega

/-- The order of a packed word is the order of the tuple. -/
theorem pack_order {w : Nat} {ks : List (α → Nat)} (h : ∀ k ∈ ks, ∀ a, k a < 2^w) :
    byWord (pack w ks) = lexAll (ks.map byWord) := by
  induction ks with
  | nil => funext a b; simp [byWord, pack, lexAll]
  | cons k ks ih =>
    have hs : ∀ k ∈ ks, ∀ a, k a < 2^w := fun k m => h k (mem_cons_of_mem _ m)
    rw [map_cons, lexAll, ← ih hs]
    funext a b
    rw [Bool.eq_iff_iff]
    simp only [byWord, pack, SortChain.lex, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, side_by_side (pack_lt hs a) (pack_lt hs b)]
    omega

/-- One stable sort for each packed word, the last word first, is the stable sort by all keys.
A group has its own width, so a 64-bit key can stand alone beside pairs of 32 bits. -/
theorem packed_chain (gs : List (Nat × List (α → Nat)))
    (h : ∀ g ∈ gs, ∀ k ∈ g.2, ∀ a, k a < 2^g.1) {l : List α} (nd : l.Nodup) :
    gs.foldr (fun g s => s.mergeSort (byWord (pack g.1 g.2))) l
      = l.mergeSort (lexAll ((gs.flatMap (·.2)).map byWord)) := by
  have chain := chain_eq_lexsort (gs.map fun g => byWord (pack g.1 g.2))
    (by simp only [mem_map]; rintro _ ⟨g, _, rfl⟩; exact preorder_key _) nd
  rw [foldr_map] at chain
  rw [chain, map_congr_left fun g m => pack_order (h g m), map_flatMap, flatMap_def,
    ← lexAll_flatten, map_map]
  rfl

/-- The key on top must be the first one. -/
theorem wrong_side_differs :
    let k1 : Nat → Nat := fun i => [1, 0].getD i 0
    let k2 : Nat → Nat := fun i => [0, 1].getD i 0
    (range 2).mergeSort (byWord (pack 1 [k2, k1]))
      ≠ (range 2).mergeSort (lexAll [byWord k1, byWord k2]) := by
  simp [range_succ, lexAll, SortChain.lex, byWord, pack]

/-! The words, as in the kernels. `n` is the number of bits below the sign. -/

variable {n w : Nat}

def sign (n : Nat) : BitVec (n+1) := BitVec.twoPow (n+1) n

/-- `key` in the kernels. -/
def floatKey (inf b : BitVec (n+1)) : BitVec (n+1) :=
  let a := b &&& ~~~sign n
  if a = 0 then sign n
  else if inf < a then ~~~1
  else if b &&& sign n ≠ 0 then ~~~b else b ||| sign n

/-- `ikeys` in the kernels, ascending. -/
def intKey (b : BitVec (n+1)) : BitVec (n+1) := b ^^^ sign n

/-- `pack` in the kernels, there with `w = 32`. -/
def beside (hi lo : BitVec w) : BitVec (w+w) := hi.setWidth (w+w) <<< w ||| lo.setWidth (w+w)

theorem sign_toNat : (sign n).toNat = 2^n := by
  rw [sign, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]

theorem beside_toNat (hi lo : BitVec w) : (beside hi lo).toNat = hi.toNat * 2^w + lo.toNat := by
  have big : 2^w ≤ 2^(w+w) := Nat.pow_le_pow_right (by decide) (by omega)
  have top := Nat.mul_lt_mul_of_pos_right hi.isLt (Nat.two_pow_pos w)
  rw [← Nat.pow_add] at top
  rw [beside, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt big), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt big),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt top, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt]

theorem low_toNat (b : BitVec (n+1)) : (b &&& ~~~sign n).toNat = b.toNat % 2^n := by
  rw [BitVec.toNat_and, BitVec.toNat_not, sign_toNat, Nat.pow_succ,
    show 2^n * 2 - 1 - 2^n = 2^n - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]

theorem high_iff (b : BitVec (n+1)) : b &&& sign n ≠ 0 ↔ 2^n ≤ b.toNat := by
  have bit : b.getLsbD n = decide (2^n ≤ b.toNat) := BitVec.getLsbD_last b
  have pos := Nat.two_pow_pos n
  rw [sign, BitVec.and_twoPow, bit]
  by_cases h : 2^n ≤ b.toNat
  · simp only [h, decide_true, ↓reduceIte, ne_eq, iff_true]
    intro z
    have := congrArg BitVec.toNat z
    rw [← sign, sign_toNat] at this
    simp at this
  · simp [h]

theorem or_toNat {b : BitVec (n+1)} (h : b.toNat < 2^n) :
    (b ||| sign n).toNat = 2^n + b.toNat := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [BitVec.toNat_or, sign_toNat, Nat.or_comm, this]

/-- The complement turns the order round, so it is the key for descending. Ties stay ties. -/
theorem not_le (x y : BitVec w) : (~~~x).toNat ≤ (~~~y).toNat ↔ y.toNat ≤ x.toNat := by
  have := x.isLt; have := y.isLt
  rw [BitVec.toNat_not, BitVec.toNat_not]
  omega

/-- The word of a signed integer sorts as its value. No word is free here. -/
theorem intKey_le (x y : BitVec (n+1)) :
    (intKey x).toNat ≤ (intKey y).toNat ↔ x.toInt ≤ y.toInt := by
  have word (b : BitVec (n+1)) : ((intKey b).toNat : Int) = b.toInt + 2^n := by
    have low := Nat.xor_mod_two_pow (a := b.toNat) (b := 2^n) (n := n)
    have high := Nat.xor_div_two_pow (a := b.toNat) (b := 2^n) (n := n)
    have hb := b.isLt
    have pos := Nat.two_pow_pos n
    have split := Nat.div_add_mod (b.toNat ^^^ 2^n) (2^n)
    have cast : ((2^n : Nat) : Int) = 2^n := by simp
    rw [Nat.pow_succ] at hb
    rw [Nat.mod_self, Nat.xor_zero] at low
    rw [Nat.div_self pos] at high
    have bound : (b.toNat ^^^ 2^n) < 2 * 2^n := by
      have := Nat.xor_lt_two_pow (n := n+1) b.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
      rw [Nat.pow_succ] at this
      omega
    rw [intKey, BitVec.toNat_xor, sign_toNat, BitVec.toInt_eq_toNat_cond, Nat.pow_succ, ← cast]
    by_cases h : 2^n ≤ b.toNat
    · have one : b.toNat / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have rest : b.toNat % 2^n = b.toNat - 2^n := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [one, Nat.xor_self] at high
      rw [high, Nat.mul_zero, low, rest] at split
      rw [ite_eq_right (by omega)]
      omega
    · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h), Nat.zero_xor] at high
      rw [high, Nat.mul_one, low, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)] at split
      rw [ite_eq_left (by omega)]
      omega
  have := word x; have := word y
  omega

/-! Floats. `Ordered.word` is 0 for a NaN, and else the rank of the number, the same for both zeros. -/

/-- NaN last, all of them equal, and the numbers by value. -/
def floatLe (f : Format) (x y : BitVec w) : Bool :=
  Ordered.word f y.toNat = 0 ∨ Ordered.word f x.toNat ≠ 0 ∧ Ordered.word f x.toNat ≤ Ordered.word f y.toNat

/-- What the kernels need from a format. Both binary32 and binary64 have it. -/
structure Fits (f : Format) (inf : BitVec (n+1)) : Prop where
  sign : f.sign = 2^n
  inf : inf.toNat = f.inf
  room : f.inf + 2 < f.sign

theorem fits32 : Fits (n := 31) Format.binary32 0x7F800000 := ⟨rfl, rfl, by decide⟩
theorem fits64 : Fits (n := 63) Format.binary64 0x7FF0000000000000 := ⟨rfl, rfl, by decide⟩

theorem floatKey_toNat {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (b : BitVec (n+1)) :
    (floatKey inf b).toNat =
      let r := Ordered.word f b.toNat
      if r = 0 then 2 * f.sign - 2
      else if r < Ordered.zero f then r + (f.sign - 1 - Ordered.zero f)
      else f.sign + (r - Ordered.zero f) := by
  have hb := b.isLt
  rw [Nat.pow_succ, ← h.sign, Nat.mul_comm] at hb
  obtain ⟨s, m, hm, eq⟩ := Format.words hb
  have low : (b &&& ~~~sign n).toNat = m := by rw [low_toNat, ← h.sign, eq, (Format.packed s hm).1]
  have room := h.room
  have pos := f.pos
  have zero : b &&& ~~~sign n = 0 ↔ m = 0 := by
    rw [← low]; exact ⟨fun z => by rw [z]; rfl, fun z => BitVec.eq_of_toNat_eq z⟩
  have nan : inf < b &&& ~~~sign n ↔ f.inf < m := by rw [BitVec.lt_def, low, h.inf]
  simp only [floatKey, zero, nan, high_iff, ← h.sign, eq]
  by_cases h0 : m = 0
  · subst h0
    rw [Ordered.word_pack f s (Nat.zero_le _)]
    cases s <;> simp [Ordered.signed, Ordered.zero, sign_toNat, h.sign]
  rw [ite_eq_right h0]
  by_cases large : f.inf < m
  · rw [ite_eq_left large, Ordered.word_nan (by rw [(Format.packed s hm).1]; exact large)]
    have one : (1 : BitVec (n+1)).toNat = 1 := by
      have : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
      exact Nat.mod_eq_of_lt this
    simp only [↓reduceIte]
    rw [BitVec.toNat_not, one, Nat.pow_succ, ← h.sign]
    omega
  rw [ite_eq_right large, Ordered.word_pack f s (Nat.le_of_not_gt large)]
  cases s
  · have less : ¬ f.sign ≤ f.pack false m := by simp [Format.pack]; omega
    rw [ite_eq_right less, or_toNat (by rw [eq, ← h.sign]; exact Nat.lt_of_not_ge less), eq, ← h.sign]
    simp only [Format.pack, Ordered.signed, Ordered.zero, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · have more : f.sign ≤ f.pack true m := by simp [Format.pack]
    rw [ite_eq_left more, BitVec.toNat_not, eq, Nat.pow_succ, ← h.sign]
    simp only [Format.pack, Ordered.signed, Ordered.zero, ↓reduceIte]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

/-- The unsigned order of the words is the order of the floats. -/
theorem floatKey_le {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (x y : BitVec (n+1)) :
    (floatKey inf x).toNat ≤ (floatKey inf y).toNat ↔ floatLe f x y := by
  have hx := Ordered.word_bound f x.toNat
  have hy := Ordered.word_bound f y.toNat
  have room := h.room
  rw [floatKey_toNat h, floatKey_toNat h, floatLe, decide_eq_true_eq]
  unfold Ordered.top at hx hy
  simp only [Ordered.zero]
  generalize Ordered.word f x.toNat = a at *
  generalize Ordered.word f y.toNat = b at *
  by_cases a0 : a = 0 <;> by_cases b0 : b = 0 <;> by_cases az : a < f.inf + 1 <;>
    by_cases bz : b < f.inf + 1 <;> simp only [a0, b0, az, bz, ↓reduceIte, true_or, false_or,
      true_and, not_true_eq_false, not_false_eq_true, false_and, ne_eq, iff_true, iff_false] <;> omega

/-- 0 and the largest word are free, also after the complement. -/
theorem floatKey_free {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (x : BitVec (n+1)) :
    0 < (floatKey inf x).toNat ∧ (floatKey inf x).toNat < 2^(n+1) - 1 := by
  have hx := Ordered.word_bound f x.toNat
  have room := h.room
  rw [floatKey_toNat h, Nat.pow_succ, ← h.sign]
  unfold Ordered.top at hx
  simp only [Ordered.zero]
  generalize Ordered.word f x.toNat = a at *
  by_cases a0 : a = 0 <;> by_cases az : a < f.inf + 1 <;> simp only [a0, az, ↓reduceIte] <;> omega

/-! Rows with nulls. -/

/-- The word of a row: `keys` in the kernels, with its arguments `null` and `flip`. -/
def cell {β : Type _} (key : β → BitVec w) (up last : Bool) : Option β → BitVec w
  | none => if last then BitVec.allOnes w else 0
  | some x => key x ^^^ if up then 0 else BitVec.allOnes w

/-- `last` puts the nulls last for both directions, as `na_position` of pandas does. -/
def cellLe {β : Type _} (le : β → β → Bool) (up last : Bool) : Option β → Option β → Bool
  | none, none => true
  | none, some _ => !last
  | some _, none => last
  | some x, some y => if up then le x y else le y x

private theorem zero_word (x : BitVec w) : x ^^^ (0 : BitVec w) = x := BitVec.xor_zero

theorem cell_le {β : Type _} {key : β → BitVec w} {le : β → β → Bool}
    (order : ∀ x y, (key x).toNat ≤ (key y).toNat ↔ le x y)
    (free : ∀ x, 0 < (key x).toNat ∧ (key x).toNat < 2^w - 1) (up last : Bool) (a b : Option β) :
    decide ((cell key up last a).toNat ≤ (cell key up last b).toNat) = cellLe le up last a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  cases a with
  | none =>
    cases b with
    | none => simp [cellLe]
    | some y =>
      have := free y
      cases up <;> cases last <;> simp [cell, cellLe, BitVec.toNat_not] <;> omega
  | some x =>
    cases b with
    | none =>
      have := free x
      cases up <;> cases last <;> simp [cell, cellLe, BitVec.toNat_not] <;> omega
    | some y =>
      cases up
      · simp only [cell, cellLe, Bool.false_eq_true, ↓reduceIte, BitVec.xor_allOnes, not_le, order]
      · simp only [cell, cellLe, ↓reduceIte, zero_word, order]

/-- One key: a stable sort by the words is the stable sort of the column. -/
theorem float_column {f : Format} {inf : BitVec (n+1)} (h : Fits f inf) (x : Nat → Option (BitVec (n+1)))
    (up last : Bool) (rows : Nat) :
    (range rows).mergeSort (byWord fun i => (cell (floatKey inf) up last (x i)).toNat)
      = (range rows).mergeSort fun i j => cellLe (floatLe f) up last (x i) (x j) :=
  congrArg _ (funext fun _ => funext fun _ => cell_le (floatKey_le h) (floatKey_free h) ..)

/-- Two keys of 32 bits: one stable sort by one word of 64 bits is the stable sort by both,
each with its own direction and its own place for nulls. -/
theorem two_float_columns {f : Format} {inf : BitVec (n+1)} (h : Fits f inf)
    (x y : Nat → Option (BitVec (n+1))) (up last up' last' : Bool) (rows : Nat) :
    (range rows).mergeSort (byWord fun i =>
        (beside (cell (floatKey inf) up last (x i)) (cell (floatKey inf) up' last' (y i))).toNat)
      = (range rows).mergeSort (lex (fun i j => cellLe (floatLe f) up last (x i) (x j))
          fun i j => cellLe (floatLe f) up' last' (y i) (y j)) := by
  refine congrArg _ ?_
  funext i j
  have one := cell_le (floatKey_le h) (floatKey_free h)
  rw [byWord, beside_toNat, beside_toNat, SortChain.lex, ← one, ← one, ← one, Bool.eq_iff_iff]
  simp only [side_by_side (BitVec.isLt _) (BitVec.isLt _), decide_eq_true_eq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Without the rule for zeros -0 would stand before +0, and rows with equal keys would move. -/
theorem raw_zeros_differ :
    (~~~(0x80000000 : BitVec 32)).toNat < ((0 : BitVec 32) ||| sign 31).toNat := by decide

end AsIf.Optimizations.PackedKey
