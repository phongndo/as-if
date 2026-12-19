import AsIf.Float.Fused

/-!
The ordered projection needed for pulling comparisons through a chain.
Key 0 is unordered, 1 is −∞, `zero f` is either zero, and `top f` is
+∞. Placing NaNs first is useful because the square root of a negative
number is unordered. It does not give NaNs an IEEE comparison order.

Finite numbers are signed integers in units of the smallest subnormal.
Rounding a rational uses nearest-even on its absolute value and restores
the sign. The sign of a zero result disappears only in the projection.
-/

namespace AsIf.Ordered
open Grid

def zero (f : Format) := f.inf+1
def top (f : Format) := 2*f.inf+1

def key : Option Nat → Nat
  | none => 0
  | some i => i+1

def word (f : Format) (b : Nat) := key (f.rank b)

def signed (f : Format) (s : Bool) (m : Nat) :=
  if s then zero f - m else zero f + m

theorem word_bound (f : Format) (b : Nat) : word f b ≤ top f := by
  unfold word top
  cases h : f.rank b with
  | none => exact Nat.zero_le _
  | some i => exact Nat.succ_le_succ (f.rank_bound b i h)

theorem word_pack (f : Format) (s : Bool) {m : Nat} (h : m ≤ f.inf) :
    word f (f.pack s m) = signed f s m := by
  have hm := Nat.lt_of_le_of_lt h f.room
  rw [word, Format.rank, Format.classify_pack s hm, ite_eq_right (by omega)]
  cases s
  · simp [key, signed, zero]; omega
  · rw [(Format.packed true hm).1]
    by_cases h0 : m = 0 <;> simp [key, signed, zero, h0] <;> omega

theorem word_nan {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign) :
    word f nan = 0 := by
  simp [word, Format.rank, Format.classify, hn, key]

/-- The interpretation for finite keys. The callers branch on infinities
and NaN before using this value. -/
def integer (f : Format) (x : Nat) : Int :=
  if x < zero f then -↑(value f.n (zero f - x))
  else ↑(value f.n (x - zero f))

theorem integer_signed (f : Format) (s : Bool) {m : Nat} (h : m ≤ f.inf) :
    integer f (signed f s m) = if s then -↑(value f.n m) else ↑(value f.n m) := by
  cases s
  · simp [signed, integer, Nat.not_lt.mpr (Nat.le_add_right (zero f) m)]
  · by_cases hm : m = 0
    · simp [hm, signed, integer, value]
    have lt : zero f - m < zero f := by unfold zero; omega
    simp [signed, integer, lt, show zero f - (zero f - m) = m by unfold zero; omega]

theorem integer_mono (f : Format) {x y : Nat} (h : x ≤ y) :
    integer f x ≤ integer f y := by
  have := monotone f.nt (show zero f - y ≤ zero f - x by omega)
  have := monotone f.nt (show x - zero f ≤ y - zero f by omega)
  unfold integer
  split <;> split <;> omega

/-- Decomposition of an actual interchange word, retaining its original
sign field separately even when the key has projected that sign away. -/
theorem read_eq {f : Format} {b : Nat} (hb : b < 2*f.sign) :
    Fused.read f b =
      if word f b = 0 then .nan
      else if word f b = 1 then .infinity true
      else if word f b = top f then .infinity false
      else .finite (integer f (word f b)) (decide (f.sign ≤ b)) := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words hb
  rw [Fused.read_pack s hm, (Format.packed s hm).2]
  by_cases large : f.inf < m
  · have h : f.inf < f.pack s m % f.sign := by rw [(Format.packed s hm).1]; exact large
    simp [large, word_nan h]
  have le := Nat.le_of_not_gt large
  rw [word_pack f s le, integer_signed f s le, ite_eq_right large]
  have := f.pos
  by_cases close : m = f.inf
  · subst m
    cases s <;> simp [signed, zero, top, show f.inf + 1 + f.inf = 2*f.inf + 1 by omega] <;> omega
  have interior : 1 < signed f s m ∧ signed f s m < top f := by
    unfold signed zero top
    split <;> omega
  rw [ite_eq_right close, ite_eq_right (show signed f s m ≠ 0 by omega),
    ite_eq_right (Nat.ne_of_gt interior.1), ite_eq_right (Nat.ne_of_lt interior.2)]

def rounded (f : Format) (d : Nat) (z : Int) :=
  signed f (decide (z < 0)) (round f d z.natAbs)

theorem rounded_range (f : Format) {d : Nat} (hd : 0 < d) (z : Int) :
    1 ≤ rounded f d z ∧ rounded f d z ≤ top f := by
  have := (round_correct f hd z.natAbs).1
  unfold rounded signed zero top
  split <;> omega

theorem rounded_mono (f : Format) {d : Nat} (hd : 0 < d) {a b : Int} (h : a ≤ b) :
    rounded f d a ≤ rounded f d b := by
  have mono {i j : Nat} (lt : i ≤ j) : round f d i ≤ round f d j :=
    round_mono f hd hd (Nat.mul_le_mul_left _ lt)
  simp only [rounded, signed, decide_eq_true_eq]
  split <;> split
  · have := mono (show b.natAbs ≤ a.natAbs by omega); omega
  · omega
  · omega
  · have := mono (show a.natAbs ≤ b.natAbs by omega); omega

/-- One midpoint test. At a negative edge compare with the *positive*
adjacent pair in reverse order, retaining its own tie parity. -/
def roundedLe (f : Format) (d : Nat) (z : Int) (k : Nat) : Bool :=
  if k = 0 then false
  else if top f ≤ k then true
  else if z < 0 then
    if zero f ≤ k then true else exceeds f.n d z.natAbs (f.inf-k)
  else if k < zero f then false else !exceeds f.n d z.natAbs (k-zero f)

theorem roundedLe_iff (f : Format) {d : Nat} (hd : 0 < d) (z : Int) (k : Nat) :
    roundedLe f d z k = true ↔ rounded f d z ≤ k := by
  have := rounded_range f hd z
  have edge (i : Nat) (hi : i < f.inf) :
      exceeds f.n d z.natAbs i = true ↔ i < round f d z.natAbs :=
    (exceeds_iff ..).trans ((round_correct f hd _).2 i hi).symm
  unfold roundedLe
  split
  · simp; omega
  split
  · simp; omega
  simp only [rounded, signed, decide_eq_true_eq]
  unfold zero top at *
  split
  · split
    · simp; omega
    · rw [edge _ (by omega)]; omega
  · split
    · simp; omega
    · rw [Bool.not_eq_true', ← Bool.not_eq_true, edge _ (by omega)]; omega

/-- Link to the shared exact signed arithmetic model, including arbitrary
NaN payloads and signed zeros. `z` is in squared subnormal units. -/
theorem word_write {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign)
    (a : Fused.Exact) :
    word f (Fused.write f .nearest nan a) =
      match a with
      | .nan => 0
      | .infinity s => signed f s f.inf
      | .finite z _ => rounded f (2^f.q) z := by
  cases a with
  | nan => exact word_nan hn
  | infinity s => exact word_pack f s (Nat.le_refl _)
  | finite z signZero =>
    rw [Fused.write, word_pack f _ (Fused.magnitude_bound ..)]
    by_cases hz : z = 0
    · have eq : round f (2^f.q) 0 = 0 := by
        simpa [value] using round_exact f (Nat.pow_pos (n := f.q) (by decide : 0 < 2))
          (Nat.zero_le f.inf)
      simp [hz, Fused.magnitude, rounded, signed, eq]
    · simp [Fused.magnitude, Fused.negative, hz, rounded]

/-- IEEE-754 ordered comparisons on `word`: rank `0` is NaN, so `0 < word a ∧ 0 < word b`
enforces orderedness, and `-0` and `+0` share `word = zero f`. -/
def ordLt (f : Format) (a b : Nat) : Bool :=
  decide (0 < word f a ∧ word f a < word f b)

def ordLe (f : Format) (a b : Nat) : Bool :=
  decide (0 < word f a ∧ word f a ≤ word f b)

def ordGt (f : Format) (a b : Nat) : Bool := ordLt f b a
def ordGe (f : Format) (a b : Nat) : Bool := ordLe f b a

def ordEq (f : Format) (a b : Nat) : Bool :=
  decide (0 < word f a ∧ word f a = word f b)

/-- Signed rank decomposition for any non-NaN interchange word `d < 2 * f.sign`. -/
theorem word_of_nonnan (f : Format) {d : Nat} (hd : d < 2 * f.sign)
    (hfin : d % f.sign ≤ f.inf) :
    word f d = signed f (decide (f.sign ≤ d)) (d % f.sign) := by
  obtain ⟨s, m, hm, heq⟩ := Format.words hd
  have ⟨hm_eq, hs_eq⟩ := Format.packed s hm
  rw [heq, hm_eq, hs_eq]
  rw [heq, hm_eq] at hfin
  exact word_pack f s hfin

/-- `|x| < r` on binary interchange words (for finite `r < f.inf`) iff magnitude `< r`. -/
theorem ordLt_abs_iff (f : Format) (x : Nat) {r : Nat} (hr : r < f.inf) :
    ordLt f (x % f.sign) r = true ↔ x % f.sign < r := by
  unfold ordLt
  rw [decide_eq_true_eq]
  have hmod : x % f.sign < f.sign := Nat.mod_lt _ (Nat.lt_trans f.pos f.room)
  have hr_w : word f r = zero f + r := by
    simpa [Format.pack, signed] using word_pack f false (Nat.le_of_lt hr)
  rw [hr_w]
  have hzero : 0 < zero f := by unfold zero; omega
  by_cases hnan : f.inf < x % f.sign
  · have hw0 : word f (x % f.sign) = 0 := word_nan (by rwa [Nat.mod_eq_of_lt hmod])
    rw [hw0]; omega
  · have hw : word f (x % f.sign) = zero f + x % f.sign := by
      simpa [Format.pack, signed] using word_pack f false (Nat.le_of_not_gt hnan)
    rw [hw]; omega

/-- `|d| ≤ eps` on finite binary interchange words iff magnitude `≤ eps`. -/
theorem ordLe_abs_iff (f : Format) {d eps : Nat}
    (hd : d % f.sign < f.inf) (heps : eps < f.inf) :
    ordLe f (d % f.sign) eps = true ↔ d % f.sign ≤ eps := by
  unfold ordLe
  rw [decide_eq_true_eq]
  have heps_w : word f eps = zero f + eps := by
    simpa [Format.pack, signed] using word_pack f false (Nat.le_of_lt heps)
  have hd_w : word f (d % f.sign) = zero f + d % f.sign := by
    simpa [Format.pack, signed] using word_pack f false (Nat.le_of_lt hd)
  rw [heps_w, hd_w]
  have hzero : 0 < zero f := by unfold zero; omega
  omega

/-- For any finite nonzero word `d` (`0 < d % f.sign < f.inf`), `d < +0` iff `d` is negative. -/
theorem ordLt_zero_iff (f : Format) {d : Nat} (hd_lt : d < 2 * f.sign)
    (hd : d % f.sign < f.inf) (hpos : 0 < d % f.sign) :
    ordLt f d 0 = true ↔ f.sign ≤ d := by
  unfold ordLt
  rw [decide_eq_true_eq]
  have hw0 : word f 0 = zero f := by
    simpa [Format.pack, signed] using word_pack f false (Nat.zero_le f.inf)
  rw [hw0, word_of_nonnan f hd_lt (Nat.le_of_lt hd)]
  unfold signed zero
  by_cases hs : f.sign ≤ d
  · simp only [hs, decide_true, ↓reduceIte, iff_true]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, iff_false]; omega

end AsIf.Ordered
