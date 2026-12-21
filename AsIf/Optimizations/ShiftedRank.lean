import AsIf.Optimizations.ShiftedCuts
import AsIf.Optimizations.ThresholdRanks
import AsIf.Float.IEEE754

/-!
One lane of the directed-FMA search. Inputs are arbitrary binary32 words.
The flags and NaN payloads are unobserved. The IEEE754 result words below
are natural numbers, with explicit range proofs at each use as a key.
-/

namespace AsIf.ShiftedRank
open Format Fused Ordered ThresholdRanks
private abbrev F := binary32
set_option exponentiation.threshold 512

/-- The low 32 bits of a left shift by one. -/
def twice (u : Nat) := (2*u) % 2^32

/-- Negative inputs use unsigned subtraction from zero, positive inputs
toggle the sign bit. This branch is only used for ordered inputs. -/
def sortKey (u : Nat) := if 2^31 ≤ u then (2^32 - u) % 2^32 else u ^^^ 2^31
def query (x : BitVec 32) :=
  if 0xff000000 < twice x.toNat then 0 else sortKey x.toNat

private theorem flip (s : Bool) {m : Nat} (h : m < F.sign) :
    (F.pack s m ^^^ F.sign) = F.pack (!s) m := by
  have low := Nat.xor_mod_two_pow (a := F.pack s m) (b := F.sign) (n := 31)
  have high := Nat.xor_div_two_pow (a := F.pack s m) (b := F.sign) (n := 31)
  change m < 2^31 at h
  change (F.pack s m ^^^ 2^31) = F.pack (!s) m
  have bound : F.sign = 2^31 := rfl
  rw [bound] at low high
  cases s <;> simp only [pack, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, bound] at low high ⊢
  · rw [Nat.div_eq_of_lt h, Nat.div_self (by decide)] at high
    simp only [Nat.zero_xor] at high
    rw [Nat.mod_self, Nat.xor_zero] at low
    omega
  · rw [show (2^31 + m) / 2^31 = 1 by omega, Nat.div_self (by decide)] at high
    simp only [Nat.xor_self] at high
    rw [Nat.mod_self, Nat.xor_zero] at low
    omega

private theorem tag (s : Bool) {m : Nat} (h : m < F.sign) : twice (F.pack s m) = 2*m := by
  change m < 2^31 at h
  have sign : F.sign = 2^31 := rfl
  cases s <;> simp [twice, pack, sign] <;> omega

private theorem sortKey_pack (s : Bool) {m : Nat} (h : m ≤ F.inf) :
    sortKey (F.pack s m) = signed F s m + 0x7fffff := by
  have hm := Nat.lt_trans (Nat.lt_succ_of_le h) F.nanSpace
  rw [sortKey]
  change (if F.sign ≤ _ then _ else F.pack s m ^^^ F.sign) = _
  rw [flip s hm]
  have sign : F.sign = 2^31 := rfl
  have zs : zero F = 0x7f800001 := rfl
  change m ≤ 0x7f800000 at h
  cases s <;> simp only [pack, signed, zs, sign, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

/-- C shifts the ordered keys by a common bias. Unordered queries still use 0. -/
def translate (k : Nat) := if k = 0 then 0 else k + 0x7fffff

theorem query_key (x : BitVec 32) : query x = translate (word F x.toNat) := by
  obtain ⟨s, m, hm, eq⟩ := Format.words (f := F) x.isLt
  rw [query, eq, tag s hm]
  by_cases h : F.inf < m
  · have hn : F.inf < F.pack s m % F.sign := by rw [(packed s hm).1]; exact h
    change 0x7f800000 < m at h
    rw [word_nan hn, ite_eq_left (by omega)]
    rfl
  have le := Nat.le_of_not_gt h
  have pos : signed F s m ≠ 0 := by unfold signed zero; split <;> omega
  rw [word_pack F s le, sortKey_pack s le, translate, ite_eq_right pos]
  change m ≤ 0x7f800000 at le
  rw [ite_eq_right (by omega)]

private theorem read_neg (x : BitVec 32) :
    Fused.read F (x.toNat ^^^ F.sign) = (Fused.read F x.toNat).neg := by
  obtain ⟨s, m, hm, eq⟩ := Format.words (f := F) x.isLt
  rw [eq, flip s hm, read_pack _ hm, read_pack _ hm]
  cases s <;> split <;> first | rfl | split <;> simp [Exact.neg]

theorem difference (x y : BitVec 32) (nan : Nat) :
    IEEE754.fsub F .rn nan x.toNat y.toNat =
      ShiftedCuts.sub (Fused.read F x.toNat) (Fused.read F y.toNat) nan := by
  rw [IEEE754.fsub, read_neg, ShiftedCuts.sub]
  have ad (a b : Exact) : IEEE754.addExact .rn a b = a.add .nearest b := by
    cases a <;> cases b <;> rfl
  have wr (a : Exact) : IEEE754.writeMode F .rn nan a = write F .nearest nan a := by
    cases a <;> rfl
  rw [ad, wr]



private theorem mag_down (s : Bool) (z : Nat) :
    IEEE754.roundMag F .rd s (2^F.q) z = magnitude F .downward s z := by
  simp only [IEEE754.roundMag, IEEE754.downD, IEEE754.upD, magnitude,
    Grid.down, Grid.up, F.endpoint, Nat.mul_comm (2^F.q)]

private theorem key_mode (mode : IEEE754.RMode) (nan : Nat) (v : Int) (s : Bool) :
    sortKey (IEEE754.writeMode F mode nan (.finite v s)) =
      signed F (negative v s)
        (IEEE754.roundMag F mode (negative v s) (2^F.q) v.natAbs) + 0x7fffff :=
  sortKey_pack _ (IEEE754.roundMag_bound _ _ _ (Nat.two_pow_pos _) _)

private theorem downward (nan : Nat) (v : Int) (s : Bool) :
    sortKey (IEEE754.writeMode F .rd nan (.finite v s)) =
      word F (write F .downward 0 (.finite v s)) + 0x7fffff := by
  rw [key_mode, mag_down, write, word_pack F _ (magnitude_bound ..)]

private theorem signed_flip (f : Format) (s : Bool) {m : Nat} (le : m ≤ f.inf) :
    signed f s m = 2 * zero f - signed f (!s) m := by
  cases s <;> simp [signed, zero] <;> omega

private theorem down_zero (f : Format) (b : Bool) :
    magnitude f .downward b 0 = 0 := by
  cases b
  · have h := (Grid.down_correct f.nt f.q f.last 0).2 1 f.last_pos
    have vu : Grid.value f.n 1 = 1 := by
      have h1 : 1 < f.n := f.precision
      simp [Grid.value, Grid.spacing, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
    have no : ¬ Grid.value f.n 1 * 2^f.q ≤ 0 := by
      rw [vu, Nat.one_mul]; exact Nat.not_le_of_gt (Nat.two_pow_pos _)
    exact Nat.eq_zero_of_not_pos (fun hpos => no (h.mp hpos))
  · exact (Grid.up_zero f.nt _ _ _).mpr rfl

private theorem opposite (f : Format) (v : Int) (s t : Bool) :
    signed f (negative v s) (magnitude f .downward (!(negative v s)) v.natAbs) =
    2 * zero f - signed f (negative (-v) t) (magnitude f .downward (negative (-v) t) (-v).natAbs) := by
  by_cases hz : v = 0
  · subst v
    simp only [Int.neg_zero, Int.natAbs_zero, down_zero, signed, Nat.sub_zero, Nat.add_zero, ite_self]
    omega
  have hn : negative (-v) t = !(negative v s) := by
    by_cases hv : v < 0
    · simp [negative, hz, hv]; omega
    · simp [negative, hz, hv]; omega
  rw [hn, Int.natAbs_neg]
  exact signed_flip f _ (magnitude_bound ..)

private theorem mag_up (b : Bool) (z : Nat) : IEEE754.roundMag F .ru b (2^F.q) z =
      magnitude F .downward (!b) z := by
  rw [← mag_down]
  cases b <;> simp [IEEE754.roundMag]

/-- The sign of an exactly cancelling sum is immaterial only after
key formation. Both directions include saturation at the endpoints. -/
private theorem upward (nan : Nat) (v : Int) (s t : Bool) :
    sortKey (IEEE754.writeMode F .ru nan (.finite v s)) =
      2 * zero F - word F (write F .downward 0 (.finite (-v) t)) + 0x7fffff := by
  rw [key_mode, write, word_pack F _ (magnitude_bound ..), mag_up]
  exact congrArg (· + 0x7fffff) (opposite F v s t)

/-- Per-lane model of asif_directed_cuts. Subtracting one from
the upward key changes ≥ to > even at a binade crossing. -/
def directed (nan : Nat) (y : BitVec 32) : Nat × Nat :=
  let u := y.toNat
  if 0xff000000 ≤ twice u then
    let edge := if u = 0xff800000 then 0x00800000 else 0xff800000
    (edge, edge)
  else
    (sortKey (IEEE754.fma F .ru nan 0xc0400000 0x3e6c981e u) - 1,
     sortKey (IEEE754.fma F .rd nan 0x41980000 0x3c9e9d38 u))

private theorem ordered_cuts (nan : Nat) (v : Int) (s : Bool) {u : Nat}
    (h : Fused.read F u = .finite v s) :
    (sortKey (IEEE754.fma F .ru nan 0xc0400000 0x3e6c981e u) - 1,
     sortKey (IEEE754.fma F .rd nan 0x41980000 0x3c9e9d38 u)) =
    Prod.map translate translate (ShiftedCuts.cuts (.finite v s)) := by
  have a : (Fused.read F 0xc0400000).mul (Fused.read F 0x3e6c981e) =
      .finite (-(23258157*2^273)) true := by decide +kernel
  have b : (Fused.read F 0x40400000).mul (Fused.read F 0x3e6c981e) =
      .finite (23258157*2^273) false := by decide +kernel
  have c : (Fused.read F 0x41980000).mul (Fused.read F 0x3c9e9d38) =
      .finite (24687973*2^272) false := by decide +kernel
  have pos := ShiftedCuts.finiteCuts v s
  obtain ⟨⟨p, _⟩, ⟨q, _⟩⟩ := pos
  simp only [Prod.map, translate, ite_eq_right (Nat.ne_of_gt p), ite_eq_right (Nat.ne_of_gt q)]
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, a, h, c, Exact.scale,
    IEEE754.addExact, ShiftedCuts.cuts, Fused.fma, b, Exact.add]
  congr 1
  · rw [upward nan _ _ (negative (23258157*2^273) false || negative
        (-v * ↑(2^F.q : Nat)) (!s)), show -(-(23258157*2^273 : Int) + v * ↑(2^F.q : Nat)) =
        23258157*2^273 + -v * ↑(2^F.q : Nat) by rw [Int.neg_mul]; omega]
    have bias (a : Nat) (ha : 1 ≤ a - 1) : a + 0x7fffff - 1 = a - 1 + 0x7fffff := by omega
    exact bias _ p
  · exact downward nan _ _

theorem directed_keys (nan : Nat) (y : BitVec 32) :
    directed nan y =
      Prod.map translate translate (ShiftedCuts.cuts (Fused.read F y.toNat)) := by
  obtain ⟨s, m, hm, eq⟩ := Format.words (f := F) y.isLt
  simp only [directed, eq, tag s hm]
  by_cases h : m < F.inf
  · have val := read_pack s hm
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h)), ite_eq_right (Nat.ne_of_lt h)] at val
    have small : m < 0x7f800000 := h
    rw [ite_eq_right (by omega), val]
    exact ordered_cuts nan _ _ val
  have ge : 0x7f800000 ≤ m := Nat.le_of_not_gt h
  rw [ite_eq_left (by omega), read_pack s hm]
  by_cases hi : m = F.inf
  · subst m
    cases s <;> decide +kernel
  have hn : F.inf < m := Nat.lt_of_le_of_ne ge (Ne.symm hi)
  have neq : F.pack s m ≠ 0xff800000 := by
    have b : m < 0x80000000 := hm
    have gt : 0x7f800000 < m := hn
    cases s <;> simp [pack, show F.sign = 0x80000000 from rfl] <;> omega
  rw [ite_eq_right neq, ite_eq_left hn]
  rfl

private theorem preserve (a b : Nat) :
    decide (translate a < translate b) = decide (a < b) := by
  simp [translate]
  split <;> split <;> simp <;> omega

/-- Arbitrary input words, including zeros of both signs, all NaN payloads
and signalling encodings. The subtraction may return any valid NaN word. -/
theorem two_tests (nan : Nat) (hn : F.inf < nan % F.sign) (x y : BitVec 32) :
    ShiftedCuts.pair (IEEE754.fsub F .rn nan x.toNat y.toNat) =
      (decide ((directed nan y).1 < query x), decide ((directed nan y).2 < query x)) := by
  rw [difference, ShiftedCuts.shifted x y nan hn, query_key, directed_keys]
  simp only [ShiftedCuts.probe, Prod.map, preserve]

/-- Direct source count. The single rounded difference feeds both tests. -/
def total (nan : Nat) (x : BitVec 32) (ys : List (BitVec 32)) :=
  let tests := fun y : BitVec 32 => ShiftedCuts.pair (IEEE754.fsub F .rn nan x.toNat y.toNat)
  ys.countP (fun y => (tests y).1) + ys.countP (fun y => (tests y).2)

/-- Any sorted permutation of the directed keys is sufficient. The
non-overlapping 32-bit destination, loads and shuffle instructions are
separate implementation obligations. -/
theorem register_count (nan : Nat) (hn : F.inf < nan % F.sign) (x : BitVec 32)
    {ys : List (BitVec 32)} (size : ys.length = 64) {sorted : List Nat}
    (perm : sorted.Perm (pairKeys (directed nan) ys)) (ordered : sorted.Pairwise (· ≤ ·)) :
    rank register (heap sorted) (query x) 7 = total nan x ys :=
  register_pair_counts size (directed nan)
    (fun y => ShiftedCuts.pair (IEEE754.fsub F .rn nan x.toNat y.toNat)) (query x)
    (two_tests nan hn x) perm ordered

theorem sorted_count (nan : Nat) (hn : F.inf < nan % F.sign) (x : BitVec 32)
    {ys : List (BitVec 32)} (size : ys.length = 64) :
    let sorted := (pairKeys (directed nan) ys).mergeSort fun a b => decide (a ≤ b)
    rank register (heap sorted) (query x) 7 = total nan x ys := by
  apply register_count nan hn x size (List.mergeSort_perm _ _)
  have ord := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) (pairKeys (directed nan) ys)
  exact ord.imp fun h => of_decide_eq_true h

end AsIf.ShiftedRank
