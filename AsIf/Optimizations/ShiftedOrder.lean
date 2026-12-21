import AsIf.Optimizations.ShiftedRank

/-!
Sort offset keys once, then form and merge the two directed columns.
The inverse key operation also lets a search compare a binary32 query
directly against the decoded pivot. Only ordered predicate results are
observed. In particular, NaN payloads and exception flags are ignored.
-/

namespace AsIf.ShiftedOrder
open Format Fused Ordered ShiftedRank ThresholdRanks
private abbrev F := binary32
set_option exponentiation.threshold 512

/-- Keys run continuously from −∞ through the unique zero to +∞. -/
def InRange (k : Nat) : Prop := 0x00800000 ≤ k ∧ k ≤ 0xff800000

/-- One lane of asif_offset_values. A signed nonnegative 32-bit key
has its high bit clear. The subtraction is modulo 2³². -/
def decode (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (if k < 2^31 then 2^32 - k else k ^^^ 2^31)

private theorem clear_high {k : Nat} (lo : 2^31 ≤ k) (hi : k < 2^32) :
    k ^^^ 2^31 = k - 2^31 := by
  have low := Nat.xor_mod_two_pow (a := k) (b := 2^31) (n := 31)
  have high := Nat.xor_div_two_pow (a := k) (b := 2^31) (n := 31)
  rw [Nat.mod_self, Nat.xor_zero] at low
  rw [show k / 2^31 = 1 by omega, Nat.div_self (by decide), Nat.xor_self] at high
  omega

/-- The decoded key is ordered, with either endpoint allowed. -/
theorem word_decode {k : Nat} (hk : InRange k) :
    word F (decode k).toNat = k - 0x7fffff := by
  unfold InRange at hk
  simp only [decode, BitVec.toNat_ofNat]
  have sign : F.sign = 2^31 := rfl
  have center : zero F = 0x7f800001 := rfl
  split
  · have m : 2^31 - k ≤ F.inf := by change _ ≤ 0x7f800000; omega
    rw [show (2^32 - k) % 2^32 = F.pack true (2^31 - k) by
          simp only [pack, sign, ite_true]; omega,
        word_pack F true m]
    simp only [signed, center, ite_true]
    omega
  · have m : k - 2^31 ≤ F.inf := by change _ ≤ 0x7f800000; omega
    rw [clear_high (by omega) (by omega),
        show (k - 2^31) % 2^32 = F.pack false (k - 2^31) by
          simp only [pack, Bool.false_eq_true, ite_false]; omega,
        word_pack F false m]
    simp only [signed, center, Bool.false_eq_true, ite_false]
    omega

/-- For every query word, including all NaNs, an ordered strict
comparison against a decoded pivot has the same result as the unsigned
key comparison. Subnormal operands retain their values. -/
theorem pivot_gt (x : BitVec 32) {k : Nat} (hk : InRange k) :
    ordGt F x.toNat (decode k).toNat = decide (k < query x) := by
  rw [ordGt, ordLt, word_decode hk, query_key, decide_eq_decide]
  change 0 < k - 0x7fffff ∧ k - 0x7fffff < word F x.toNat ↔ k < translate (word F x.toNat)
  unfold InRange at hk
  unfold translate
  split <;> omega

/-- Both directed outputs are decodable, even for infinite and NaN
offsets, and after subtracting one from the upward key. -/
theorem directed_bounds (nan : Nat) (y : BitVec 32) :
    InRange (directed nan y).1 ∧ InRange (directed nan y).2 := by
  rw [directed_keys]
  cases Fused.read F y.toNat with
  | nan => unfold InRange; decide +kernel
  | infinity s => unfold InRange; cases s <;> decide +kernel
  | finite v s =>
    have bounds := ShiftedCuts.finiteCuts v s
    have hi : top F = 0xff000001 := rfl
    rw [hi] at bounds
    simp only [Prod.map, InRange, translate]
    split <;> split <;> omega

/-- One lane of asif_offset_keys. NaN offsets behave like +∞, whereas
NaN queries have key zero. Both signs of zero have key 0x80000000. -/
def offsetKey (y : BitVec 32) :=
  if 0xff000000 < twice y.toNat then 0xff800000 else sortKey y.toNat

def offsetRank (y : BitVec 32) :=
  if word F y.toNat = 0 then top F else word F y.toNat

theorem offset_key (y : BitVec 32) : offsetKey y = offsetRank y + 0x7fffff := by
  have tag : 0xff000000 < twice y.toNat ↔ F.inf < y.toNat % F.sign := by
    change _ ↔ 0x7f800000 < y.toNat % 2^31
    unfold twice
    omega
  unfold offsetKey offsetRank
  by_cases h : 0xff000000 < twice y.toNat
  · rw [ite_eq_left h, word_nan (tag.mp h), ite_eq_left rfl]
    rfl
  have le : y.toNat % F.sign ≤ F.inf := Nat.le_of_not_gt (mt tag.mpr h)
  have pos : word F y.toNat ≠ 0 := by
    rw [word_of_nonnan F y.isLt le]
    unfold signed zero
    split <;> omega
  rw [ite_eq_right h, ite_eq_right pos]
  have q : query y = translate (word F y.toNat) := query_key y
  rwa [query, ite_eq_right h, translate, ite_eq_right pos] at q

private theorem offset_limits (y : BitVec 32) :
    1 ≤ offsetRank y ∧ offsetRank y ≤ top F := by
  have := word_bound F y.toNat
  unfold offsetRank top at *
  split <;> omega

theorem offset_bounds (y : BitVec 32) : InRange (offsetKey y) := by
  have lim := offset_limits y
  rw [show top F = 0xff000001 from rfl] at lim
  rw [offset_key, InRange]
  omega

theorem offset_decode {k : Nat} (hk : InRange k) : offsetKey (decode k) = k := by
  rw [offset_key, offsetRank, word_decode hk]
  unfold InRange at hk
  split <;> omega

/-- The only changes on an offset round trip are NaN to +∞ and
negative zero to positive zero. This is an equality of word bits. -/
theorem canonical_offset (y : BitVec 32) :
    (decode (offsetKey y)).toNat =
      if F.inf < y.toNat % F.sign then 0x7f800000
      else if y.toNat = F.sign then 0 else y.toNat := by
  obtain ⟨s, m, hm, eq⟩ := Format.words (f := F) y.isLt
  rw [offset_key, offsetRank, eq, (packed s hm).1]
  by_cases big : F.inf < m
  · have hn : F.inf < F.pack s m % F.sign := by rw [(packed s hm).1]; exact big
    rw [ite_eq_left big, word_nan hn, ite_eq_left rfl]
    decide +kernel
  have le := Nat.le_of_not_gt big
  have pos : signed F s m ≠ 0 := by unfold signed zero; split <;> omega
  rw [ite_eq_right big, word_pack F s le, ite_eq_right pos]
  change m ≤ 0x7f800000 at le
  cases s <;> simp only [decode, BitVec.toNat_ofNat, signed, pack, Bool.false_eq_true,
    ite_false, ite_true, show F.sign = 2^31 from rfl, show zero F = 0x7f800001 from rfl]
  · rw [ite_eq_right (by omega), clear_high (by omega) (by omega)]
    split <;> omega
  · by_cases z : m = 0
    · subst m
      decide +kernel
    rw [ite_eq_left (by omega)]
    split <;> omega

/-- When the floor of the smaller exact integer is finite, use that
finite grid point in the characterization of both directed rounds. The
remaining case is negative overflow and gives the least ordered key. -/
private theorem floor_mono {a b : Int} (s t : Bool) (h : a ≤ b) :
    word F (write F .downward 0 (.finite a s)) ≤
    word F (write F .downward 0 (.finite b t)) := by
  let sign := negative a s
  let m := magnitude F .downward sign a.natAbs
  have wa : word F (write F .downward 0 (.finite a s)) = signed F sign m :=
    word_pack F sign (magnitude_bound ..)
  rw [wa]
  by_cases hm : m < F.inf
  · apply (ShiftedCuts.floor_iff F sign hm b t 0).mpr
    exact Int.le_trans ((ShiftedCuts.floor_iff F sign hm a s 0).mp (Nat.le_of_eq wa.symm)) h
  have eq : m = F.inf := Nat.le_antisymm (magnitude_bound ..) (Nat.le_of_not_gt hm)
  have neg : sign = true := by
    by_cases hs : sign = true
    · exact hs
    have upper : m ≤ F.last := by
      unfold m
      rw [magnitude, ite_eq_right hs]
      exact (Grid.down_correct F.nt F.q F.last a.natAbs).1
    have := F.endpoint
    omega
  rw [neg, eq, write, word_pack F _ (magnitude_bound ..)]
  have := magnitude_bound F .downward (negative b t) b.natAbs
  simp only [signed, zero, ite_true]
  split <;> omega

private theorem addend_mono (p q : Exact) {a b : Int} (s t : Bool) (h : a ≤ b) :
    word F (fma F .downward 0 p q (.finite a s)) ≤
    word F (fma F .downward 0 p q (.finite b t)) := by
  unfold fma
  cases p.mul q with
  | nan | infinity _ => exact Nat.le_refl _
  | finite v z =>
    simp only [Exact.scale, Exact.add]
    apply floor_mono
    have := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg (2^F.q))
    omega

private theorem finite_mono {a b : Int} (s t : Bool) (h : a ≤ b) :
    (ShiftedCuts.cuts (.finite a s)).1 ≤ (ShiftedCuts.cuts (.finite b t)).1 ∧
    (ShiftedCuts.cuts (.finite a s)).2 ≤ (ShiftedCuts.cuts (.finite b t)).2 := by
  simp only [ShiftedCuts.cuts]
  exact ⟨Nat.sub_le_sub_right (Nat.sub_le_sub_left
    (addend_mono _ _ _ _ (Int.neg_le_neg h)) _) _, addend_mono _ _ _ _ h⟩

/-- Reading the original word distinguishes NaNs from +∞, though
both have the same cuts. Retain the sign of a finite zero addend. -/
private theorem cuts_rank (y : BitVec 32) :
    ShiftedCuts.cuts (Fused.read F y.toNat) =
      if offsetRank y = 1 then (1, 1)
      else if offsetRank y = top F then (top F, top F)
      else ShiftedCuts.cuts (.finite (integer F (offsetRank y)) (decide (F.sign ≤ y.toNat))) := by
  rw [read_eq (f := F) y.isLt]
  by_cases h : word F y.toNat = 0
  · simp only [offsetRank, h, ite_true, ite_eq_right (show top F ≠ 1 by decide)]
    rfl
  simp only [offsetRank, ite_eq_right h]
  split <;> first | rfl | split <;> rfl

private theorem translate_mono {a b : Nat} (h : a ≤ b) : translate a ≤ translate b := by
  unfold translate
  split <;> split <;> omega

/-- Sorting by offset key orders the two directed columns separately. -/
theorem directed_mono (nan : Nat) {a b : BitVec 32} (h : offsetKey a ≤ offsetKey b) :
    (directed nan a).1 ≤ (directed nan b).1 ∧
    (directed nan a).2 ≤ (directed nan b).2 := by
  rw [offset_key, offset_key, Nat.add_le_add_iff_right] at h
  by_cases lo : offsetRank a = 1
  · have d : directed nan a = (0x00800000, 0x00800000) := by
      rw [directed_keys, cuts_rank, ite_eq_left lo]
      rfl
    rw [d]
    exact ⟨(directed_bounds nan b).1.1, (directed_bounds nan b).2.1⟩
  by_cases hi : offsetRank b = top F
  · have d : directed nan b = (0xff800000, 0xff800000) := by
      have ne : offsetRank b ≠ 1 := by rw [hi]; decide
      rw [directed_keys, cuts_rank, ite_eq_right ne, ite_eq_left hi]
      rfl
    rw [d]
    exact ⟨(directed_bounds nan a).1.2, (directed_bounds nan a).2.2⟩
  have := offset_limits a
  have := offset_limits b
  have ha : offsetRank a ≠ top F := by omega
  have hb : offsetRank b ≠ 1 := by omega
  rw [directed_keys, directed_keys, cuts_rank, cuts_rank, ite_eq_right lo,
    ite_eq_right ha, ite_eq_right hb, ite_eq_right hi]
  have both := finite_mono (decide (F.sign ≤ a.toNat)) (decide (F.sign ≤ b.toNat))
    (integer_mono F h)
  exact ⟨translate_mono both.1, translate_mono both.2⟩

/-- Replacing a NaN by +∞ or −0 by +0 leaves the complete pair intact. -/
theorem directed_decode (nan : Nat) (y : BitVec 32) :
    directed nan (decode (offsetKey y)) = directed nan y := by
  have eq := offset_decode (offset_bounds y)
  have le := directed_mono nan (Nat.le_of_eq eq)
  have ge := directed_mono nan (Nat.le_of_eq eq.symm)
  exact Prod.ext (Nat.le_antisymm le.1 ge.1) (Nat.le_antisymm le.2 ge.2)

/-- Form the cuts of the inverse keys, as in asif_network_heap with
ordered set. A stable sort is unnecessary. -/
def pairs (nan : Nat) (keys : List Nat) := keys.map fun k => directed nan (decode k)

theorem columns (nan : Nat) {ys : List (BitVec 32)} {keys : List Nat}
    (perm : keys.Perm (ys.map offsetKey)) (order : keys.Pairwise (· ≤ ·)) :
    ((pairs nan keys).map Prod.fst).Pairwise (· ≤ ·) ∧
    ((pairs nan keys).map Prod.snd).Pairwise (· ≤ ·) ∧
    (pairs nan keys).Perm (ys.map (directed nan)) := by
  have lim {k} (h : k ∈ keys) : InRange k := by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp h)
    exact offset_bounds y
  have both : (pairs nan keys).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) := by
    rw [pairs, List.pairwise_map]
    apply order.imp_of_mem
    intro a b ha hb h
    apply directed_mono
    rwa [offset_decode (lim ha), offset_decode (lim hb)]
  rw [List.pairwise_map, List.pairwise_map]
  refine ⟨both.imp fun h => h.1, both.imp fun h => h.2, ?_⟩
  simpa only [pairs, List.map_map, Function.comp_def, directed_decode] using
    perm.map (fun k => directed nan (decode k))

/-- The final merge need only work on two ascending runs of 64 keys.
Correctness of the shuffle network itself is a separate obligation. -/
def Merge64 (merge : List Nat → List Nat → List Nat) : Prop :=
  ∀ a b, a.length = 64 → b.length = 64 →
    a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
    (merge a b).Perm (a ++ b) ∧ (merge a b).Pairwise (· ≤ ·)

def merged (nan : Nat) (keys : List Nat) (merge : List Nat → List Nat → List Nat) :=
  let ps := pairs nan keys
  merge (ps.map Prod.fst) (ps.map Prod.snd)

theorem merged_keys (nan : Nat) {ys : List (BitVec 32)} (size : ys.length = 64)
    {keys : List Nat} (perm : keys.Perm (ys.map offsetKey)) (order : keys.Pairwise (· ≤ ·))
    {merge : List Nat → List Nat → List Nat} (hm : Merge64 merge) :
    (merged nan keys merge).Perm (pairKeys (directed nan) ys) ∧
    (merged nan keys merge).Pairwise (· ≤ ·) := by
  obtain ⟨left, right, pp⟩ := columns nan perm order
  have len : (pairs nan keys).length = 64 := by rw [pp.length_eq, List.length_map, size]
  obtain ⟨out, sorted⟩ := hm _ _ (by rw [List.length_map, len]) (by rw [List.length_map, len])
    left right
  refine ⟨out.trans ?_, sorted⟩
  simpa only [pairKeys, List.map_map, Function.comp_def] using
    (pp.map Prod.fst).append (pp.map Prod.snd)

/-- One query after sorting just 64 offsets and merging the runs. -/
theorem ordered_count (nan : Nat) (hn : F.inf < nan % F.sign) (x : BitVec 32)
    {ys : List (BitVec 32)} (size : ys.length = 64)
    {keys : List Nat} (perm : keys.Perm (ys.map offsetKey)) (order : keys.Pairwise (· ≤ ·))
    {merge : List Nat → List Nat → List Nat} (hm : Merge64 merge) :
    rank register (heap (merged nan keys merge)) (query x) 7 = total nan x ys := by
  obtain ⟨p, o⟩ := merged_keys nan size perm order hm
  exact register_count nan hn x size p o

/-- All 128 heap entries are decodable. The extra comparison uses
index zero, outside the seven levels of the tree. -/
theorem heap_bounds {nan : Nat} {ys : List (BitVec 32)} (size : ys.length = 64)
    {sorted : List Nat} (perm : sorted.Perm (pairKeys (directed nan) ys))
    {i : Nat} (hi : i < 128) : InRange (ThresholdRanks.read (heap sorted) i) := by
  have len : sorted.length = 128 := by rw [perm.length_eq]; simp [pairKeys, size]
  have good (j : Nat) (hj : j < sorted.length) : InRange (ThresholdRanks.read sorted j) := by
    rw [ThresholdRanks.read, List.getElem?_eq_getElem hj]
    have mem := perm.mem_iff.mp (List.getElem_mem hj)
    rw [pairKeys, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨y, _, eq⟩ := List.mem_map.mp h
      exact eq ▸ (directed_bounds nan y).1
    · obtain ⟨y, _, eq⟩ := List.mem_map.mp h
      exact eq ▸ (directed_bounds nan y).2
  by_cases zero : i = 0
  · rw [zero, heap_zero (by omega)]
    exact good 0 (by omega)
  let d := i.log2
  have ⟨lo, up⟩ : 2^d ≤ i ∧ i < 2^(d+1) := (Nat.log2_eq_iff zero).mp rfl
  have hd : d < 7 := by
    apply Nat.lt_of_not_ge
    intro h
    have : 128 ≤ 2^d := Nat.pow_le_pow_right Nat.zero_lt_two h
    omega
  have depth : sorted.length = 2^(d + (6-d) + 1) := by
    rw [show d + (6-d) + 1 = 7 by omega, len]
  have lane : i - 2^d < 2^d := by rw [Nat.pow_succ] at up; omega
  obtain ⟨_, valid, probe⟩ := heap_level depth lane
  rw [Nat.add_sub_of_le lo] at probe
  rw [probe]
  exact good _ valid

/-- Apply the same index layout to binary32 words after decoding
the merged keys. Decoding commutes with the table permutation. -/
def wordHeap (sorted : List (BitVec 32)) :=
  (List.range sorted.length).map fun i => sorted[slot sorted.length i]?.getD 0

theorem decode_heap (sorted : List Nat) :
    wordHeap (sorted.map decode) = (heap sorted).map decode := by
  simp only [wordHeap, List.length_map, List.getElem?_map, heap, List.map_map,
    Function.comp_def, ThresholdRanks.read]
  apply List.map_congr_left
  intro i _
  cases sorted[slot sorted.length i]? <;> rfl

/-- Ordered binary32 comparison on a table of decoded words. The
default is unreachable at every probe in the search below. -/
def test (table : List (BitVec 32)) (x : BitVec 32) (i : Nat) :=
  ordGt F x.toNat (table[i]?.getD 0).toNat

private theorem test_at (x : BitVec 32) {nan : Nat} {ys : List (BitVec 32)}
    (size : ys.length = 64) {sorted : List Nat}
    (perm : sorted.Perm (pairKeys (directed nan) ys)) {i : Nat} (hi : i < 128) :
    test ((heap sorted).map decode) x i =
      decide (ThresholdRanks.read (heap sorted) i < query x) := by
  have valid := heap_bounds size perm hi
  have gt := pivot_gt x valid
  have bound : i < (heap sorted).length := by
    simpa [perm.length_eq, pairKeys, size] using hi
  simp only [test, List.getElem?_map, ThresholdRanks.read, List.getElem?_eq_getElem bound] at gt ⊢
  exact gt

/-- Speculate both possible second comparisons in parallel with the
root. False takes the left child, including ties and unordered queries. -/
def firstTwo (table : List (BitVec 32)) (x : BitVec 32) : Nat :=
  let c := test table x 1
  let a := test table x 2
  let b := test table x 3
  (if c then 6 else 4) + if (if c then b else a) then 1 else 0

theorem first_two (x : BitVec 32) {nan : Nat} {ys : List (BitVec 32)}
    (size : ys.length = 64) {sorted : List Nat}
    (perm : sorted.Perm (pairKeys (directed nan) ys))
    {addr : Nat → Nat → Nat} (address : Addresses addr 7) :
    firstTwo ((heap sorted).map decode) x = walk addr (heap sorted) (query x) 2 := by
  have root := address 0 1 (by decide) (by decide) (by decide)
  have left := address 1 2 (by decide) (by decide) (by decide)
  have right := address 1 3 (by decide) (by decide) (by decide)
  rw [firstTwo, test_at x size perm (i := 1) (by decide),
    test_at x size perm (i := 2) (by decide), test_at x size perm (i := 3) (by decide)]
  by_cases h : ThresholdRanks.read (heap sorted) 1 < query x <;>
    simp [walk, root, h, left, right]

/-- Resume the search at depth d and node i, probing t more times. -/
def walkFrom (addr : Nat → Nat → Nat) (table : List (BitVec 32)) (x : BitVec 32)
    (d i : Nat) : Nat → Nat
  | 0 => i
  | t + 1 =>
    let j := walkFrom addr table x d i t
    2 * j + if test table x (addr (d+t) j) then 1 else 0

private theorem walk_from (x : BitVec 32) {nan : Nat} {ys : List (BitVec 32)}
    (size : ys.length = 64) {sorted : List Nat}
    (perm : sorted.Perm (pairKeys (directed nan) ys))
    {addr : Nat → Nat → Nat} (address : Addresses addr 7) (d t : Nat) (depth : d + t ≤ 7) :
    walkFrom addr ((heap sorted).map decode) x d (walk addr (heap sorted) (query x) d) t =
    walk addr (heap sorted) (query x) (d+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have range := walk_level addr (heap sorted) (query x) (d+t)
    have hi : addr (d+t) (walk addr (heap sorted) (query x) (d+t)) < 128 := by
      rw [address _ _ (by omega) range.1 range.2]
      have upper : 2^(d+t+1) ≤ 128 := Nat.pow_le_pow_right Nat.zero_lt_two
        (show d+t+1 ≤ 7 by omega)
      exact Nat.lt_of_lt_of_le range.2 upper
    rw [walkFrom, ih (by omega), Nat.add_succ, walk]
    simp only [test_at x size perm hi, decide_eq_true_eq]

/-- Seven levels, optionally evaluating the first two in parallel,
followed by the separate comparison against the minimum. -/
def decodedRank (table : List (BitVec 32)) (x : BitVec 32) (parallel : Bool) :=
  let i := if parallel then walkFrom register table x 2 (firstTwo table x) 5
           else walkFrom register table x 0 1 7
  i - 128 + if test table x 0 then 1 else 0

theorem decoded_count (nan : Nat) (hn : F.inf < nan % F.sign) (x : BitVec 32)
    (parallel : Bool) {ys : List (BitVec 32)} (size : ys.length = 64) {sorted : List Nat}
    (perm : sorted.Perm (pairKeys (directed nan) ys)) (order : sorted.Pairwise (· ≤ ·)) :
    decodedRank ((heap sorted).map decode) x parallel = total nan x ys := by
  have serial := walk_from x size perm register_addresses 0 7 (by decide)
  have parallelTail := walk_from x size perm register_addresses 2 5 (by decide)
  rw [walk] at serial
  rw [← register_count nan hn x size perm order, ThresholdRanks.rank, decodedRank,
    first_two x size perm register_addresses, parallelTail, serial,
    test_at x size perm (i := 0) (by decide)]
  simp

/-- Composition of the offset sort, merge, pivot decoding and either
traversal. This concerns one query lane and assumes ordered comparison
of all binary32 inputs including subnormals, with traps disabled. -/
theorem ordered_decoded_count (nan : Nat) (hn : F.inf < nan % F.sign) (x : BitVec 32)
    (parallel : Bool) {ys : List (BitVec 32)} (size : ys.length = 64)
    {keys : List Nat} (perm : keys.Perm (ys.map offsetKey)) (order : keys.Pairwise (· ≤ ·))
    {merge : List Nat → List Nat → List Nat} (hm : Merge64 merge) :
    decodedRank (wordHeap ((merged nan keys merge).map decode)) x parallel = total nan x ys := by
  rw [decode_heap]
  obtain ⟨p, o⟩ := merged_keys nan size perm order hm
  exact decoded_count nan hn x parallel size p o

end AsIf.ShiftedOrder
