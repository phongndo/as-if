import AsIf.Optimizations.NVBound
import AsIf.Optimizations.NVSplit
import AsIf.Optimizations.ScaledDot

/-!
Binary32 readout of the NVFP4 integer dot before tensor-wide scaling.
The observable is the full nearest-even word of the count times 2⁻²⁰,
with +0 for a zero count. A normalized count omits `s` low zero bits.

Use one correctly rounded signed-integer conversion followed by one
`IEEE754.fmul`. The 32-bit path uses `IEEE754.sInt32ToF`. The 64-bit path
specifies the conversion by rounding the exact integer directly, without
a binary64 intermediate. Instruction selection, status flags and traps
are outside these word equalities.
-/

namespace AsIf.NVRound

open Format Grid Fused IEEE754 NVBlock

private abbrev F := binary32

/-- Signed-integer conversion directly to binary32, nearest-even.
The integer magnitude is unbounded, including at the signed minimum. -/
def intRN (q : Int) : Nat :=
  binary32.pack (decide (q < 0)) (round binary32 1 (q.natAbs * 2^binary32.q))

/-- Biased exponent 127 − 20 + s and zero fraction bits. -/
def scaleWord (s : Nat) : Nat := (107 + s) * binary32.n

/-- In units of the least binary32 subnormal, the scale is 2^(149−20+s).
At s = 84 even 2⁶³ times the scale stays finite. -/
theorem read_scale {s : Nat} (hs : s ≤ 84) :
    read binary32 (scaleWord s) = .finite ↑(2^(binary32.q - 20 + s) : Nat) false := by
  have fin : scaleWord s < F.inf :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left hs 107)) (by decide)
  have code : scaleWord s = F.n + (106 + s) * F.n := by
    rw [scaleWord, show 107 + s = 1 + (106 + s) by omega, Nat.add_mul, Nat.one_mul]
  have val : value F.n (scaleWord s) = 2^(F.q - 20 + s) := by
    rw [code, OnlineSoftmax.value_add_mul_n F.nt (Nat.le_refl _),
      show value F.n F.n = 2^23 from rfl, ← Nat.pow_add, ← Nat.add_assoc]
    rfl
  change read F (F.pack false (scaleWord s)) = _
  rw [read_pack _ (Nat.lt_trans fin F.room), ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt fin)),
    ite_eq_right (Nat.ne_of_lt fin), val]
  rfl

private theorem round_finite {v : Nat} (hv : v ≤ value F.n F.last) :
    round F 1 v < F.inf := by
  have le := round_mono F (by decide : 0 < 1) (by decide : 0 < 1) (Nat.mul_le_mul_left _ hv)
  have exactLast := round_exact F (by decide : 0 < 1) (by decide : F.last ≤ F.inf)
  rw [Nat.one_mul] at exactLast
  rw [exactLast] at le
  exact Nat.lt_of_le_of_lt le (by decide)

private theorem grid_bound {q : Int} {e : Nat} (hq : q.natAbs ≤ 2^63) (he : e ≤ 213) :
    q.natAbs * 2^e ≤ value F.n F.last :=
  Nat.le_trans (Nat.mul_le_mul hq (Nat.pow_le_pow_right Nat.zero_lt_two he)) (by decide)

private theorem shift_abs (q : Int) (s : Nat) :
    (q <<< s).natAbs * 2^(F.q - 20) = q.natAbs * 2^(F.q - 20 + s) := by
  rw [Int.shiftLeft_eq', Int.natAbs_mul, Int.natAbs_natCast,
    Nat.mul_right_comm, Nat.mul_assoc, Nat.pow_add]

/-- A signed packed input times a nonnegative factor. If the exact product
is the value of a finite output code, the multiply returns that code
with the original sign, even when its magnitude is zero. -/
private theorem mul_exact (nan : Nat) (sign : Bool) {a b x c : Nat}
    (ha : a < F.inf) (hb : read F b = .finite ↑x false) (hc : c < F.inf)
    (eq : value F.n a * x = value F.n c * 2^F.q) :
    fmul F .rn nan (F.pack sign a) b = F.pack sign c := by
  have neg (s : Bool) (m : Nat) : negative (if s then -↑m else ↑m) s = s := by
    cases s <;> simp [negative] <;> omega
  have prod (s : Bool) (m : Nat) :
      (if s then -(m : Int) else ↑m) * ↑x = (if s then -↑(m*x) else ↑(m*x) : Int) := by
    cases s <;> simp [Int.neg_mul]
  have mag (s : Bool) (m : Nat) : (if s then -(m : Int) else ↑m).natAbs = m := by
    cases s <;> simp
  rw [fmul, read_pack _ (Nat.lt_trans ha F.room),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt ha)), ite_eq_right (Nat.ne_of_lt ha),
    hb, Exact.mul, neg, show negative ↑x false = false from neg false x, Bool.xor_false,
    prod]
  simp only [writeMode, neg, mag, roundMag_rn]
  rw [eq, Nat.mul_comm, round_exact F (Nat.two_pow_pos _) (Nat.le_of_lt hc)]

/-- Rounding the integer first and multiplying by 2^(s−20) returns
the direct single rounding of q · 2^s grid units. No exactness assumption
on the conversion is needed, including at ties and powers of two. -/
theorem intRN_mul (nan : Nat) {q : Int} {s : Nat}
    (hq : q.natAbs ≤ 2^63) (hs : s ≤ 84) :
    fmul binary32 .rn nan (intRN q) (scaleWord s) = NVBound.direct (q <<< s) := by
  have input := grid_bound hq (by decide : F.q ≤ 213)
  have output := grid_bound hq (show F.q - 20 + s ≤ 213 from Nat.add_le_add_left hs 129)
  have sign : (q <<< s) < 0 ↔ q < 0 := by
    simpa only [Int.shiftLeft_eq, Int.zero_mul] using
      Int.mul_lt_mul_right (b := q) (c := 0) (Int.pow_pos (m := s) (by decide : (0 : Int) < 2))
  rw [intRN, NVBound.direct, NVBound.rn32, shift_abs, decide_eq_decide.mpr sign]
  apply mul_exact nan _ (round_finite input) (read_scale hs) (round_finite output)
  exact ScaledDot.round_dyadic (Or.inr ⟨_, rfl⟩) (Nat.mul_right_comm ..) input output

/-- The conversion and product are both +0 for zero, both normal and
finite otherwise. Neither stage can encounter a subnormal result. -/
theorem intRN_mul_range (nan : Nat) {q : Int} {s : Nat}
    (hq : q.natAbs ≤ 2^63) (hs : s ≤ 84) :
    let out := fmul binary32 .rn nan (intRN q) (scaleWord s)
    let normal := fun w : Nat => binary32.n ≤ w % binary32.sign ∧ w % binary32.sign < binary32.inf
    if q = 0 then intRN q = 0 ∧ out = 0 else normal (intRN q) ∧ normal out := by
  rw [intRN_mul nan hq hs]
  by_cases z : q = 0
  · subst q
    have zero : round F 1 0 = 0 := by
      simpa [value] using round_exact F (by decide : 0 < 1) (Nat.zero_le F.inf)
    simp [intRN, NVBound.direct, NVBound.rn32, pack, zero]
  have normal (b : Bool) {e : Nat} (lo : 23 ≤ e) (hi : e ≤ 213) :
      let w := F.pack b (round F 1 (q.natAbs * 2^e))
      F.n ≤ w % F.sign ∧ w % F.sign < F.inf := by
    have fin := round_finite (grid_bound hq hi)
    have low : value F.n F.n ≤ q.natAbs * 2^e := by
      change 1 * 2^23 ≤ q.natAbs * 2^e
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.zero_lt_two lo)
    have le := round_mono F (by decide : 0 < 1) (by decide : 0 < 1) (Nat.mul_le_mul_left _ low)
    have exactN := round_exact F (by decide : 0 < 1) (by decide : F.n ≤ F.inf)
    rw [Nat.one_mul] at exactN
    rw [exactN] at le
    dsimp only
    rw [(packed b (Nat.lt_trans fin F.room)).1]
    exact ⟨le, fin⟩
  rw [ite_eq_right z, intRN, NVBound.direct, NVBound.rn32, shift_abs]
  exact ⟨normal _ (by decide) (by decide),
    normal _ (Nat.le_trans (by decide : 23 ≤ 129) (Nat.le_add_right ..))
      (Nat.add_le_add_left hs 129)⟩

/-- All signed dwords, including the negative endpoint and the inexact
range above 2²⁴, use the same conversion as the integer specification. -/
theorem cvt32 (q : BitVec 32) :
    sInt32ToF binary32 .rn q.toNat = intRN q.toInt := by
  have lt := q.isLt
  rw [sInt32ToF, Nat.mod_eq_of_lt lt]
  by_cases z : q.toNat = 0
  · have zero : q.toInt = 0 := by
      rw [BitVec.toInt_eq_toNat_cond, z]
      decide
    rw [ite_eq_left z, zero]
    simpa [intRN, pack, value] using
      (round_exact binary32 (by decide : 0 < 1) (Nat.zero_le binary32.inf)).symm
  rw [ite_eq_right z, intRN]
  by_cases pos : q.toNat < 2^31
  · have eq := BitVec.toInt_eq_toNat_of_lt (x := q) (by omega)
    rw [ite_eq_left pos, eq, Int.natAbs_natCast, decide_eq_false (by omega), roundMag_rn]
  · have neg : q.toInt = ↑q.toNat - ↑(2^32 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    rw [ite_eq_right pos, show q.toInt.natAbs = 2^32 - q.toNat by omega,
      decide_eq_true (by omega)]
    rfl

/-- Raw 2⁻²⁰ count in a signed 64-bit word. -/
def finish64 (nan : Nat) (z : BitVec 64) : Nat :=
  fmul binary32 .rn nan (intRN z.toInt) (scaleWord 0)

/-- Convert the signed dword before restoring its two row shifts. -/
def finish32 (nan d k : Nat) (q : BitVec 32) : Nat :=
  fmul binary32 .rn nan (sInt32ToF binary32 .rn q.toNat) (scaleWord (d+k))

theorem finish64_direct (nan : Nat) (z : BitVec 64) :
    finish64 nan z = NVBound.direct z.toInt := by
  have lo := BitVec.le_toInt z
  have hi := BitVec.toInt_lt (x := z)
  rw [finish64, intRN_mul nan (by omega) (by decide), Int.shiftLeft_zero]

theorem finish32_direct (nan : Nat) {d k : Nat} (hd : d ≤ 14) (hk : k ≤ 14)
    (q : BitVec 32) :
    finish32 nan d k q = NVBound.direct (q.toInt <<< (d+k)) := by
  have lo := BitVec.le_toInt q
  have hi := BitVec.toInt_lt (x := q)
  rw [finish32, cvt32, intRN_mul nan (by omega) (by omega)]

/-- The existing checked 2304-element dispatcher restores the full count
before conversion. Both its narrow branch and its fallback are covered. -/
theorem checked_2304 (nan d k : Nat) {bs : List Block} (len : bs.length = 144) :
    finish64 nan (checked d k bs) = NVBound.direct (dot (decode bs)) := by
  rw [finish64_direct, NVBlock.checked_2304 d k len]

/-- On a successful normalized row, the dword can instead go directly to
the binary32 converter. No sign extension or integer restoration is needed. -/
theorem normalized (nan : Nat) {bs : List Block} {d k : Nat}
    (hd : d ≤ 14) (hk : k ≤ 14) (aligned : Scales bs d k)
    (ok : guard (normalize d k (decode bs)) = true) :
    finish32 nan d k (wordRow 32 d k bs) = NVBound.direct (dot (decode bs)) := by
  rw [finish32_direct nan hd hk, aligned.word32 ok]

/-- Independent high and low reductions may permute and group whole
blocks differently. Both split layouts use a single signed 64-bit CVT
after recombination. -/
theorem split_readout (nan : Nat) {bs : List Block} {q : NVSplit.Layout}
    {h l : NVSplit.Tree} (ho : h.blocks.Perm bs) (lo : l.blocks.Perm bs)
    (len : bs.length ≤ q.limit) :
    finish64 nan ((NVSplit.Acc.mk (h.run q).hi (l.run q).lo).finish q) =
      NVBound.direct (dot (decode bs)) := by
  rw [finish64_direct, (NVSplit.independent ho lo len).2.2]

end AsIf.NVRound
