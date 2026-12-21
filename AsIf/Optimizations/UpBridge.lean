import AsIf.Optimizations.DyadicBridge
import AsIf.Optimizations.DirectLate

/-!
Binary32 multiplication rounded toward positive infinity. The signed
product has units 2⁻²⁹⁸. Its upward rounding in unbounded precision-24
arithmetic is the least representable value at least as large as the
product. This agrees with the two signed branches of IEEE754.roundMag
when the rounded value is normal or zero.

We also extend the nearest-even bridge to the full normal exponent
range using separate checks before and after rounding. These are the
bounds supplied by DirectLate.Safe. Word operations retain zero signs.
The dyadic coordinates identify the two zeros.
-/

namespace AsIf.UpBridge

open EFT.Lane (F Word finite val RoundedWord)
open DyadicBridge (Represents)
open Round24 (rn ru)
open DirectLate (InRange)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

set_option exponentiation.threshold 512

/-- Beyond the largest finite value, the midpoint with its virtual
successor 2¹²⁸ decides overflow. The low endpoint of this tie is odd. -/
private theorem magnitude (n : Nat) (lo : n = 0 ∨ 2^172 ≤ n)
    (hi : rn ↑n < 2^426) :
    let i := Grid.round F (2^149) n
    i < F.inf ∧ rn ↑n = ↑(2^149 * V i : Nat) := by
  by_cases small : n ≤ 2^149 * V F.last
  · exact DyadicBridge.magnitude n lo small
  have cut := Round24.midpoint_cut ↑n 402 (j := 2^24-1) (by decide) (by decide)
  have last : 2^149 * V F.last = (2^24-1)*2^402 := by decide +kernel
  have next : 2^149 * V (F.last+1) = 2^426 := by decide +kernel
  rw [last] at small
  have ge := Round24.mono (Int.ofNat_le.mpr (Nat.le_of_not_ge small))
  rw [Round24.exact_point (by decide)] at ge
  have eq : rn ↑n = ↑((2^24-1)*2^402 : Nat) := by omega
  have edge := (Grid.round_correct F (by decide : 0 < 2^149) n).2 F.last (by decide)
  change _ ↔ Grid.Above (2^149 * V F.last) (2^149 * V (F.last+1)) F.last n at edge
  rw [last, next, Grid.Above, show F.last % 2 = 1 by decide] at edge
  have le := Grid.round_mono F (by decide : 0 < 2^149) (by decide : 0 < 2^149)
    (Nat.mul_le_mul_left _ (show 2^149 * V F.last ≤ n by rw [last]; omega))
  have max : Grid.round F (2^149) (2^149 * V F.last) = F.last :=
    Grid.round_exact F (by decide) (by decide)
  rw [max] at le
  dsimp only
  rw [show Grid.round F (2^149) n = F.last by omega, last]
  exact ⟨by decide, eq⟩

private theorem abs_rn (x : Int) : rn ↑x.natAbs = ↑(rn x).natAbs := by
  simp only [rn, Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte]
  split <;> simp

/-- Every finite magnitude, including a subnormal, is a precision-24
integer on the product grid. The sign can be chosen independently. -/
private theorem point (i : Nat) : rn ↑(2^149 * V i : Nat) = ↑(2^149 * V i : Nat) := by
  unfold Grid.value Grid.spacing
  rw [Nat.mul_comm (2^149), Nat.mul_assoc, ← Nat.pow_add]
  apply Round24.exact_point
  split <;> omega

private theorem neg_point (i : Nat) :
    rn (-↑(2^149 * V i : Nat)) = -↑(2^149 * V i : Nat) := by
  have e := point i
  simp only [rn, Int.natAbs_natCast, Int.natAbs_neg, Int.not_lt.mpr (Int.natCast_nonneg _),
    ↓reduceIte] at e ⊢
  rw [e]
  split <;> omega

private theorem index {i j : Nat} : 2^149 * V i < 2^149 * V j ↔ i < j := by
  rw [Nat.mul_lt_mul_left (by decide)]
  refine ⟨fun lt => ?_, Grid.increasing (by decide)⟩
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact h
  · exact False.elim (Nat.lt_irrefl _ lt)
  · exact False.elim (Nat.lt_asymm lt (Grid.increasing (by decide) h))

/-- On each side of zero the appropriate directed bisection has
exactly the cuts of the least representable signed upper bound. -/
private theorem index_ru (x : Int) (z : Bool) {i : Nat} (fin : i < F.inf)
    (eq : ↑(2^149 * V i : Nat) = (↑(ru x).natAbs : Int)) :
    IEEE754.roundMag F .ru (Fused.negative x z) (2^149) x.natAbs = i ∧
    (if Fused.negative x z then -↑(2^149 * V i : Nat) else ↑(2^149 * V i : Nat)) = ru x := by
  have low := Round24.le_ru x
  cases sign : Fused.negative x z
  · have pos : 0 ≤ x := by simp [Fused.negative] at sign; omega
    refine ⟨?_, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
    change IEEE754.upD F (2^149) x.natAbs = i
    obtain ⟨bound, bisect⟩ := IEEE754.upD_correct F (by decide : 0 < 2^149) x.natAbs
    have same (j : Nat) (hj : j < F.inf) :
        j < IEEE754.upD F (2^149) x.natAbs ↔ j < i := by
      rw [bisect j hj, ← index (i := j) (j := i)]
      change 2^149 * V j < x.natAbs ↔ _
      have least := @Round24.ru_least x ↑(2^149 * V j : Nat)
      have rep := point j
      omega
    rcases Nat.lt_or_eq_of_le bound with lt | e
    · have := same _ lt
      have := same _ fin
      omega
    · have := same _ fin
      omega
  · have neg : x ≤ 0 := by simp [Fused.negative] at sign; omega
    have upper := Round24.ru_least neg (by decide +kernel)
    refine ⟨?_, by simp only [↓reduceIte]; omega⟩
    change IEEE754.downD F (2^149) x.natAbs = i
    obtain ⟨bound, bisect⟩ := IEEE754.downD_correct F (2^149) x.natAbs
    have same (j : Nat) (hj : j < F.last) :
        j < IEEE754.downD F (2^149) x.natAbs ↔ j < i := by
      rw [bisect j hj]
      change 2^149 * V (j+1) ≤ x.natAbs ↔ _
      have order := index (i := i) (j := j+1)
      have least := @Round24.ru_least x (-↑(2^149 * V (j+1) : Nat))
      have rep := neg_point (j+1)
      omega
    have := F.endpoint
    rcases Nat.lt_trichotomy (IEEE754.downD F (2^149) x.natAbs) i with lt | e | gt
    · have := same (IEEE754.downD F (2^149) x.natAbs) (by omega)
      omega
    · exact e
    · have := same i (by omega)
      omega

/-- IEEE754 roundTowardPositive agrees with signed upward rounding on
the product grid whenever the latter result is zero or in the normal
binary32 exponent range. The zero-sign argument is unrestricted. -/
theorem directed (x : Int) (z : Bool)
    (lo : ru x = 0 ∨ 2^172 ≤ (ru x).natAbs) (hi : (ru x).natAbs < 2^426) :
    let w := BitVec.ofNat 32 (IEEE754.writeMode F .ru 0x7fc00000 (.finite x z))
    finite w ∧ val w * 2^149 = ru x := by
  intro w
  have abs := abs_rn (ru x)
  rw [Round24.ru_exact] at abs
  obtain ⟨fin, point⟩ := magnitude (ru x).natAbs (by omega) (by omega)
  rw [abs] at point
  obtain ⟨idx, eq⟩ := index_ru x z fin point.symm
  let i := Grid.round F (2^149) (ru x).natAbs
  have room : i < F.sign := Nat.lt_trans fin F.room
  have enc : w.toNat = F.pack (Fused.negative x z) i := by
    change (BitVec.ofNat 32 (F.pack (Fused.negative x z)
      (IEEE754.roundMag F .ru (Fused.negative x z) (2^149) x.natAbs))).toNat = _
    rw [idx, BitVec.toNat_ofNat]
    have bound (j : Nat) (s : Bool) (h : j < 0x80000000) : F.pack s j < 2^32 := by
      change (if s then 0x80000000 + j else j) < 2^32
      split <;> omega
    exact Nat.mod_eq_of_lt (bound i _ room)
  refine ⟨?_, ?_⟩
  · unfold finite
    rw [enc, (Format.packed _ room).1]
    exact fin
  · rw [val, enc, EFT.signedVal_pack _ _ room]
    change (if Fused.negative x z then -↑(V i) else ↑(V i)) * (2 : Int)^149 = _
    rw [← eq]
    change (if Fused.negative x z then -↑(V i) else ↑(V i)) * (2 : Int)^149 =
      (if Fused.negative x z then -↑(2^149 * V i : Nat) else ↑(2^149 * V i : Nat))
    split <;> omega

private theorem nearest {w : Word} {x : Int} (h : RoundedWord x w)
    (lo : x = 0 ∨ 2^172 ≤ x.natAbs) (hi : (rn x).natAbs < 2^426) :
    finite w ∧ val w * 2^149 = rn x := by
  obtain ⟨bound, eq⟩ := magnitude x.natAbs (by omega) (by rw [abs_rn]; omega)
  have fin := h.iff.mpr bound
  have v := h.spec fin
  have mag : V (Grid.round F (2^149) x.natAbs) = (val w).natAbs := v.mag
  rw [mag, abs_rn] at eq
  refine ⟨fin, ?_⟩
  have := Round24.error x
  have := v.pos
  have := v.neg
  omega

/-- Transport logarithmic exponent checks from a dyadic numerator to
the product grid, without imposing an integral ratio of the two units. -/
private theorem bounds {x v : Int} {k : Nat}
    (e : x * 2^k = v * 2^298) (range : InRange v (-↑k)) :
    (x = 0 ∨ 2^172 ≤ x.natAbs) ∧ x.natAbs < 2^426 := by
  have m := congrArg Int.natAbs e
  simp only [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl] at m
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases zero : v = 0
  · rw [zero, Int.natAbs_zero, Nat.zero_mul] at m
    have : x.natAbs = 0 := Nat.eq_of_mul_eq_mul_right pos (m.trans (Nat.zero_mul _).symm)
    omega
  have nz : v.natAbs ≠ 0 := by omega
  obtain ⟨lo, hi⟩ := range.resolve_left zero
  constructor
  · right
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [m, ← Nat.pow_add]
    have t := Nat.mul_le_mul_right (2^298) (Nat.log2_self_le nz)
    rw [← Nat.pow_add] at t
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) t
  · apply (Nat.mul_lt_mul_right pos).mp
    rw [m, ← Nat.pow_add]
    have t := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := v.natAbs)) (by decide : 0 < 2^298)
    rw [← Nat.pow_add] at t
    exact Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (by omega))

private theorem transfer {w : Word} {x v : Int} {k : Nat}
    (e : x * 2^k = v * 2^298) (h : finite w ∧ val w * 2^149 = x) :
    Represents w v k := by
  refine ⟨h.1, ?_⟩
  apply Int.eq_of_mul_eq_mul_right (by decide : (2 : Int)^149 ≠ 0)
  rw [Int.mul_right_comm, h.2, e, Int.mul_assoc, ← Int.pow_add]

private theorem of_nearest {w : Word} {x v : Int} {k : Nat} (h : RoundedWord x w)
    (e : x * 2^k = v * 2^298) (pre : InRange v (-↑k)) (post : InRange (rn v) (-↑k)) :
    Represents w (rn v) k := by
  have r := congrArg rn e
  rw [Round24.scale, Round24.scale] at r
  exact transfer r (nearest h (bounds e pre).1 (bounds r post).2)

variable {a b c : Word} {x y z v : Int} {k l : Nat}

private theorem product (ha : Represents a x k) (hb : Represents b y l) :
    val a * val b * 2^(k+l) = x*y * 2^298 := by
  have pair (p q r s : Int) : p*q*(r*s) = p*r*(q*s) := by
    rw [← Int.mul_assoc, Int.mul_right_comm p, Int.mul_assoc]
  rw [Int.pow_add, pair, ha.eq, hb.eq, pair, ← Int.pow_add]

/-- A binary32 product with roundTowardPositive and gradual underflow. -/
def mul (a b : Word) : Word :=
  BitVec.ofNat 32 (IEEE754.fmul F .ru 0x7fc00000 a.toNat b.toNat)

/-- The exact inputs need only be finite binary32 words. The result
bound permits both signs and zero. -/
theorem mul_ru (ha : Represents a x k) (hb : Represents b y l)
    (post : InRange (ru (x*y)) (-↑(k+l : Nat))) :
    Represents (mul a b) (ru (x*y)) (k+l) := by
  have r := congrArg ru (product ha hb)
  rw [Round24.ru_scale, Round24.ru_scale] at r
  have h := bounds r post
  rw [mul, IEEE754.fmul, EFT.Lane.read_val ha.fin, EFT.Lane.read_val hb.fin, Fused.Exact.mul]
  apply transfer r
  exact directed _ _ h.1 h.2

theorem mul_rn (ha : Represents a x k) (hb : Represents b y l)
    (pre : InRange (x*y) (-↑(k+l : Nat))) (post : InRange (rn (x*y)) (-↑(k+l : Nat))) :
    Represents (DyadicBridge.mul a b) (rn (x*y)) (k+l) := by
  rw [DyadicBridge.mul_eq]
  exact of_nearest (EFT.Lane.mul_result ha.fin hb.fin) (product ha hb) pre post

private theorem sign (ha : Represents a x k) (flag : Bool) :
    Represents (if flag then EFT.Lane.neg a else a) (if flag then -x else x) k := by
  cases flag
  · exact ha
  · exact ha.neg

/-- The product and addend may be negated independently before the
single roundTiesToEven operation. -/
theorem fma_rn (ha : Represents a x k) (hb : Represents b y l) (hc : Represents c z (k+l))
    (p q : Bool) (eq : (if p then -x else x)*y + (if q then -z else z) = v)
    (pre : InRange v (-↑(k+l : Nat))) (post : InRange (rn v) (-↑(k+l : Nat))) :
    Represents (DyadicBridge.fma a b c p q) (rn v) (k+l) := by
  rw [DyadicBridge.fma_eq]
  have left := sign ha p
  have right := sign hc q
  refine of_nearest (EFT.Lane.fused_result left.fin hb.fin right.fin) ?_ pre post
  change (_ + _ * (2 : Int)^149) * 2^(k+l) = _
  rw [Int.add_mul, product left hb, Int.mul_right_comm _ (2^149), right.eq,
    Int.mul_assoc _ (2^149), ← Int.pow_add, ← eq, Int.add_mul]

end AsIf.UpBridge
