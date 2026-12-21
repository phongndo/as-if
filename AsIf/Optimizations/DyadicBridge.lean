import AsIf.Float.LaneTwoProd
import AsIf.Optimizations.DirectCubic

/-!
Nearest-even binary32 arithmetic on the product grid. The integer used
by IEEE754 and EFT.Lane for an exact product or fused sum counts units
of 2⁻²⁹⁸. At every normal binary32 midpoint the two grids have the same
cut and tie parity. We can therefore use the unbounded Round24 model
on exact inputs in the range certified by DirectCubic.InRange.

The relation with dyadic coordinates forgets a zero's sign. Every word
operation retains both zero encodings, including sign changes before an
FMA. No exception flags or traps are observed.
-/

namespace AsIf.DyadicBridge

open Round24 (rn)
open EFT.Lane (F Word finite val RoundedWord)
open DirectCubic (InRange)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N

set_option exponentiation.threshold 512

/-- The product-grid midpoint above any normal finite encoding, including
the last point of a binade. The tie rule uses its low significand bit. -/
private theorem cut (n : Nat) {i : Nat} (lo : N ≤ i) (hi : i < F.inf) :
    (i < Grid.round F (2^149) n ↔ ↑(2^149 * V i : Nat) < rn ↑n) ∧
    (rn ↑n ≤ ↑(2^149 * V i : Nat) ∨ ↑(2^149 * V (i+1) : Nat) ≤ rn ↑n) := by
  let j := N + i%N
  let k := i/N-1 + 149
  have h := Round24.midpoint_cut ↑n k (j := j) (by unfold j; omega) (by unfold j; omega)
  have p : j%2 = i%2 := by unfold j; omega
  have left : 2^149 * V i = j * 2^k := by
    unfold Grid.value Grid.spacing j k
    rw [ite_eq_right (show i/N ≠ 0 by omega), Nat.pow_add, Nat.mul_comm (2^149),
      Nat.mul_assoc]
  have right : 2^149 * V (i+1) = (j+1) * 2^k := by
    rw [Grid.step (by decide), Nat.mul_add, left, Nat.add_mul j 1, Nat.one_mul]
    unfold Grid.spacing k
    rw [Nat.pow_add, Nat.mul_comm (2^149)]
  have mid : (2*j+1) * 2^k = j*2^k + (j+1)*2^k := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_mul j 1, Nat.one_mul]
    omega
  have test := (Grid.round_correct F (by decide : 0 < 2^149) n).2 i hi
  change _ ↔ Grid.Above (2^149 * V i) (2^149 * V (i+1)) i n at test
  rw [test, left, right, h.1, mid, p]
  refine ⟨?_, h.2⟩
  unfold Grid.Above
  omega

/-- Exact agreement of the two nearest-even magnitude roundings for
zero and the full finite normal range. The endpoint 2¹⁷² on the product
grid encodes 2⁻¹²⁶ and F.last is the largest finite magnitude. -/
theorem magnitude (n : Nat) (lo : n = 0 ∨ 2^172 ≤ n) (hi : n ≤ 2^149 * V F.last) :
    let i := Grid.round F (2^149) n
    i < F.inf ∧ rn ↑n = ↑(2^149 * V i : Nat) := by
  rcases lo with rfl | lo
  · decide +kernel
  let i := Grid.round F (2^149) n
  have mono {a b : Nat} (le : a ≤ b) :
      Grid.round F (2^149) a ≤ Grid.round F (2^149) b :=
    Grid.round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ le)
  have min : Grid.round F (2^149) (2^172) = N :=
    Grid.round_exact F (d := 2^149) (i := N) (by decide) (by decide)
  have max : Grid.round F (2^149) (2^149 * V F.last) = F.last :=
    Grid.round_exact F (d := 2^149) (i := F.last) (by decide) (by decide)
  have left : N ≤ i := min ▸ mono lo
  have right : i < F.inf := Nat.lt_of_le_of_lt (mono hi) (by rw [max]; decide)
  refine ⟨right, Int.le_antisymm ?_ ?_⟩
  · exact Int.not_lt.mp ((not_congr (cut n left right).1).mp (Nat.lt_irrefl i))
  · rcases Nat.eq_or_lt_of_le left with eq | lt
    · change ↑(2^149 * V i : Nat) ≤ rn ↑n
      rw [← eq, show (↑(2^149 * V N : Nat) : Int) = rn ↑(2^172 : Nat) by decide +kernel]
      exact Round24.mono (Int.ofNat_le.mpr lo)
    · have prev := cut n (i := i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at prev
      exact prev.2.resolve_left (Int.not_le.mpr (prev.1.mp (by change i-1 < i; omega)))

/-- The result of a rounded operation is finite and its signed value
rescaled to the product grid is precisely the Round24 numerator.
Both signs of an internally exact zero give the same numerator. -/
theorem rounded {w : Word} {x : Int} (h : RoundedWord x w)
    (lo : x = 0 ∨ 2^172 ≤ x.natAbs) (hi : x.natAbs ≤ 2^149 * V F.last) :
    finite w ∧ val w * 2^149 = rn x := by
  obtain ⟨bound, eq⟩ := magnitude x.natAbs (by omega) hi
  have fin := h.iff.mpr bound
  have v := h.spec fin
  have mag : V (Grid.round F (2^149) x.natAbs) = (val w).natAbs := v.mag
  rw [mag] at eq
  simp only [rn, Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), ↓reduceIte] at eq
  refine ⟨fin, ?_⟩
  unfold rn
  split
  · have := v.neg (by omega)
    omega
  · have := v.pos (by omega)
    omega

/-- A finite binary32 word with value v·2⁻ᵏ. This works even when k
exceeds 149, as for the first cubic update. -/
structure Represents (w : Word) (v : Int) (k : Nat) : Prop where
  fin : finite w
  eq : val w * 2^k = v * 2^149

/-- Relate a signed exact numerator x in units of 2⁻²⁹⁸ to one in any
dyadic units. Only the exact input's range is needed. -/
theorem of_rounded {w : Word} {x v : Int} {k : Nat} (h : RoundedWord x w)
    (e : x * 2^k = v * 2^298) (range : InRange v k) :
    Represents w (rn v) k := by
  have m := congrArg Int.natAbs e
  simp only [Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl] at m
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have lo : x = 0 ∨ 2^172 ≤ x.natAbs := by
    rcases range.1 with z | ge
    · rw [z, Int.natAbs_zero, Nat.zero_mul] at m
      have : x.natAbs = 0 := Nat.eq_of_mul_eq_mul_right pos (m.trans (Nat.zero_mul _).symm)
      exact .inl (by omega)
    · have t := Nat.mul_le_mul_right (2^172) ge
      rw [Nat.mul_assoc, ← Nat.pow_add 2 126 172, ← m, Nat.mul_comm (2^k)] at t
      exact .inr (Nat.le_of_mul_le_mul_right t pos)
  have hi : x.natAbs ≤ 2^425 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [m]
    have t := Nat.mul_le_mul_right (2^298) range.2
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm (2^k)] at t
    exact t
  obtain ⟨fin, eq⟩ := rounded h lo (Nat.le_trans hi (by decide +kernel))
  refine ⟨fin, ?_⟩
  have res := congrArg rn e
  rw [Round24.scale, Round24.scale, ← eq, Int.mul_right_comm (val w)] at res
  apply Int.eq_of_mul_eq_mul_right (by decide : (2 : Int)^149 ≠ 0)
  rw [res, Int.mul_assoc, ← Int.pow_add]

namespace Represents

variable {a b c : Word} {u x y z : Int} {k l : Nat}

theorem neg (h : Represents a x k) : Represents (EFT.Lane.neg a) (-x) k := by
  refine ⟨EFT.Lane.finite_neg h.fin, ?_⟩
  rw [EFT.Lane.neg_val, Int.neg_mul, h.eq, Int.neg_mul]

theorem widen (h : Represents a x k) (d : Nat) : Represents a (x*2^d) (k+d) := by
  refine ⟨h.fin, ?_⟩
  rw [Int.pow_add, ← Int.mul_assoc, h.eq, Int.mul_right_comm]

theorem narrow (h : Represents a u (k+l)) (e : x*2^l = u) : Represents a x k := by
  refine ⟨h.fin, ?_⟩
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (show (0 : Int) < 2^l from Int.pow_pos (by decide)))
  rw [Int.mul_assoc, ← Int.pow_add, h.eq, Int.mul_right_comm x, e]

private theorem product (ha : Represents a x k) (hb : Represents b y l) :
    val a * val b * 2^(k+l) = x*y * 2^298 := by
  have pair (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
    rw [← Int.mul_assoc, Int.mul_right_comm a, Int.mul_assoc]
  rw [Int.pow_add, pair, ha.eq, hb.eq, pair, ← Int.pow_add]

private theorem fused (ha : Represents a x k) (hb : Represents b y l)
    (hc : Represents c z (k+l)) (range : InRange (x*y+z) (k+l)) :
    Represents (EFT.Lane.fused a b c) (rn (x*y+z)) (k+l) := by
  refine of_rounded (EFT.Lane.fused_result ha.fin hb.fin hc.fin) ?_ range
  change (val a * val b + val c * 2^149) * 2^(k+l) = _
  rw [Int.add_mul, ha.product hb, Int.mul_right_comm (val c), hc.eq, Int.mul_assoc z,
    ← Int.pow_add, Int.add_mul]

end Represents

/-- Binary32 lane operations with roundTiesToEven and gradual underflow.
The NaN argument is irrelevant for the finite executions proved here. -/
def mul (a b : Word) : Word :=
  BitVec.ofNat 32 (IEEE754.fmul F .rn 0x7fc00000 a.toNat b.toNat)

def fma (a b c : Word) (negP negC : Bool := false) : Word :=
  BitVec.ofNat 32 (IEEE754.fma F .rn 0x7fc00000 a.toNat b.toNat c.toNat negP negC)

private theorem write_eq (x : Fused.Exact) :
    IEEE754.writeMode F .rn 0x7fc00000 x = Fused.write F .nearest 0x7fc00000 x := by
  cases x <;> rfl

theorem mul_eq (a b : Word) : mul a b = EFT.Lane.mul a b := by
  rw [mul, IEEE754.fmul, write_eq]
  rfl

theorem fma_eq (a b c : Word) (p q : Bool) :
    fma a b c p q =
      EFT.Lane.fused (if p then EFT.Lane.neg a else a) b (if q then EFT.Lane.neg c else c) := by
  have add_eq (x y : Fused.Exact) : IEEE754.addExact .rn x y = x.add .nearest y := by
    cases x <;> cases y <;> rfl
  have flip (x : Word) :
      (EFT.Lane.neg x).toNat = x.toNat ^^^ F.sign := by
    rw [EFT.Lane.neg, BitVec.toNat_xor]
    rfl
  unfold fma IEEE754.fma EFT.Lane.fused Fused.fma
  simp only [write_eq, add_eq]
  cases p <;> cases q <;> simp only [Bool.false_eq_true, ↓reduceIte, flip]

namespace Represents

variable {a b c : Word} {v x y z : Int} {k l : Nat}

/-- One rounding after multiplication. -/
theorem mul (ha : Represents a x k) (hb : Represents b y l)
    (range : InRange (x*y) (k+l)) :
    Represents (DyadicBridge.mul a b) (rn (x*y)) (k+l) := by
  rw [mul_eq]
  exact of_rounded (EFT.Lane.mul_result ha.fin hb.fin) (ha.product hb) range

/-- A fused operation, allowing the caller to supply the numerator in
a different algebraic order at the same scale. -/
theorem fma (ha : Represents a x k) (hb : Represents b y l) (hc : Represents c z (k+l))
    (eq : x*y + z = v) (range : InRange v (k+l)) :
    Represents (DyadicBridge.fma a b c) (rn v) (k+l) := by
  rw [fma_eq, ← eq]
  exact ha.fused hb hc (eq.symm ▸ range)

/-- Negate the product before adding and rounding once. -/
theorem fnmadd (ha : Represents a x k) (hb : Represents b y l) (hc : Represents c z (k+l))
    (range : InRange (z-x*y) (k+l)) :
    Represents (DyadicBridge.fma a b c true false) (rn (z-x*y)) (k+l) := by
  have eq : z-x*y = -x*y + z := by rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
  rw [eq] at range ⊢
  rw [fma_eq]
  exact ha.neg.fused hb hc range

/-- Subtract the addend before rounding once. -/
theorem fmsub (ha : Represents a x k) (hb : Represents b y l) (hc : Represents c z (k+l))
    (range : InRange (x*y-z) (k+l)) :
    Represents (DyadicBridge.fma a b c false true) (rn (x*y-z)) (k+l) := by
  rw [Int.sub_eq_add_neg] at range ⊢
  rw [fma_eq]
  exact ha.fused hb hc.neg range

end Represents

end AsIf.DyadicBridge
