import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.UnscaledCubic
import AsIf.X86.ISA.FloatOps

/-!
Positive finite binary32 lanes of the direct reciprocal square root.
A positive subnormal with fraction u is u·2⁻¹⁴⁹. Converting 2u from
signed integer to binary32 gives a normal operand scaled by 2¹⁵⁰.
The input to the estimate and the eleven refinement roundings is
this operand for subnormal lanes and the original word for normals.
A second path uses exact subtraction to reproduce the existing 2²⁴ lift.

We observe only the result word and use nearest-even with gradual
underflow. The estimate bound applies to the selected operand. This
does not establish an estimate instruction's accuracy or model flags.
-/

namespace AsIf.FastLift

open Grid IEEE754 RootReduction
open OnlineSoftmax (value_add_mul_n)
open EFT.Lane (F Word)
open X86.ISA.FloatOps (cvtdq2ps sub32M)

local notation "N" => (0x800000 : Nat)
local notation "V" => value N

/-- For an exact power-of-four lift both adjacent midpoints scale
with the result. This includes the change of spacing at powers of two. -/
theorem direct_scale {x y s : Nat} (pos : 0 < x) (fin : x < F.inf)
    (ypos : 0 < y) (yfin : y < F.inf) (scaled : V y = V x * 2^(2*s)) :
    direct x = direct y + s*N := by
  have a := direct_correct pos fin
  have b := direct_correct ypos yfin
  have above : N < direct y := by
    apply (b.cut N).mpr
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (midpoint4 N N) (Nat.le_of_lt (increasing (by decide) yfin)))
      (by decide +kernel)
  have cut (i : Nat) (hi : N ≤ i) :
      i + s*N < direct x ↔ i < direct y := by
    rw [a.cut, b.cut, side, side, scaled, midpoint4, midpoint4,
      Nat.add_right_comm i (s*N) 1, value_add_mul_n (by decide) hi,
      value_add_mul_n (by decide) (show N ≤ i+1 by omega), ← Nat.add_mul,
      Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s 2, ← Nat.mul_assoc, Nat.mul_right_comm]
  have lo := cut (direct y - 1) (by omega)
  have hi := cut (direct y) (by omega)
  omega

/-- Packed addition and a one-bit left shift give the same positive
signed input to VCVTDQ2PS. All significant bits fit in 24 places. -/
theorem double_exact {x : Word} (pos : 0 < x.toNat) (tiny : x.toNat < N) :
    x + x = x <<< 1 ∧ (x + x).toNat = 2*x.toNat ∧
    (x + x).toInt = 2*(x.toNat : Int) ∧ 0 < (x + x).toNat ∧ (x + x).toNat < 2^24 := by
  have eq : (x + x).toNat = 2*x.toNat := by rw [BitVec.toNat_add]; omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, eq, ?_, by omega, by omega⟩
  · rw [eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toInt_eq_toNat_cond, eq]
    split <;> omega

private theorem tiny_value {u : Nat} (tiny : u < N) : V u = u := by
  simp [value, spacing, Nat.div_eq_of_lt tiny, Nat.mod_eq_of_lt tiny]

/-- The converted word is a finite normal. The value equality is in
units of the least positive binary32 subnormal. -/
theorem conversion_exact {x : Word} (pos : 0 < x.toNat) (tiny : x.toNat < N) :
    let y := (cvtdq2ps .rn (x + x)).toNat
    N ≤ y ∧ y < F.inf ∧ V y = V x.toNat * 2^150 := by
  let p := Unary32.normalize x.toNat
  obtain ⟨lo, hi, _, _, eq⟩ := Unary32.normalize_spec pos
    (by unfold Unary32.inf; omega)
  change N ≤ p.m at lo
  change p.m < 2*N at hi
  have ehi : p.e ≤ 33 := by
    simp [p, Unary32.normalize, Nat.div_eq_of_lt tiny]
  -- The normalizer already accounts for 33 of the 150 exponent steps.
  let j := (p.e+117)*N + p.m
  have bounds : N ≤ j ∧ j < F.inf := by
    change N ≤ j ∧ j < 0x7f800000
    unfold j
    omega
  have mag : V j = V x.toNat * 2^150 := by
    rw [(Unary32.cell (j := p.e+117) (Or.inr lo) hi).1, Nat.pow_add, ← Nat.mul_assoc,
      ← eq, Nat.mul_assoc, ← Nat.pow_add]
  have cast : sInt32ToF F .rn (2*x.toNat) = j := by
    rw [sInt32ToF, Nat.mod_eq_of_lt (by omega : 2*x.toNat < 2^32)]
    simp only [ite_eq_right (by omega : 2*x.toNat ≠ 0), ite_eq_left (by omega : 2*x.toNat < 2^31),
      Format.pack, roundMag, Bool.false_eq_true, ↓reduceIte]
    rw [show 2*x.toNat*2^F.q = 1 * V j by
      rw [mag, tiny_value tiny, Nat.one_mul, Nat.mul_comm 2 x.toNat, Nat.mul_assoc]
      rfl]
    exact round_exact F (by decide) (Nat.le_of_lt bounds.2)
  dsimp only [cvtdq2ps]
  rw [BitVec.toNat_ofNat, (double_exact pos tiny).2.1, cast,
    Nat.mod_eq_of_lt (Nat.lt_trans bounds.2 (by decide : F.inf < 2^32))]
  exact ⟨bounds.1, bounds.2, mag⟩

def lifted (x : Word) : Word :=
  if x.toNat < N then cvtdq2ps .rn (x + x) else x

def correction (x : Word) : Word :=
  if x.toNat < N then (75 : Word) <<< 23 else 0

def lane (x g : Word) : Word :=
  DirectIEEE.seed12 (lifted x) g + correction x

/-- Every selected operand for the estimate is positive and normal.
At least one admissible seed exists on each such lane. -/
theorem lifted_spec {x : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf) :
    N ≤ (lifted x).toNat ∧ (lifted x).toNat < F.inf ∧
    ∃ g, DirectIEEE.Seed (lifted x) g := by
  have bounds : N ≤ (lifted x).toNat ∧ (lifted x).toNat < F.inf := by
    unfold lifted
    split
    · rename_i tiny
      have h := conversion_exact pos tiny
      exact ⟨h.1, h.2.1⟩
    · exact ⟨by omega, fin⟩
  exact ⟨bounds.1, bounds.2, UnscaledCubic.seed_exists (by omega) bounds.2⟩

/-- The unbounded integer sum already equals the finite target word.
Consequently the final packed addition cannot wrap. -/
theorem restore_exact {x : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf) :
    direct (lifted x).toNat + (correction x).toNat = direct x.toNat := by
  unfold lifted correction
  by_cases tiny : x.toNat < N
  · rw [ite_eq_left tiny, ite_eq_left tiny]
    obtain ⟨lo, hi, mag⟩ := conversion_exact pos tiny
    exact (direct_scale (s := 75) pos fin (Nat.lt_of_lt_of_le (by decide) lo) hi mag).symm
  · rw [ite_eq_right tiny, ite_eq_right tiny, show (0 : Word).toNat = 0 from rfl, Nat.add_zero]

/-- All positive finite binary32 inputs, with the ordinary 1.5·2⁻¹²
relative error bound on the estimate of the selected operand. -/
theorem positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed (lifted x) g) :
    (lane x g).toNat = direct x.toNat := by
  obtain ⟨lo, hi, _⟩ := lifted_spec pos fin
  rw [lane, BitVec.toNat_add, UnscaledCubic.positive (by omega) hi seed, restore_exact pos fin]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (direct_correct pos fin).2.1 (by decide))

/-! ### Alternative lift by exact subtraction -/

open Fused

local notation "B" => (0x0c800000 : Nat)

/-- At 2⁻¹⁰² one unit in the last place is 2⁻¹²⁵. The added
fraction survives subtraction exactly as a normal binary32 word. -/
private theorem subtract {u : Nat} (pos : 0 < u) (tiny : u < N) (nan : Nat) :
    fsub F .rn nan (B+u) B = normalize u := by
  obtain ⟨_, fin, mag⟩ := normalize_spec pos (by change u < 0x7f800000; omega)
  rw [lift, ite_eq_left tiny, tiny_value tiny] at mag
  have bits : V (B+u) = (N+u)*2^24 := by
    rw [show B+u = 24*N + (N+u) by omega]
    exact (Unary32.cell (Or.inr (by omega)) (by omega)).1
  have first : Fused.read F (B+u) = .finite ↑((N+u)*2^24 : Nat) false := by
    have h : B+u < F.inf := by change _ < 0x7f800000; omega
    have hs := Nat.lt_trans h F.room
    simp [Fused.read, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs, Nat.ne_of_lt h,
      Nat.not_lt.mpr (Nat.le_of_lt h), show F.n = N from rfl, bits]
  have second : Fused.read F (B ^^^ F.sign) = .finite (-↑(N*2^24 : Nat)) true := rfl
  have eq : (↑((N+u)*2^24 : Nat) : Int) + -↑(N*2^24 : Nat) = ↑(V (normalize u)) := by
    rw [Nat.add_mul, Int.natCast_add, mag]
    omega
  rw [fsub, first, second, addExact, eq, Exact.scale, ← Int.natCast_mul]
  have nneg (v : Nat) : negative (↑v) false = false := by simp [negative]
  simp only [reduceCtorEq, ↓reduceIte, nneg, Bool.false_and, writeMode,
    Format.pack, roundMag, Bool.false_eq_true, Int.natAbs_natCast]
  rw [Nat.mul_comm]
  exact round_exact F (Nat.pow_pos (by decide)) (Nat.le_of_lt fin)

def subtracted (x : Word) : Word :=
  if x.toNat < N then sub32M .rn (x ||| 0x0c800000) 0x0c800000 else x

/-- Inserting the exponent and subtracting 2⁻¹⁰² gives the same
selected bits as lifting positive subnormals by multiplication by 2²⁴. -/
theorem subtracted_eq {x : Word} (pos : 0 < x.toNat) :
    subtracted x = DirectIEEE.lifted x := by
  by_cases tiny : x.toNat < N
  · have insert : (x ||| 0x0c800000).toNat = B+x.toNat := by
      rw [BitVec.toNat_or, Nat.or_comm, show (0x0c800000 : Word).toNat = 25 <<< 23 from rfl,
        ← Nat.shiftLeft_add_eq_or_of_lt (show x.toNat < 2^23 from tiny)]
      rfl
    have fin := (normalize_spec pos (by change x.toNat < 0x7f800000; omega)).2.1
    apply BitVec.eq_of_toNat_eq
    rw [DirectIEEE.lifted_eq pos, subtracted, ite_eq_left tiny, sub32M, BitVec.toNat_ofNat,
      insert, show (0x0c800000 : Word).toNat = B from rfl, subtract pos tiny,
      Nat.mod_eq_of_lt (Nat.lt_trans fin (by decide : F.inf < 2^32))]
  · rw [subtracted, DirectIEEE.lifted, ite_eq_right tiny, ite_eq_right tiny]

def subtractedLane (x g : Word) : Word :=
  DirectIEEE.seed12 (subtracted x) g + (if x.toNat < N then (12 : Word) <<< 23 else 0)

/-- This alternative keeps the original 12-unit exponent correction. -/
theorem subtracted_positive {x g : Word} (pos : 0 < x.toNat) (fin : x.toNat < F.inf)
    (seed : DirectIEEE.Seed (subtracted x) g) :
    (subtractedLane x g).toNat = direct x.toNat := by
  rw [subtracted_eq pos] at seed
  rw [subtractedLane, subtracted_eq pos]
  exact UnscaledCubic.lifted pos fin seed

end AsIf.FastLift
