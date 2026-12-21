import AsIf.Optimizations.OrderedMean
import AsIf.Optimizations.SignedDistance

/-!
Use a pair of binary64 fused multiply-adds and two conversions to
certify a signed sum. Both endpoint operations use ordinary nearest-even
rounding. An intermediate binary64 value is already a fixed point of
rounding to binary64. Monotonicity therefore suffices for containment.
-/

namespace AsIf.Optimizations.SignedGuard
open Format Grid IEEE754 EFT SignedDistance
open OrderedMean (count)
open Fused (negative)

set_option exponentiation.threshold 2304

private abbrev D := binary64
private abbrev S := binary32
private def denom := 2 ^ D.q
private def unit := 2 ^ 1022

private theorem scale_eq : denom = D.n * unit :=
  (Nat.pow_add 2 52 1022)

private theorem positive : 0 < denom := Nat.pow_pos (by decide)

variable {a b u v d : Nat} {xs ys : List Nat}

/-- Convert d to binary64 and multiply by exactly 2⁻⁵². -/
def coefficient (d : Nat) := fmul D .rn 0 (count d) 0x3cb0000000000000

/-- Conversion followed by multiplication by a binary power is
exact for the positive integer coefficients used by both guards. -/
theorem times_power {t k s : Nat} (ht : 0 < t) (limit : t < 2^53)
    (hk : k < D.inf) (power : value D.n k = 2^s) (small : t * 2^s ≤ 2^D.q) :
    fmul D .rn 0 (count t) k < D.inf ∧
      value D.n (fmul D .rn 0 (count t) k) = t * 2^s := by
  obtain ⟨_, hc, hv⟩ := OrderedMean.count_exact ht (Nat.le_of_lt limit)
  obtain ⟨w, hw, val⟩ := EFT.exists_code_of_mant D (m := t) (s := s)
    limit (Nat.le_trans small D.oneFinite)
  have eq : fmul D .rn 0 (count t) k = w := by
    rw [fmul_nonneg_rn D 0 hc hk, hv, power, Nat.mul_comm t, Nat.mul_assoc, ← val]
    exact round_exact D positive (Nat.le_of_lt hw)
  rw [eq]
  exact ⟨hw, val⟩

private theorem coeff (hd : 0 < d) (limit : d ≤ D.n) :
    coefficient d < D.inf ∧ value D.n (coefficient d) = d * unit :=
  times_power (s := 1022) hd (Nat.lt_of_le_of_lt limit (by decide))
    (by decide) (by decide +kernel)
    (Nat.le_trans (Nat.mul_le_mul_right unit limit) (Nat.le_of_eq scale_eq.symm))

private theorem cast_pack (s : Bool) (h : a ≤ D.inf) :
    f64ToF32Mode .rn (D.pack s a) = S.pack s (f64ToF32Mode .rn a) := by
  have ha := Nat.lt_of_le_of_lt h D.room
  have ⟨hm, hs⟩ := Format.packed s ha
  simp only [f64ToF32Mode, hm, hs, Nat.mod_eq_of_lt ha, decide_eq_false (Nat.not_le.mpr ha),
    Nat.not_lt.mpr h, ↓reduceIte, roundMag]
  split
  · simp [Format.pack]
  split <;> simp [Format.pack]

private def cast (n : Nat) := f64ToF32Mode .rn (round D denom n)

private theorem cast_bound (n : Nat) : cast n < S.sign :=
  Nat.lt_of_le_of_lt (OrderedMean.narrow_order (Nat.le_refl _)
    (round_correct D positive n).1).2 S.room

private theorem cast_order (h : a ≤ b) : cast a ≤ cast b :=
  (OrderedMean.narrow_order (round_mono D positive positive (Nat.mul_le_mul_left _ h))
    (round_correct D positive b).1).1

private theorem cast_zero : cast 0 = 0 := by
  have h : round D denom 0 = 0 := by
    simpa [value] using round_exact D positive (Nat.zero_le D.inf)
  rw [cast, h]
  simp [f64ToF32Mode, Nat.ne_of_lt D.pos, Nat.not_le.mpr (Nat.lt_trans D.pos D.room), Format.pack]

/-- Input in squared binary64 subnormal units. Keep both zero signs. -/
private def convert (z : Int) (flag : Bool) : Nat :=
  S.pack (negative z flag) (cast z.natAbs)

private theorem two_roundings (z : Int) (flag : Bool) :
    f64ToF32Mode .rn (writeMode D .rn 0 (.finite z flag)) = convert z flag :=
  cast_pack _ (round_correct D positive z.natAbs).1

private theorem fixed (ha : valid D a) :
    convert (signedVal D a * ↑denom) (decide (D.sign ≤ a)) = f64ToF32Mode .rn a := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words ha.1
  have h : m < D.inf := by
    have h := ha.2
    rwa [SignedDistance.magnitude, (Format.packed _ hm).1] at h
  rw [convert, signedVal_pack D s hm, (Format.packed _ hm).2, cast_pack s (Nat.le_of_lt h),
    cast, Int.natAbs_mul, Int.natAbs_natCast]
  have he : (if s then -(value D.n m : Int) else ↑(value D.n m)).natAbs = value D.n m := by
    cases s <;> simp
  rw [he, Nat.mul_comm, round_exact D positive (Nat.le_of_lt h)]
  have hp : (0 : Int) < ↑denom := by exact_mod_cast positive
  cases s
  · have hn := Int.mul_nonneg (Int.natCast_nonneg (value D.n m)) (Int.le_of_lt hp)
    simp [negative, Int.not_lt.mpr hn]
  · have hn := Int.mul_nonneg (Int.natCast_nonneg (value D.n m)) (Int.le_of_lt hp)
    simp [negative, Int.neg_mul]
    congr 1
    simp
    omega

/-- Agreeing nonzero endpoints avoid the signed-zero ambiguity. Only
the sign and magnitude of the final words need to be compared. -/
private theorem interval {l z h : Int} {p q r : Bool}
    (lo : l ≤ z) (hi : z ≤ h) (eq : convert l p = convert h r)
    (nz : convert l p % S.sign ≠ 0) :
    convert h r = convert z q := by
  obtain ⟨ml, sl⟩ := Format.packed (negative l p) (cast_bound l.natAbs)
  obtain ⟨mh, sh⟩ := Format.packed (negative h r) (cast_bound h.natAbs)
  unfold convert at *
  rw [ml] at nz
  rw [eq, mh] at ml
  rw [eq, sh] at sl
  have nonzero (x : Int) (ne : cast x.natAbs ≠ 0) : x ≠ 0 := by
    rintro rfl
    exact ne cast_zero
  have nl := nonzero l nz
  have nh := nonzero h (ml.symm ▸ nz)
  simp only [negative, nl, nh, decide_false, Bool.false_and, Bool.or_false] at sl
  have signs : h < 0 ↔ l < 0 := by
    simpa using congrArg (fun b => b = true) sl
  have negative_eq : negative h r = negative z q := by
    have hn : h < 0 ↔ z < 0 := by omega
    simp [negative, nh, show z ≠ 0 by omega, hn]
  rw [negative_eq]
  congr 1
  by_cases s : h < 0
  · exact Nat.le_antisymm (cast_order (by omega)) (Nat.le_trans (cast_order
      (show z.natAbs ≤ l.natAbs by omega)) (Nat.le_of_eq ml.symm))
  · exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq ml) (cast_order
      (show l.natAbs ≤ z.natAbs by omega))) (cast_order (by omega))

/-- Binary64 FMA followed by a binary32 conversion. -/
def fused (neg : Bool) (c u a : Nat) :=
  f64ToF32Mode .rn (fma D .rn 0 (D.pack neg c) u a)

def endpoint (neg : Bool) (d u a : Nat) := fused neg (coefficient d) u a

private theorem expand {c : Nat} (neg : Bool) (ha : valid D a) (hu : u < D.inf)
    (hc : c < D.inf) :
    let e : Int := ↑(value D.n c * value D.n u)
    ∃ flag, fused neg c u a =
      convert ((if neg then -e else e) + signedVal D a * ↑denom) flag := by
  have read : Fused.read D u = .finite ↑(value D.n u) false := by
    have hs := Nat.lt_trans hu D.room
    simp [Fused.read, Nat.mod_eq_of_lt hs, Nat.not_lt.mpr (Nat.le_of_lt hu),
      Nat.ne_of_lt hu, Nat.not_le.mpr hs]
  rw [fused, fma]
  simp only [Bool.false_eq_true, ↓reduceIte, Fused.read_pack neg (Nat.lt_trans hc D.room),
    Nat.not_lt.mpr (Nat.le_of_lt hc), Nat.ne_of_lt hc, read, read_finite_eq ha.1 ha.2,
    Fused.Exact.mul, Fused.Exact.scale, addExact, two_roundings]
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.natCast_mul,
    denom] <;> exact ⟨_, rfl⟩

/-- An endpoint can use a separate multiplication instead of an FMA.
The two endpoints need not use the same instruction sequence. -/
def edge (contract neg : Bool) (c u a : Nat) :=
  if contract then fused neg c u a else
    f64ToF32Mode .rn (fadd D .rn 0 a (D.pack neg (fmul D .rn 0 c u)))

private def Span (a b : Nat) (neg : Bool) (out : Nat) : Prop :=
  ∃ e, denom * (signedVal D a - signedVal D b).natAbs ≤ e ∧
    ∃ flag, out = convert ((if neg then -(e : Int) else e) + signedVal D a * ↑denom) flag

private theorem endpoints {l h : Nat} (hb : valid D b)
    (low : Span a b true l) (high : Span a b false h) (eq : l = h) (nz : l % S.sign ≠ 0) :
    h = f64ToF32Mode .rn b := by
  obtain ⟨x, bx, _, rfl⟩ := low
  obtain ⟨y, by', _, rfl⟩ := high
  rw [Nat.mul_comm denom, ← Int.natAbs_natCast (n := denom),
    ← Int.natAbs_mul, Int.sub_mul] at bx by'
  rw [← fixed hb]
  simp only [Bool.false_eq_true, ↓reduceIte] at eq nz ⊢
  exact interval (by omega) (by omega) eq nz

private theorem separate {r : Nat} (neg : Bool) (ha : valid D a) (hr : r < D.inf)
    (bound : (signedVal D a - signedVal D b).natAbs ≤ value D.n r) :
    Span a b neg (f64ToF32Mode .rn (fadd D .rn 0 a (D.pack neg r))) := by
  refine ⟨value D.n r * denom, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ bound
  rw [fadd]
  simp only [Fused.read_pack neg (Nat.lt_trans hr D.room), Nat.not_lt.mpr (Nat.le_of_lt hr),
    Nat.ne_of_lt hr, ↓reduceIte, read_finite_eq ha.1 ha.2, Fused.Exact.scale,
    addExact, two_roundings, Int.add_mul, Int.natCast_mul, denom]
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul] <;>
    rw [Int.add_comm] <;> exact ⟨_, rfl⟩

/-- An upper bound supplied in factored form. The product need not
be representable. Each endpoint uses one FMA with no intermediate
rounding of the product. -/
theorem guarded {c : Nat} (ha : valid D a) (hb : valid D b)
    (hu : u < D.inf) (hc : c < D.inf)
    (bound : 2^D.q * (signedVal D a - signedVal D b).natAbs ≤ value D.n c * value D.n u)
    (eq : fused true c u a = fused false c u a) (nz : fused true c u a % S.sign ≠ 0) :
    fused false c u a = f64ToF32Mode .rn b := by
  exact endpoints hb ⟨_, bound, expand true ha hu hc⟩ ⟨_, bound, expand false ha hu hc⟩ eq nz

/-- In addition to the bound on the exact product, we need a bound
on the rounded product. The former alone would be insufficient. -/
structure Certificate (a b c u : Nat) : Prop where
  ha : valid D a
  hb : valid D b
  hc : c < D.inf
  hu : u < D.inf
  exact : 2^D.q * (signedVal D a - signedVal D b).natAbs ≤ value D.n c * value D.n u
  finite : fmul D .rn 0 c u < D.inf
  rounded : (signedVal D a - signedVal D b).natAbs ≤ value D.n (fmul D .rn 0 c u)

variable {c w : Nat}

/-- The mathematical radius is V(c) V(u) / 2^1074 = d V(w) / 2^52
in binary64 subnormal units. A representable lower bound for this
radius encloses the entire gap, even if the multiplication rounds down. -/
theorem certify (ha : valid D a) (hb : valid D b) (hc : c < D.inf) (hu : u < D.inf)
    (normal : D.n ≤ w) (limit : d ≤ D.n) (safe : w+d < D.inf)
    (diff : (signedVal D a - signedVal D b).natAbs ≤ rise D.n w d)
    (product : value D.n c * value D.n u = 2^1022 * (d * value D.n w)) :
    Certificate a b c u := by
  obtain ⟨k, hk, val⟩ := rise_exact D normal limit safe
  have lower : denom * rise D.n w d ≤ value D.n c * value D.n u := by
    rw [product, scale_eq, Nat.mul_comm D.n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (rise_relative D.nt normal limit)
  have upper : value D.n c * value D.n u ≤ denom * value D.n w := by
    rw [product, scale_eq, Nat.mul_comm D.n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ limit)
  refine ⟨ha, hb, hc, hu, Nat.le_trans (Nat.mul_le_mul_left _ diff) lower, ?_, ?_⟩
  · have le := round_mono D positive positive (Nat.mul_le_mul_left denom upper)
    rw [round_exact D positive (show w ≤ D.inf by omega)] at le
    rw [fmul_nonneg_rn D 0 hc hu]
    exact Nat.lt_of_le_of_lt le (by omega)
  · rw [← val] at lower
    have le := round_mono D positive positive (Nat.mul_le_mul_left denom lower)
    rw [round_exact D positive (Nat.le_of_lt hk)] at le
    rw [fmul_nonneg_rn D 0 hc hu]
    exact Nat.le_trans (val.symm ▸ diff) (monotone D.nt le)

private theorem Certificate.span (h : Certificate a b c u) (contract neg : Bool) :
    Span a b neg (edge contract neg c u a) := by
  cases contract
  · exact separate neg h.ha h.finite h.rounded
  · exact ⟨_, h.exact, expand neg h.ha h.hu h.hc⟩

/-- Equality of the endpoints certifies both the returned word and
the conversion of the speculative accumulator. The latter covers
a compiler keeping the original narrowing instruction at loop exit. -/
theorem Certificate.agree (h : Certificate a b c u) {l r : Bool}
    (eq : edge l true c u a = edge r false c u a)
    (nz : edge l true c u a % S.sign ≠ 0) :
    edge r false c u a = f64ToF32Mode .rn b ∧
    f64ToF32Mode .rn a = f64ToF32Mode .rn b := by
  have same := endpoints h.hb (h.span l true) (h.span r false) eq nz
  have refl : Certificate a a c u :=
    ⟨h.ha, h.ha, h.hc, h.hu, by simp, h.finite, by simp⟩
  exact ⟨same, (endpoints h.ha (refl.span l true) (refl.span r false) eq nz).symm.trans same⟩

theorem Certificate.fma (h : Certificate a b c u)
    (eq : fused true c u a = fused false c u a) (nz : fused true c u a % S.sign ≠ 0) :
    fused false c u a = f64ToF32Mode .rn b :=
  guarded h.ha h.hb h.hu h.hc h.exact eq nz

/-- The low uncontracted endpoint is a binary64 subtraction of the
single rounded product, with the sign bit flipped even for +0. -/
theorem subtract {r : Nat} (hr : r < D.inf) :
    fadd D .rn 0 a (D.pack true r) = fsub D .rn 0 a r := by
  have h : r < 2^63 := Nat.lt_trans hr D.room
  have hi := Nat.xor_div_two_pow (a := r) (b := 2^63) (n := 63)
  have lo := Nat.xor_mod_two_pow (a := r) (b := 2^63) (n := 63)
  rw [Nat.div_eq_of_lt h, Nat.div_self (by decide), Nat.zero_xor] at hi
  rw [Nat.mod_self, Nat.xor_zero, Nat.mod_eq_of_lt h] at lo
  have eq : D.pack true r = r ^^^ D.sign := by
    change 2^63 + r = r ^^^ 2^63
    omega
  rw [eq]
  rfl

theorem prepare {zs : List Nat} {t : Nat}
    (input : ∀ x ∈ xs, valid D x) (perm : xs.Perm ys)
    (speculation : Tree D ys a t) (order : (xs.map (magnitude D)).Perm zs)
    (magnitudes : OrderDistance.Sum D zs u) (normal : D.n ≤ u)
    (pos : 0 < xs.length-1) (limit : xs.length-1 ≤ D.n)
    (safe : u + (xs.length-1) < D.inf) :
    Certificate a (xs.foldl (fadd D .rn 0) 0) (coefficient (xs.length-1)) u := by
  have bound := SignedDistance.distance speculation (serial input) magnitudes
    perm.symm ((perm.symm.map _).trans order) (by rwa [← perm.length_eq])
  rw [← perm.length_eq] at bound
  obtain ⟨ha, hb, diff⟩ := bound
  obtain ⟨hc, val⟩ := coeff pos limit
  refine certify ha hb hc (by omega) normal limit safe diff ?_
  rw [val, Nat.mul_comm _ unit, Nat.mul_assoc]
  rfl
/-- The speculative sum and its magnitude companion feed two endpoint
instructions. A zero, subnormal companion, unsafe count, near-overflow
sum or ambiguous pair selects the original ordered fold. -/
def run (xs : List Nat) (a u : Nat) : Nat :=
  let d := xs.length-1
  let lo := endpoint true d u a
  let hi := endpoint false d u a
  if 32 ≤ xs.length ∧ xs.length < 2^32 ∧ D.n ≤ u ∧ u < D.inf - d ∧
      lo = hi ∧ lo % S.sign ≠ 0 then hi
  else f64ToF32Mode .rn (xs.foldl (fadd D .rn 0) 0)

/-- Preserve the final binary32 word of a left-to-right binary64
sum of finite terms. The tree and the fold can have different orders.
No requirement on sign, cancellation or intermediate exactness. -/
theorem independent {zs : List Nat} {w : Nat} (input : ∀ x ∈ xs, valid D x) (perm : xs.Perm ys)
    (speculation : Tree D ys a w) (order : (xs.map (magnitude D)).Perm zs)
    (magnitudes : OrderDistance.Sum D zs u) :
    run xs a u = f64ToF32Mode .rn (xs.foldl (fadd D .rn 0) 0) := by
  unfold run
  dsimp only
  split
  · rename_i guard
    obtain ⟨len, cap, normal, finite, eq, nz⟩ := guard
    have positive : 0 < xs.length - 1 := by omega
    have small : xs.length - 1 ≤ D.n := by
      change xs.length - 1 ≤ 2^52
      omega
    have h := prepare input perm speculation order magnitudes normal positive small (by omega)
    unfold endpoint at eq nz ⊢
    exact h.fma eq nz
  · rfl

/-- The special case where both speculative accumulators are updated
together and use the same shuffles. -/
theorem correct (input : ∀ x ∈ xs, valid D x) (perm : xs.Perm ys)
    (speculation : Tree D ys a u) :
    run xs a u = f64ToF32Mode .rn (xs.foldl (fadd D .rn 0) 0) :=
  independent input perm speculation (perm.map _) speculation.unsigned

namespace Witness

/-- This quadruple uses the actual 32-term coefficient. An exact
radius equal to |a−b| does *not* on its own justify a split guard.
The two split endpoints narrow to infinity but b is finite in binary32.
The grid bound fails, so this cannot be a summation counterexample. -/
theorem rounded_overflow :
    let a := 0x4b37400000000018
    let b := 0x47e8000000000000
    let u := 0x4e28000000000018
    let c := coefficient 31
    let gap := (signedVal D a - signedVal D b).natAbs
    c = 0x3cff000000000000 ∧
    2^D.q * gap = value D.n c * value D.n u ∧
    rise D.n u 31 < gap ∧
    edge false true c u a = S.inf ∧ edge false false c u a = S.inf ∧
    edge true true c u a = 0x7f400000 ∧ f64ToF32Mode .rn b = 0x7f400000 := by
  decide +kernel

/-- Two real guard decisions from the 32-term test rows. Both
policies preserve the observable word, but can disagree in either
direction on whether to replay. -/
theorem decision :
    let c := coefficient 31
    let a := 0x3ff0000010000022
    let u := 0x3ff14a5294a5294a
    let b := 0x3ff0000030000023
    let v := 0x3ff25294a5294a53
    edge true true c u a = 0x3f800001 ∧ edge true false c u a = 0x3f800001 ∧
    edge false true c u a = 0x3f800000 ∧ edge false false c u a = 0x3f800001 ∧
    edge true true c v b = 0x3f800001 ∧ edge true false c v b = 0x3f800002 ∧
    edge false true c v b = 0x3f800002 ∧ edge false false c v b = 0x3f800002 := by
  decide +kernel

end Witness

end AsIf.Optimizations.SignedGuard
