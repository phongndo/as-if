import AsIf.Float.EFT
import AsIf.Optimizations.NVBlock
import AsIf.Optimizations.OddFMA

/-!
NVFP4 × Q8_0 scale product. The unsigned E4M3FN weight scale excludes
code 127. The nonnegative binary16 activation scale includes +0 and all
positive subnormals. The E2M1 payload uses half units, so its factor of
1/2 belongs in the scale product.

The observable is the binary32 word. Widening preserves half subnormals.
Both multiplications can use any IEEE rounding direction independently.
This does not model a conversion that flushes half inputs, instruction
selection, status flags, traps, the integer dot or accumulation.
-/

namespace AsIf.Optimizations.NVScale
open Format Grid IEEE754 NVBlock

set_option exponentiation.threshold 512

abbrev Half := Fin binary16.inf

/-- Normalize the seven subnormals at pack time. For a normal code the
bias adjustment is seven exponent steps with three fraction bits. -/
def tag (s : Scale) : BitVec 8 :=
  match s.val with
  | 0 => 0
  | 1 => 40
  | 2 => 48
  | 3 => 52
  | 4 => 56
  | 5 => 58
  | 6 => 60
  | 7 => 62
  | n => BitVec.ofNat 8 (n + 56)

/-- Runtime zero-extension and shift before reinterpretation as binary32. -/
def weightWord (s : Scale) : Nat :=
  ((tag s).zeroExtend 32 <<< 20).toNat

/-- 0x77800000 encodes 2¹¹². -/
def liftWord (mode : RMode) (nan : Nat) (d : Half) : Nat :=
  fmul binary32 mode nan (Odd.widen Odd.half nan d.val) 0x77800000

def product (liftMode mode : RMode) (nan : Nat) (s : Scale) (d : Half) : Nat :=
  fmul binary32 mode nan (weightWord s) (liftWord liftMode nan d)

/-- In units of 2⁻¹⁴⁹ the exact answer is the product of the two grid
counts shifted by 149 − 9 − 1 − 24 = 115. -/
def productUnits (s : Scale) (d : Half) : Nat :=
  value 8 s.val * value binary16.n d.val * 2^115

/-- A positive normal or +0, with exact value in 2⁻¹⁴⁹ units. -/
structure Encodes (word units : Nat) : Prop where
  finite : word < binary32.inf
  range : word = 0 ∨ binary32.n ≤ word
  exactValue : value binary32.n word = units

theorem Encodes.read {w v : Nat} (h : Encodes w v) :
    Fused.read binary32 w = .finite ↑v false := by
  have hs := Nat.lt_trans h.finite binary32.room
  simp [Fused.read, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs, Nat.ne_of_lt h.finite,
    Nat.not_lt.mpr (Nat.le_of_lt h.finite), h.exactValue]

theorem Encodes.word {w v : Nat} (h : Encodes w v) :
    w = round binary32 1 v := by
  rw [← h.exactValue]
  simpa only [Nat.one_mul] using
    (round_exact binary32 (by decide : 0 < 1) (Nat.le_of_lt h.finite)).symm

private theorem fields (s : Scale) : value 8 s.val = mant s * 2^shift s := by
  by_cases h : s.val < 8
  · simp [value, spacing, mant, shift, h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · simp [value, spacing, mant, shift, h, show s.val / 8 ≠ 0 by omega]

theorem scale_grid (s : Scale) : FP8MXFP4.e4m3Int512 s.val = (value 8 s.val : Int) := by
  rw [NVBlock.scale_exact, Int.shiftLeft_eq', fields, Int.natCast_mul]

/-- The shifted weight represents (scale/2) · 2⁻¹¹². Check the 127 input
codes directly against the independent binary grid, including the shift
in its actual word width. -/
theorem weight_exact (s : Scale) : Encodes (weightWord s) (value 8 s.val * 2^27) := by
  have table : ∀ t : Scale, weightWord t < binary32.inf ∧
      (weightWord t = 0 ∨ binary32.n ≤ weightWord t) ∧
      value binary32.n (weightWord t) = value 8 t.val * 2^27 := by decide +kernel
  exact ⟨(table s).1, (table s).2.1, (table s).2.2⟩

/-- Exact finite grid points are unchanged by directed rounding as well. -/
private theorem round_point (f : Format) (mode : RMode) {d w : Nat}
    (pos : 0 < d) (fin : w < f.inf) :
    roundMag f mode false d (d * value f.n w) = w := by
  have down : downD f d (d * value f.n w) = w := by
    obtain ⟨bound, cut⟩ := downD_correct f d (d * value f.n w)
    have := f.endpoint
    rcases Nat.lt_trichotomy (downD f d (d * value f.n w)) w with lt | eq | gt
    · have := (cut _ (by omega)).mpr (Nat.mul_le_mul_left _ (monotone f.nt lt))
      omega
    · exact eq
    · exact False.elim (Nat.not_le.mpr (scaled_increasing f pos (Nat.lt_succ_self w))
        ((cut w (by omega)).mp gt))
  have up : upD f d (d * value f.n w) = w := by
    obtain ⟨_, cut⟩ := upD_correct f pos (d * value f.n w)
    rcases Nat.lt_trichotomy (upD f d (d * value f.n w)) w with lt | eq | gt
    · have := (cut _ (Nat.lt_trans lt fin)).mpr (scaled_increasing f pos lt)
      omega
    · exact eq
    · exact False.elim (Nat.lt_irrefl _ ((cut w fin).mp gt))
  cases mode with
  | rn => exact round_exact f pos (Nat.le_of_lt fin)
  | rd | rz => exact down
  | ru => exact up

private theorem multiply (mode : RMode) (nan : Nat) {a b c x y z : Nat}
    (ha : Encodes a x) (hb : Encodes b y) (hc : Encodes c z)
    (eq : x * y = 2^binary32.q * z) :
    fmul binary32 mode nan a b = c := by
  have positive (v : Nat) : Fused.negative ↑v false = false := by simp [Fused.negative]
  rw [fmul, ha.read, hb.read, Fused.Exact.mul, positive, positive, Bool.xor_false,
    ← Int.natCast_mul]
  simp only [writeMode, positive, Int.natAbs_natCast, eq, ← hc.exactValue]
  exact round_point binary32 mode (Nat.two_pow_pos _) hc.finite

private theorem represent {v m e : Nat} (eq : v = m * 2^e)
    (small : m < 2 * binary32.n) (lo : 23 ≤ e) (hi : v ≤ value binary32.n binary32.last) :
    Encodes (round binary32 1 v) v := by
  obtain ⟨w, fin, hw⟩ := EFT.exists_code_of_mant binary32 small (s := e) (eq ▸ hi)
  rw [← eq] at hw
  have word : round binary32 1 v = w := by
    simpa only [Nat.one_mul, hw] using round_exact binary32 (by decide : 0 < 1) (Nat.le_of_lt fin)
  rw [word]
  refine ⟨fin, ?_, hw⟩
  by_cases zero : m = 0
  · left
    apply Nat.eq_zero_of_not_pos
    intro pos
    have h := increasing binary32.nt pos
    rw [hw, eq, zero, Nat.zero_mul] at h
    omega
  · right
    have low : value binary32.n binary32.n ≤ value binary32.n w := by
      rw [hw, eq]
      change 1 * 2^23 ≤ m * 2^e
      exact Nat.mul_le_mul (Nat.pos_of_ne_zero zero) (Nat.pow_le_pow_right Nat.zero_lt_two lo)
    exact Nat.le_of_not_gt fun lt => Nat.not_lt_of_le low (increasing binary32.nt lt)

/-- The half significand has at most eleven bits. Even including the
weight significand, the combined coefficient fits in fifteen bits. -/
private theorem half_times (d : Half) {v m e : Nat} (eq : v = m * 2^e)
    (hm : m ≤ 15) (lo : 23 ≤ e) (hi : v ≤ 2^237) :
    Encodes (round binary32 1 (v * value binary16.n d.val)) (v * value binary16.n d.val) := by
  have hd : Dyadic.mant binary16.n d.val ≤ 2047 := by
    change (if d.val / 1024 = 0 then 0 else 1024) + d.val % 1024 ≤ 2047
    split <;> omega
  apply represent (m := m * Dyadic.mant binary16.n d.val) (e := e + Dyadic.shift binary16.n d.val)
  · rw [eq, Dyadic.fields, Nat.pow_add]
    ac_rfl
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hm hd) (by decide)
  · omega
  · have last : d.val ≤ binary16.last := Nat.le_sub_one_of_lt d.isLt
    exact Nat.le_trans (Nat.mul_le_mul hi (monotone binary16.nt last)) (by decide)

theorem widen_exact (nan : Nat) (d : Half) :
    Encodes (Odd.widen Odd.half nan d.val) (2^125 * value binary16.n d.val) := by
  have hs := Nat.lt_trans d.isLt binary16.room
  simp only [Odd.widen, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs, decide_false,
    Nat.not_lt.mpr (Nat.le_of_lt d.isLt), Nat.ne_of_lt d.isLt, ↓reduceIte]
  exact half_times d (m := 1) (e := 125) (Nat.one_mul _).symm (by decide) (by decide) (by decide)

theorem lift_exact (mode : RMode) (nan : Nat) (d : Half) :
    Encodes (liftWord mode nan d) (2^237 * value binary16.n d.val) := by
  have factor : Encodes 0x77800000 (2^261) := ⟨by decide, .inr (by decide), by decide⟩
  have target := half_times d (v := 2^237) (m := 1) (e := 237) (Nat.one_mul _).symm
    (by decide) (by decide) (Nat.le_refl _)
  have eq := multiply mode nan (widen_exact nan d) factor target (by
    rw [Nat.mul_right_comm, ← Nat.mul_assoc]
    rfl)
  rw [liftWord, eq]
  exact target

/-- Even the largest half, 65504, lifts to a finite word in the top binade. -/
theorem lift_max (mode : RMode) (nan : Nat) :
    liftWord mode nan ⟨0x7bff, by decide⟩ = 0x7f7fe000 := by
  have top : Encodes 0x7f7fe000 (2^237 * value binary16.n 0x7bff) :=
    ⟨by decide, .inr (by decide), by decide⟩
  exact (lift_exact mode nan _).word.trans top.word.symm

private theorem weight_bound (s : Scale) : value 8 s.val ≤ 229376 :=
  monotone (n := 8) (by decide) (show s.val ≤ 126 by omega)

private theorem result_point (s : Scale) (d : Half) :
    Encodes (round binary32 1 (productUnits s d)) (productUnits s d) := by
  unfold productUnits
  rw [Nat.mul_right_comm]
  apply half_times d (m := mant s) (e := shift s + 115)
  · rw [fields, Nat.mul_assoc, Nat.pow_add]
  · exact mant_bound s
  · omega
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_bound s)) (by decide)

private theorem combine (mode : RMode) (nan : Nat) (s : Scale) (d : Half) {a b x y : Nat}
    (ha : Encodes a (value 8 s.val * 2^x))
    (hb : Encodes b (2^y * value binary16.n d.val)) (sum : x + y = 264) :
    fmul binary32 mode nan a b = round binary32 1 (productUnits s d) := by
  apply multiply mode nan ha hb (result_point s d)
  calc
    _ = value 8 s.val * value binary16.n d.val * (2^x * 2^y) := by ac_rfl
    _ = _ := by
      rw [← Nat.pow_add, sum, productUnits, Nat.mul_comm (2^binary32.q), Nat.mul_assoc _ (2^115)]
      rfl

theorem product_word (liftMode mode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    product liftMode mode nan s d = round binary32 1 (productUnits s d) :=
  combine mode nan s d (weight_exact s) (lift_exact liftMode nan d) rfl

theorem exact_product (liftMode mode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    Encodes (product liftMode mode nan s d) (productUnits s d) := by
  rw [product_word]
  exact result_point s d

/-- Read the result in terms of the original E4M3FN decoder. -/
theorem decoded (liftMode mode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    Fused.read binary32 (product liftMode mode nan s d) =
      .finite (FP8MXFP4.e4m3Int512 s.val * ↑(value binary16.n d.val) * 2^115) false := by
  rw [(exact_product liftMode mode nan s d).read, scale_grid, productUnits]
  simp

/-- Direct comparison with an ordinary, unshifted (weight scale)/2
multiplied by the widened activation, even in a different rounding mode. -/
theorem direct (liftMode mode refMode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    product liftMode mode nan s d =
      fmul binary32 refMode nan (round binary32 1 (value 8 s.val * 2^139))
        (Odd.widen Odd.half nan d.val) := by
  have w : Encodes (round binary32 1 (value 8 s.val * 2^139)) (value 8 s.val * 2^139) := by
    apply represent (m := mant s) (e := shift s + 139)
    · rw [fields, Nat.mul_assoc, Nat.pow_add]
    · exact Nat.lt_of_le_of_lt (mant_bound s) (by decide)
    · omega
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_bound s)) (by decide)
  rw [product_word, combine refMode nan s d w (widen_exact nan d) rfl]


/-! ### Use unmodified E4M3FN bytes and binary16 conversion

Shifting the original byte by seven positions divides the exact weight
scale by 256. The dot uses twice each E2M1 number. The residual factor
128 can be applied to the activation or deferred to the output. -/

def shifted (s : Scale) : Nat :=
  (((BitVec.ofNat 8 s.val).zeroExtend 16) <<< 7).toNat

theorem shifted_fields : ∀ s : Scale, shifted s < binary16.inf ∧
    value binary16.n (shifted s) = value 8 s.val * 2^7 := by decide +kernel

theorem shifted_exact (nan : Nat) (s : Scale) :
    Encodes (Odd.widen Odd.half nan (shifted s)) (value 8 s.val * 2^132) := by
  obtain ⟨fin, eq⟩ := shifted_fields s
  have h := widen_exact nan ⟨shifted s, fin⟩
  change Encodes _ (2^125 * value binary16.n (shifted s)) at h
  rw [eq, Nat.mul_left_comm, ← Nat.pow_add] at h
  exact h

def paired (mode : RMode) (nan : Nat) (s : Scale) (d : Half) : Nat :=
  fmul binary32 mode nan (Odd.widen Odd.half nan (shifted s))
    (Odd.widen Odd.half nan d.val)

/-- The direct multiplication with no rescaling is exact in every mode. -/
theorem paired_exact (mode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    Encodes (paired mode nan s d) (value 8 s.val * value binary16.n d.val * 2^108) := by
  have p : Encodes (round binary32 1 (value 8 s.val * value binary16.n d.val * 2^108))
      (value 8 s.val * value binary16.n d.val * 2^108) := by
    rw [Nat.mul_right_comm]
    apply half_times d (m := mant s) (e := shift s + 108)
    · rw [fields, Nat.mul_assoc, Nat.pow_add]
    · exact mant_bound s
    · omega
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_bound s)) (by decide)
  have eq := multiply mode nan (shifted_exact nan s) (widen_exact nan d) p (by
    calc
      _ = value 8 s.val * value binary16.n d.val * (2^132 * 2^125) := by ac_rfl
      _ = _ := by rw [Nat.mul_comm (2^binary32.q), Nat.mul_assoc _ (2^108)]; rfl)
  rw [paired, eq]
  exact p

/-- Compensating on the activation before multiplying already gives the
original product. The weighting, compensation and final multiplication
need not choose the same rounding mode. -/
theorem compensate (liftMode mode prodMode : RMode) (nan : Nat) (s : Scale) (d : Half) :
    fmul binary32 prodMode nan (Odd.widen Odd.half nan (shifted s))
      (fmul binary32 liftMode nan (Odd.widen Odd.half nan d.val) 0x43000000) =
    product mode mode nan s d := by
  have factor : Encodes 0x43000000 (2^156) := ⟨by decide, .inr (by decide), by decide⟩
  have p := half_times d (v := 2^132) (m := 1) (e := 132)
    (Nat.one_mul _).symm (by decide) (by decide) (by decide)
  have eq := multiply liftMode nan (widen_exact nan d) factor p (by
    rw [Nat.mul_right_comm, ← Nat.mul_assoc]
    rfl)
  rw [eq, product_word]
  exact combine prodMode nan s d (shifted_exact nan s) p rfl

end AsIf.Optimizations.NVScale
