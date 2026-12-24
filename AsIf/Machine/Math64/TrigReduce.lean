import AsIf.Machine.Convert
import AsIf.Machine.Math64.TrigFloat
import AsIf.Machine.Proof
import AsIf.Math64.TrigReduce

/-!
What the proofs about `asif_m64_quarter_turns` on both machines share: the conversion of an unsigned
integer in two halves, the shifts of the table, and the source with words of 64 bits only.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range Grid

set_option exponentiation.threshold 4000

/-! ### Conversions -/

theorem i2d_eq (a : W64) : (Un.i2d 64).eval a = i64d a := by
  unfold Un.eval
  dsimp only
  rw [BitVec.setWidth_eq]
  rfl

theorem u2d_eq (a : W64) : (Un.u2d 64).eval a = u64d a := by
  unfold Un.eval
  dsimp only
  rw [BitVec.setWidth_eq]
  rfl

/-- The signed conversion of a number below `2^63`. -/
theorem i2d_high (a : W64) : (Un.i2d 64).eval (a >>> 32) = u64d (a >>> 32) := by
  have l : (a >>> 32).toNat < 2^63 := by
    have := a.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [i2d_eq]
  unfold i64d u64d
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]

/-- One word for each number that is not zero. -/
theorem rounds_unique {z : Int} {d : Nat} {a b : W64} (ha : Rounds z d a) (hb : Rounds z d b)
    (h : z ≠ 0) : a = b := by
  obtain ⟨-, s, ha⟩ := ha
  obtain ⟨-, t, hb⟩ := hb
  apply BitVec.eq_of_toNat_eq
  rw [ha, hb]
  congr 1
  unfold Fused.negative
  rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-- `(2^e + n) - 2^e`, where `n` is in the significand of a number near `2^e`. -/
theorem half_exact {n c s : Nat} {w o : W64} (hn : n < 2^32) (hw : w.toNat = c * 2^52 + n)
    (ho : o.toNat = c * 2^52) (hc : c < 2047) (c1 : c = 1075 + s) :
    Float64.finite (dsub w o) ∧ Float64.val (dsub w o) = (n * 2^s : Nat) * 2^1074 := by
  have kw : key w = (c * 2^52 + n : Nat) := by rw [key_eq, ite_eq_right (by omega)]; omega
  have ko : key o = (c * 2^52 : Nat) := by rw [key_eq, ite_eq_right (by omega)]; omega
  have fw : Float64.finite w := finite_iff.mpr (by
    change (-0x7ff0000000000000 : Int) < _ ∧ _ < (0x7ff0000000000000 : Int); omega)
  have fo : Float64.finite o := finite_iff.mpr (by
    change (-0x7ff0000000000000 : Int) < _ ∧ _ < (0x7ff0000000000000 : Int); omega)
  have big (n : Nat) (hn : n < 2^52) :
      Range.num (c * 2^52 + n : Nat) = ((2^52 + n) * 2^s * 2^1074 : Nat) := by
    rw [num_nat]
    congr 1
    unfold mag
    rw [show (c * 2^52 + n) / 2^52 = c by omega, show (c * 2^52 + n) % 2^52 = n by omega,
      show Nat.beq c 0 = false from (by
        cases h : Nat.beq c 0 with
        | false => rfl
        | true => have := Nat.eq_of_beq_eq_true h; omega), Bool.cond_false,
      show c - 1 = s + 1074 by omega, Nat.pow_add, Nat.mul_assoc]
  have r := dsub_rounds fw fo
  have z : Float64.val w - Float64.val o = (n * 2^s : Nat) * 2^1074 := by
    have h0 := big 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [val_key, val_key, kw, ko, big n (by omega), h0, Nat.add_mul, Nat.add_mul]
    generalize 2^s = p
    generalize e : (2:Nat)^1074 = q
    have : (2:Int)^1074 = q := by rw [← e, Int.natCast_pow]; rfl
    rw [this]
    simp only [Nat.add_zero, Int.natCast_add, Int.natCast_mul]
    omega
  rw [z] at r
  obtain ⟨i, hi, v⟩ := EFT.exists_code_of_mant Float64.F (m := n) (s := s + 1074)
    (by change n < 2^53; omega) (by
      have top : value Float64.F.n (Float64.F.inf-1) = (2^53-1)*2^2045 := by decide +kernel
      rw [top]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  change i < 0x7ff0000000000000 at hi
  rw [← mag_eq] at v
  have e : Range.num i = (n * 2^s : Nat) * 2^1074 := by
    rw [num_nat, v, Nat.pow_add, ← Nat.mul_assoc, Int.natCast_mul (n * 2^s), Int.natCast_pow]; rfl
  have k := r.exact (k := i) (by change (-0x7ff0000000000000 : Int) < _; omega)
    (by change _ < (0x7ff0000000000000 : Int); omega) e
  refine ⟨finite_iff.mpr ?_, by rw [val_key, k, e]⟩
  change (-0x7ff0000000000000 : Int) < _ ∧ _ < (0x7ff0000000000000 : Int)
  omega

/-- x86-64 without AVX-512 converts the halves of an unsigned word and adds them with one
rounding. -/
theorem u64d_halves (x : W64) :
    dadd (dsub (x >>> 32 ||| 0x4530000000000000#64) 0x4530000000000000#64)
      (dsub (up (lo x) ||| 0x4330000000000000#64) 0x4330000000000000#64) = u64d x := by
  by_cases z : x = 0#64
  · rw [z]; decide +kernel
  have join (a : W64) (c : Nat) (ha : a.toNat < 2^32) (hc : c < 2048) :
      (a ||| BitVec.ofNat 64 (c * 2^52)).toNat = c * 2^52 + a.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  have lx := x.isLt
  have h1 : (x >>> 32).toNat = x.toNat / 2^32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h0 : (up (lo x)).toNat = x.toNat % 2^32 := by rw [toNat_up, lo_toNat]
  obtain ⟨f1, v1⟩ := half_exact (n := x.toNat / 2^32) (c := 1107) (s := 32) (by omega)
    ((join (x >>> 32) 1107 (by omega) (by decide)).trans (by rw [h1]))
    (show (0x4530000000000000#64).toNat = _ from rfl) (by decide) rfl
  obtain ⟨f0, v0⟩ := half_exact (n := x.toNat % 2^32) (c := 1075) (s := 0) (by omega)
    ((join (up (lo x)) 1075 (by omega) (by decide)).trans (by rw [h0]))
    (show (0x4330000000000000#64).toNat = _ from rfl) (by decide) rfl
  have r := dadd_rounds f1 f0
  rw [show (x >>> 32 ||| BitVec.ofNat 64 (1107 * 2^52)) =
      x >>> 32 ||| 0x4530000000000000#64 from rfl,
    show (up (lo x) ||| BitVec.ofNat 64 (1075 * 2^52)) =
      up (lo x) ||| 0x4330000000000000#64 from rfl]
    at *
  have s : ((x.toNat / 2^32 * 2^32 : Nat) : Int) * 2^1074 + ((x.toNat % 2^32 * 2^0 : Nat) : Int) *
      2^1074 = (x.toNat : Int) * 2^1074 := by
    rw [← Int.add_mul]; congr 1; omega
  rw [v1, v0, s] at r
  refine rounds_unique r (integer_rounds _ false) ?_
  have : x.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  exact Int.mul_ne_zero (by omega) (Int.ne_of_gt two1074)

/-! ### The words of the table -/

/-- What `asif_m64_turn_bits` reads for the row `i` and the amount `p % 64`, from the two
entries. -/
def turnWord (a b : W64) (p : W) : W64 :=
  a <<< (p.toNat % 64) ||| b >>> 1 >>> (63 - p.toNat % 64)

theorem turn_bits_eq (i p : W) : asif_m64_turn_bits i (urem p 64#32) =
    turnWord (get ASIF_M64_TWO_OVER_PI i) (get ASIF_M64_TWO_OVER_PI (i + 1#32)) p := by
  have e : (urem p 64#32).toNat = p.toNat % 64 := BitVec.toNat_umod
  have f : (63#32 - urem p 64#32).toNat = 63 - p.toNat % 64 := by
    rw [BitVec.toNat_sub, e, show (63#32).toNat = 63 from rfl]; omega
  unfold asif_m64_turn_bits turnWord
  rw [e, f]

/-! ### The source with words of 64 bits -/

/-- The words of the product, for the three words of the table. -/
def low (m w0 : W64) : W64 := m * w0
def middle (m w1 w0 : W64) : W64 := m * w1 + mulhu m w0
def high (m w2 w1 w0 : W64) : W64 :=
  m * w2 + (mulhu m w1 + bit64 (carryOut (m * w1) (mulhu m w0) false))

theorem turnWord_fold (a b : W64) (p : W) :
    a <<< (p.toNat % 64) ||| b >>> 1 >>> (63 - p.toNat % 64) = turnWord a b p := rfl

/-- The shift counts of AArch64. -/
theorem count_left (u : W64) : (u >>> 52 + 0xfffffc4b#64).toNat % 64 =
    (lo (u >>> 52) - 949#32).toNat % 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_sub, lo_toNat,
    show (0xfffffc4b#64).toNat = 0xfffffc4b from rfl,
    show (949#32).toNat = 949 from rfl]
  omega

theorem count_right (p : W) : (p &&& 63#32 ^^^ 63#32).toNat % 64 = 63 - p.toNat % 64 := by
  have h : ∀ i < 64, (i ^^^ 63) % 64 = 63 - i := by decide
  rw [BitVec.toNat_xor, BitVec.toNat_and, show (63#32).toNat = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h _ (Nat.mod_lt _ (by decide))

/-- The significand with a sum in the place of the or. -/
theorem significand (u : W64) : (u &&& 0xfffffffffffff#64) + 0x10000000000000#64 =
    (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and,
    show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x10000000000000#64).toNat = 1 <<< 52 from rfl, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega

theorem mulhu_comm (a b : W64) : mulhu a b = mulhu b a := by
  unfold mulhu; rw [Nat.mul_comm]

/-- The product as both programs compute it. -/
theorem words_eq (m w2 w1 w0 : W64) : w0 * m = low m w0 ∧ w1 * m + mulhu w0 m = middle m w1 w0 ∧
    w2 * m + mulhu w1 m + bit64 (carryOut (w1 * m) (mulhu w0 m) false) = high m w2 w1 w0 := by
  unfold low middle high
  rw [BitVec.mul_comm w0, BitVec.mul_comm w1, BitVec.mul_comm w2, mulhu_comm w0, mulhu_comm w1,
    BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- The row of the table for the exponent of `u`. -/
theorem turn_row {u : W64} (h0 : 0x3b50000000000000 ≤ u.toNat) (h1 : u.toNat < 0x7ff0000000000000) :
    ((lo (u >>> 52) - 949#32) >>> 6).toNat < 18 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, lo_toNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (949#32).toNat = 949 from rfl]
  omega

theorem quarter_turns_words (cosine : W) (u : W64) :
    let m := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
    let p := lo (u >>> 52) - 949#32
    let T0 := turnWord (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 0#32))
      (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 1#32)) p
    let T1 := turnWord (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 1#32))
      (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 2#32)) p
    let T2 := turnWord (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 2#32))
      (get ASIF_M64_TWO_OVER_PI (p >>> 6 + 3#32)) p
    asif_m64_quarter_turns cosine u = TrigReduce.finish cosine (high m T0 T1 T2)
      (middle m T1 T2) (low m T2) := by
  intro m p T0 T1 T2
  have hp : udiv p 64#32 = p >>> 6 := udiv_6432 p
  have key : ∀ w2 w1 w0 : W64,
      let b : W128 := (BitVec.setWidth 128 m) * (BitVec.setWidth 128 w0)
      let c : W128 := (BitVec.setWidth 128 m) * (BitVec.setWidth 128 w1) +
        BitVec.setWidth 128 (BitVec.setWidth 64 (b >>> 64))
      (m * w2 + BitVec.setWidth 64 (c >>> 64) = high m w2 w1 w0 ∧
        BitVec.setWidth 64 c = middle m w1 w0) ∧ BitVec.setWidth 64 b = low m w0 := by
    intro w2 w1 w0 b c
    have eb : b = wide (mulhu m w0) (m * w0) := by
      simp only [b, wide_zext, wide_mul_zext]
    have ec : c = wide (mulhu m w1 + 0#64 + bit64 (carryOut (m * w1) (mulhu m w0) false))
        (m * w1 + mulhu m w0) := by
      simp only [c, eb, wide_high, wide_zext, wide_mul_zext, wide_add]
    rw [eb, ec, wide_high, wide_low, wide_low, BitVec.add_zero]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  obtain ⟨⟨h2, h1⟩, h0⟩ := key T0 T1 T2
  rw [← h2, ← h1, ← h0]
  have t0 : T0 = asif_m64_turn_bits (udiv p 64#32) (urem p 64#32) := by
    rw [turn_bits_eq, hp]; simp only [T0, BitVec.add_zero]
  have t1 : T1 = asif_m64_turn_bits (udiv p 64#32 + 1#32) (urem p 64#32) := by
    rw [turn_bits_eq, hp, BitVec.add_assoc]; rfl
  have t2 : T2 = asif_m64_turn_bits (udiv p 64#32 + 2#32) (urem p 64#32) := by
    rw [turn_bits_eq, hp, BitVec.add_assoc]; rfl
  rw [t0, t1, t2]
  rfl

/-- The low bits of a sum, from words with any upper half. -/
theorem low_bits {a x : W64} {s : W} {n : Nat} (hn : n ≤ 32) (h : lo a = s) :
    (a + x) &&& BitVec.ofNat 64 (2^n - 1) = up ((lo x + s) &&& BitVec.ofNat 32 (2^n - 1)) := by
  have p : 2^n ≤ 2^32 := Nat.pow_le_pow_right (by decide) hn
  have p0 : 0 < 2^n := Nat.pow_pos (by decide)
  have d : 2^n ∣ 2^32 := Nat.pow_dvd_pow 2 hn
  have d' : 2^n ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2^n - 1) (by omega), Nat.mod_eq_of_lt (a := 2^n - 1) (by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
    BitVec.toNat_add, ← h, lo_toNat, lo_toNat, Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d',
    Nat.add_mod (_ % 2^32), Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d, ← Nat.add_mod,
    Nat.add_comm]

theorem low_bit {a x : W64} {s : W} (h : lo a = s) :
    (a + x) &&& 1#64 = up ((lo x + s) &&& 1#32) := low_bits (n := 1) (by decide) h

/-- The same two bits in the upper half of a result. -/
theorem two_high {a x : W64} {s : W} (h : lo a = s) :
    (a + x) <<< 32 &&& 0x300000000#64 = up ((lo x + s) &&& 3#32) <<< 32 := by
  rw [← low_bits (n := 2) (by decide) h, BitVec.shiftLeft_and_distrib]
  rfl

/-- The mask of the flip. -/
theorem flip_eq (q : W) : cond ((q &&& 1#32) != 0#32) 0xffffffffffffffff#64 0#64 =
    0#64 - up (q &&& 1#32) := by
  have e : (q &&& 1#32) = 0#32 ∨ (q &&& 1#32) = 1#32 := by
    have : (q &&& 1#32).toNat = q.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#32).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rcases Nat.mod_two_eq_zero_or_one q.toNat with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (this.trans h))
    · exact .inr (BitVec.eq_of_toNat_eq (this.trans h))
  rcases e with e | e <;> rw [e] <;> rfl

/-- The nearest multiple of `2^54`, for a number below `2^62`. -/
theorem nearest_row (t : W64) (h : t.toNat < 2^62) :
    ((t + 0x20000000000000#64) >>> 54) <<< 54 = t + 0x20000000000000#64 &&& 0x7fc0000000000000#64 ∧
      up (lo ((t + 0x20000000000000#64) >>> 54)) = (t + 0x20000000000000#64) >>> 54 := by
  have e : (t + 0x20000000000000#64).toNat = t.toNat + 2^53 := by
    rw [BitVec.toNat_add, show (0x20000000000000#64).toNat = 2^53 from rfl]; omega
  constructor
  · have m : ∀ i < 64, (0x7fc0000000000000#64).getLsbD i =
        (decide (54 ≤ i) && decide (i < 63)) := by
      decide
    have hb : (t + 0x20000000000000#64).getLsbD 63 = false := by
      rw [BitVec.getLsbD, e]; exact Nat.testBit_lt_two_pow (by omega)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, m i hi]
    by_cases c : i < 54
    · simp [c, show ¬ 54 ≤ i by omega]
    · rw [show 54 + (i - 54) = i by omega]
      by_cases d : i = 63
      · subst d; rw [hb]; simp
      · simp [c, hi, show 54 ≤ i by omega, show i < 63 by omega]
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_up, lo_toNat, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]
    omega

/-- The two sums of the last part, as both programs compute them. -/
theorem radians_eq (i k l : W64) : TrigReduce.radians i k l =
    let I := dmul (i64d i) 0x3c10000000000000#64
    let K := dmul (u64d k) 0x3a10000000000000#64
    let L := dadd (dadd K (dsub I (dadd I K))) (dmul (u64d l) 0x3610000000000000#64)
    let S := dadd (dadd I K) L
    let h := asif_m64_two_prod S 0x3ff921fb54442d18#64
    ⟨h.hi, dfma S 0x3c91a62633145c07#64
      (dfma (dadd L (dsub (dadd I K) S)) 0x3ff921fb54442d18#64 h.lo)⟩ := by
  have pk : dmul (u64d k) 0x3a10000000000000#64 ≠ minus0 :=
    ne_minus0 (dmul_plus (u64d_plus k) (by decide))
  have pl : dmul (u64d l) 0x3610000000000000#64 ≠ minus0 :=
    ne_minus0 (dmul_plus (u64d_plus l) (by decide))
  unfold TrigReduce.radians asif_m64_fast_two_sum
  dsimp only
  rw [flip_sub pk, flip_sub (dadd_ne _ pl)]

/-- The bits below the quarter. -/
theorem masked (x : W64) : (x &&& 0x3fffffffffffffff#64).toNat < 2^62 := by
  rw [BitVec.toNat_and, show (0x3fffffffffffffff#64).toNat = 2^62 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- The last part of the source, with `j` and `q` apart. -/
theorem finish_parts (cosine : W) (t c b : W64) :
    let q := lo (t >>> 62) + cosine
    let f := 0#64 - up (q &&& 1#32)
    let t2 := (t ^^^ f) &&& 0x3fffffffffffffff#64
    TrigReduce.finish cosine t c b =
      ⟨TrigReduce.radians (t2 - (t2 + 0x20000000000000#64 &&& 0x7fc0000000000000#64))
        ((c ^^^ f) >>> 32) (((c ^^^ f) <<< 32) ||| ((b ^^^ f) >>> 32)),
        lo ((t2 + 0x20000000000000#64) >>> 54), q &&& 3#32⟩ := by
  intro q f t2
  have hf : cond ((q &&& 1#32) != 0#32) 0xffffffffffffffff#64 0#64 = f := flip_eq q
  rw [← (nearest_row t2 (masked _)).1]
  unfold TrigReduce.finish
  dsimp only
  rw [show BitVec.setWidth 32 (t >>> 62) + cosine = q from rfl, hf]
  rfl

/-- The last part of the source, as the programs for the CPUs compute it. -/
theorem finish_words (cosine : W) (t c b : W64) :
    let q := lo (t >>> 62) + cosine
    let f := 0#64 - up (q &&& 1#32)
    let t2 := (t ^^^ f) &&& 0x3fffffffffffffff#64
    let s := TrigReduce.finish cosine t c b
    s.r = TrigReduce.radians (t2 - (t2 + 0x20000000000000#64 &&& 0x7fc0000000000000#64))
        ((c ^^^ f) >>> 32) (((c ^^^ f) <<< 32) ||| ((b ^^^ f) >>> 32)) ∧
      up s.j ||| up s.q <<< 32 = (t2 + 0x20000000000000#64) >>> 54 ||| up (q &&& 3#32) <<< 32 := by
  intro q f t2 s
  rw [show s = _ from finish_parts cosine t c b]
  exact ⟨rfl, by rw [(nearest_row t2 (masked _)).2]⟩

end AsIf.Machine.Math64.Trig
