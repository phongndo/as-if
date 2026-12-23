import AsIf.Math64.TrigSide
import AsIf.Math64.Source.TrigReduce

/-!
**The argument reduction of `sin` and `cos`** in `kernels/math64/trig_reduce.h`, as arithmetic of
natural numbers. `quarter_turns_spec` is the function, `reads` the bits of `2/π` that it takes from
the table, and `table_near` compares the table with `π`. `clear_all` checks for each exponent that
no number comes close to a multiple of a quarter turn.
-/

namespace AsIf.Math64.TrigReduce
open TrigSide

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

/-! The table -/

/-- The table as one number, in units of `2^-1344`. -/
def table : Nat := ASIF_M64_TWO_OVER_PI.foldl (fun a x => a * 2^64 + x.toNat) 0

/-- The 192 bits of the table from bit `p` after the point. -/
def window (p : Nat) : Nat := table * 2^p / 2^1152 % 2^192

/-- The table is the number `2^1216 * 2/π` without its fraction. -/
theorem table_near : table * (piNat 21 + 6) ≤ 2^1217 * one 21 ∧
    2^1217 * one 21 ≤ (table + 1) * (piNat 21 - 6) := by decide +kernel

/-- One word for each `i` and `s`. -/
def Reads (p : Nat) : Bool :=
  let i := BitVec.ofNat 32 (p/64)
  let s := BitVec.ofNat 32 (p%64)
  (asif_m64_turn_bits i s).toNat * 2^128 + (asif_m64_turn_bits (i + 1#32) s).toNat * 2^64 +
    (asif_m64_turn_bits (i + 2#32) s).toNat == window p

theorem reads_all : (List.range 1098).all Reads = true := by decide +kernel

/-! Separation -/

/-- `2^190` units are a quarter turn. -/
abbrev quarter : Nat := 2^190

/-- The least distance to a multiple of a quarter turn. -/
abbrev least : Nat := 2^126 + 2^56

/-- Euclid's algorithm on a quarter turn and `w`, until the multiplier `q1` is not below `2^53`. -/
def far : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, r0, q0, r1, q1 => cond (Nat.ble (2^53) q1) (Nat.ble least r0)
      (cond (Nat.beq r1 0) false (far n r1 q1 (r0 % r1) (q0 + r0 / r1 * q1)))

/-- For a small `w` no product reaches a quarter turn. -/
def clear (p : Nat) : Bool :=
  let w := window p % quarter
  (Nat.ble least (2^52 * w) && Nat.ble (2^53 * w + least) quarter) || far 64 quarter 0 w 1

theorem clear_all : (List.range 1051).all (fun p => clear (p + 47)) = true := by decide +kernel

theorem reads {p : Nat} (h : p < 1098) :
    (asif_m64_turn_bits (BitVec.ofNat 32 (p/64)) (BitVec.ofNat 32 (p%64))).toNat * 2^128 +
      (asif_m64_turn_bits (BitVec.ofNat 32 (p/64) + 1#32) (BitVec.ofNat 32 (p%64))).toNat * 2^64 +
      (asif_m64_turn_bits (BitVec.ofNat 32 (p/64) + 2#32) (BitVec.ofNat 32 (p%64))).toNat =
        window p :=
  beq_iff_eq.mp (List.all_eq_true.mp reads_all p (List.mem_range.mpr h))

theorem clear_of {p : Nat} (lo : 47 ≤ p) (hi : p < 1098) : clear p = true := by
  have := List.all_eq_true.mp clear_all (p - 47) (List.mem_range.mpr (by omega))
  rwa [show p - 47 + 47 = p by omega] at this

/-! The function -/

/-- The significand of the word `u`, and the number of bits of `2/π` before its window. -/
def mant (u : W64) : Nat := u.toNat % 2^52 + 2^52
def start (u : W64) : Nat := u.toNat / 2^52 - 949

/-- The angle modulo four quarter turns, in units of `2^-190` quarter turns. -/
def turns (u : W64) : Nat := mant u * window (start u) % 2^192

/-- The number of quarter turns, and one more for the cosine. -/
def quarters (cosine : W) (u : W64) : Nat := turns u / 2^190 + cosine.toNat

/-- The rest in the quarter turn, from the other end for an odd number of quarter turns. -/
def rest (cosine : W) (u : W64) : Nat :=
  if quarters cosine u % 2 = 1 then 2^190 - 1 - turns u % 2^190 else turns u % 2^190

/-- The nearest multiple of the 256th part of a quarter turn. -/
def step (v : Nat) : Nat := (v / 2^128 + 2^53) / 2^54

/-- The double-double arithmetic on the three parts of the rest. -/
def radians (i k l : W64) : Sdd :=
  let v := asif_m64_fast_two_sum (dmul (i64d i) 0x3c10000000000000#64)
    (dmul (u64d k) 0x3a10000000000000#64)
  let d := asif_m64_fast_two_sum v.hi (dadd v.lo (dmul (u64d l) 0x3610000000000000#64))
  let h := asif_m64_two_prod d.hi 0x3ff921fb54442d18#64
  ⟨h.hi, dfma d.hi 0x3c91a62633145c07#64 (dfma d.lo 0x3ff921fb54442d18#64 h.lo)⟩

theorem join {a b : W64} :
    ((a <<< 32) ||| (b >>> 32)).toNat = a.toNat % 2^32 * 2^32 + b.toNat / 2^32 := by
  have := b.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show a.toNat * 2^32 % 2^64 = (a.toNat % 2^32) <<< 32 by
      rw [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

/-- The three words of the product. -/
theorem limbs3 {m w0 w1 w2 : W64} (hm : m.toNat < 2^53) :
    let b : W128 := BitVec.setWidth 128 m * BitVec.setWidth 128 w0
    let c : W128 := BitVec.setWidth 128 m * BitVec.setWidth 128 w1 +
      BitVec.setWidth 128 (BitVec.setWidth 64 (b >>> 64))
    let t : W64 := m * w2 + BitVec.setWidth 64 (c >>> 64)
    t.toNat * 2^128 + (BitVec.setWidth 64 c).toNat * 2^64 + (BitVec.setWidth 64 b).toNat =
      m.toNat * (w2.toNat * 2^128 + w1.toNat * 2^64 + w0.toNat) % 2^192 := by
  intro b c t
  have l0 := w0.isLt
  have l1 := w1.isLt
  have p0 : m.toNat * w0.toNat ≤ 2^53 * (2^64 - 1) := Nat.mul_le_mul (Nat.le_of_lt hm) (by omega)
  have p1 : m.toNat * w1.toNat ≤ 2^53 * (2^64 - 1) := Nat.mul_le_mul (Nat.le_of_lt hm) (by omega)
  have eb : b.toNat = m.toNat * w0.toNat := by
    simp only [b, BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (a := m.toNat) (by omega), Nat.mod_eq_of_lt (a := w0.toNat) (by omega)]
    omega
  have ec : c.toNat = m.toNat * w1.toNat + b.toNat / 2^64 := by
    simp only [c, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := m.toNat) (by omega), Nat.mod_eq_of_lt (a := w1.toNat) (by omega)]
    omega
  have et : t.toNat = (m.toNat * w2.toNat + c.toNat / 2^64) % 2^64 := by
    simp only [t, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, et, ec, eb, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  generalize m.toNat * w0.toNat = A at *
  generalize m.toNat * w1.toNat = B at *
  generalize m.toNat * w2.toNat = C at *
  omega

theorem middle (v : Nat) :
    v / 2^64 % 2^64 % 2^32 * 2^32 + v % 2^64 / 2^32 = v / 2^32 % 2^64 := by
  omega

/-- The words after the product, for the word `t` of the highest bits. -/
def finish (cosine : W) (t c b : W64) : Sangle :=
  let q : W := BitVec.setWidth 32 (t >>> 62) + cosine
  let flip : W64 := cond ((q &&& 1#32) != 0#32) 0xffffffffffffffff#64 0#64
  let t2 : W64 := (t ^^^ flip) &&& 0x3fffffffffffffff#64
  let j : W64 := (t2 + 0x20000000000000#64) >>> 54
  ⟨radians (t2 - (j <<< 54)) ((c ^^^ flip) >>> 32)
      (((c ^^^ flip) <<< 32) ||| ((b ^^^ flip) >>> 32)),
    BitVec.setWidth 32 j, q &&& 3#32⟩

theorem finish_spec {cosine : W} {t c b : W64} (hc : cosine.toNat ≤ 1) {P : Nat}
    (e : t.toNat * 2^128 + c.toNat * 2^64 + b.toNat = P) :
    let Q := P / 2^190 + cosine.toNat
    let v := if Q % 2 = 1 then 2^190 - 1 - P % 2^190 else P % 2^190
    ∃ i k l : W64, finish cosine t c b =
        ⟨radians i k l, BitVec.ofNat 32 (step v), BitVec.ofNat 32 (Q%4)⟩ ∧
      i.toInt = (v / 2^128 : Nat) - (step v * 2^54 : Nat) ∧ k.toNat = v / 2^96 % 2^32 ∧
      l.toNat = v / 2^32 % 2^64 := by
  intro Q v
  have lt := t.isLt
  have lc := c.isLt
  have lb := b.isLt
  have eq : (BitVec.setWidth 32 (t >>> 62) + cosine).toNat = Q := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  -- The words after the flip hold `v`.
  obtain ⟨f, hf⟩ : ∃ f : W64, f = cond (((BitVec.setWidth 32 (t >>> 62) + cosine) &&& 1#32) != 0#32)
    0xffffffffffffffff#64 0#64 := ⟨_, rfl⟩
  have odd : (((BitVec.setWidth 32 (t >>> 62) + cosine) &&& 1#32) != 0#32) =
      decide (Q % 2 = 1) := by
    rw [bne, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff, ne_eq,
      BitVec.toNat_inj.symm, BitVec.toNat_and, eq, show (1#32).toNat = 2^1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact ⟨fun h => by have : (0#32).toNat = 0 := rfl; omega, fun h => by
      have : (0#32).toNat = 0 := rfl; omega⟩
  have hf' := hf
  rw [odd] at hf
  have words : ((t ^^^ f) &&& 0x3fffffffffffffff#64).toNat = v / 2^128 ∧
      (c ^^^ f).toNat = v / 2^64 % 2^64 ∧ (b ^^^ f).toNat = v % 2^64 := by
    rw [BitVec.toNat_and, show (0x3fffffffffffffff#64).toNat = 2^62 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    by_cases h : Q % 2 = 1
    · rw [decide_eq_true h, Bool.cond_true,
        show 0xffffffffffffffff#64 = BitVec.allOnes 64 by decide] at hf
      rw [hf, BitVec.xor_allOnes, BitVec.xor_allOnes, BitVec.xor_allOnes, BitVec.toNat_not,
        BitVec.toNat_not, BitVec.toNat_not, show v = 2^190 - 1 - P % 2^190 from ite_eq_left h]
      omega
    · rw [decide_eq_false h, Bool.cond_false] at hf
      rw [hf, BitVec.xor_zero, BitVec.xor_zero, BitVec.xor_zero,
        show v = P % 2^190 from ite_eq_right h]
      omega
  have lv : v < 2^190 := by
    have : v = 2^190 - 1 - P % 2^190 ∨ v = P % 2^190 := by
      by_cases h : Q % 2 = 1
      · exact .inl (ite_eq_left h)
      · exact .inr (ite_eq_right h)
    omega
  clear_value v
  obtain ⟨w2, w1, w0⟩ := words
  unfold finish
  dsimp only
  rw [← hf']
  generalize (t ^^^ f) &&& 0x3fffffffffffffff#64 = t2 at *
  generalize c ^^^ f = t1 at *
  generalize b ^^^ f = t0 at *
  have ej : ((t2 + 0x20000000000000#64) >>> 54).toNat = step v := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
      show (0x20000000000000#64).toNat = 2^53 from rfl, w2]
    unfold step
    omega
  refine ⟨_, _, _, (Sangle.mk.injEq ..).mpr ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, ej, BitVec.toNat_ofNat]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, eq, show (3#32).toNat = 2^2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    omega
  · have es : (((t2 + 0x20000000000000#64) >>> 54) <<< 54).toNat = step v * 2^54 % 2^64 := by
      rw [BitVec.toNat_shiftLeft, ej, Nat.shiftLeft_eq]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, es, w2]
    unfold step
    split <;> omega
  · rw [BitVec.toNat_ushiftRight, w1, Nat.shiftRight_eq_div_pow]
    omega
  · rw [join, w1, w0]
    exact middle v

/-- **The reduction in natural numbers.** -/
theorem quarter_turns_spec {cosine : W} {u : W64} (hc : cosine.toNat ≤ 1)
    (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let v := rest cosine u
    ∃ i k l : W64, asif_m64_quarter_turns cosine u =
        ⟨radians i k l, BitVec.ofNat 32 (step v), BitVec.ofNat 32 (quarters cosine u % 4)⟩ ∧
      i.toInt = (v / 2^128 : Nat) - (step v * 2^54 : Nat) ∧ k.toNat = v / 2^96 % 2^32 ∧
      l.toNat = v / 2^32 % 2^64 := by
  have em : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = mant u := by
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 1 <<< 52 from rfl,
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.add_comm]
    rfl
  have ep : (BitVec.setWidth 32 (u >>> 52) - 949#32).toNat = start u := by
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (949#32).toNat = 949 from rfl]
    unfold start
    omega
  have lp : start u < 1098 := by unfold start; omega
  have ei : udiv (BitVec.setWidth 32 (u >>> 52) - 949#32) 64#32 =
      BitVec.ofNat 32 (start u / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [udiv, BitVec.toNat_udiv, ep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 64 % 2^32 = 64 from rfl]
    omega
  have es : urem (BitVec.setWidth 32 (u >>> 52) - 949#32) 64#32 =
      BitVec.ofNat 32 (start u % 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [urem, BitVec.toNat_umod, ep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 64 % 2^32 = 64 from rfl]
    omega
  have hm : mant u < 2^53 := by unfold mant; omega
  have R := reads lp
  have L := limbs3 (m := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
    (w0 := asif_m64_turn_bits (BitVec.ofNat 32 (start u/64) + 2#32) (BitVec.ofNat 32 (start u%64)))
    (w1 := asif_m64_turn_bits (BitVec.ofNat 32 (start u/64) + 1#32) (BitVec.ofNat 32 (start u%64)))
    (w2 := asif_m64_turn_bits (BitVec.ofNat 32 (start u/64)) (BitVec.ofNat 32 (start u%64)))
    (by rw [em]; exact hm)
  dsimp only at L
  rw [R, em] at L
  have F := finish_spec (cosine := cosine) hc L
  rw [← ei, ← es] at F
  exact F

end AsIf.Math64.TrigReduce
