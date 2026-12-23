import AsIf.MathCore.BesselJRun

/-!
The integer part of `asif_bessel_payne_hanek`. For `x = m*2^(E-150)` it multiplies `m` by 160 bits of `2/π`,
takes the quadrant and the distance `G` of the fraction from 1/2, and keeps the 64 leading bits of `G`.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-! ### The steps of the C code -/

def window (b_idx : W) : List W :=
  let wi : W := (b_idx.sshiftRight 5)
  let bs : W := (b_idx &&& 31#32)
  let w : List W := List.replicate 6 0
  let w := loop (fun k w =>
      let i : W := BitVec.ofNat 32 k
      let w := put w i (cond (BitVec.slt (wi + i) 10#32) (at1 ASIF_TWO_OVER_PI_WORDS (wi + i)) 0#32)
      w
    ) 6 w
  let p : List W := List.replicate 5 0
  let p := loop (fun k p =>
      let i : W := BitVec.ofNat 32 k
      let p := put p i (cond (bs == 0#32) (at1 w i) (((at1 w i) <<< bs.toNat) ||| ((at1 w (i + 1#32)) >>> (32#32 - bs).toNat)))
      p
    ) 5 p
  p

def product (p : List W) (m : W) : List W :=
  let carry : W64 := (BitVec.signExtend 64 0#32)
  let acc : List W := List.replicate 6 0
  let (acc, carry) := loop (fun k (acc, carry) =>
      let i : W := 4#32 - BitVec.ofNat 32 k
      let prod : W64 := (((BitVec.setWidth 64 (at1 p i)) * (BitVec.setWidth 64 m)) + carry)
      let acc := put acc (i + 1#32) (BitVec.setWidth 32 prod)
      let carry := (prod >>> 32)
      (acc, carry)
    ) 5 (acc, carry)
  let acc := put acc 0#32 (BitVec.setWidth 32 carry)
  acc

set_option linter.unusedVariables false in
def fold (f0 f1 f2 f3 : W) : W × W × W × W × W :=
  let neg_r : W := 0#32
  cond ((f0 &&& 0x20000000#32) != 0)
      (let f0 := (f0 &&& 0x1fffffff#32)
      (f0, neg_r, f3, f2, f1))
      (let neg_r := 1#32
      let c : W64 := (BitVec.signExtend 64 0#32)
      let t3 : W64 := (0#64 - (BitVec.setWidth 64 f3))
      let f3 := (BitVec.setWidth 32 t3)
      let c := (t3 >>> 63)
      let t2 : W64 := ((0#64 - (BitVec.setWidth 64 f2)) - c)
      let f2 := (BitVec.setWidth 32 t2)
      let c := (t2 >>> 63)
      let t1 : W64 := ((0#64 - (BitVec.setWidth 64 f1)) - c)
      let f1 := (BitVec.setWidth 32 t1)
      let c := (t1 >>> 63)
      let f0 := (BitVec.setWidth 32 ((0x20000000#64 - (BitVec.setWidth 64 f0)) - c))
      (f0, neg_r, f3, f2, f1))

def leading (f0 f1 f2 f3 : W) : W64 × W :=
  let top64 : W64 := ((((BitVec.setWidth 64 f0) <<< 34) ||| ((BitVec.setWidth 64 f1) <<< 2)) ||| (BitVec.setWidth 64 (f2 >>> 30)))
  let bot62 : W64 := (((BitVec.setWidth 64 (f2 &&& 0x3fffffff#32)) <<< 32) ||| (BitVec.setWidth 64 f3))
  let sh : W := 0#32
  cond (top64 == 0#64)
      (let top64 := (bot62 <<< 2)
      let sh := 64#32
      (top64, sh))
      (let lz : W := (clzll top64)
      let (top64, sh) :=
        cond (BitVec.slt 0#32 lz)
          (let top64 := ((top64 <<< lz.toNat) ||| (bot62 >>> (62#32 - lz).toNat))
          let sh := lz
          (top64, sh))
          ((top64, sh))
      (top64, sh))

/-- The sum of the four parts of 16 bits. -/
def parts (top64 : W64) : DF :=
  let fhi_u : W := (BitVec.setWidth 32 (top64 >>> 32))
  let flo_u : W := (BitVec.setWidth 32 top64)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))

def scaled (fdf : DF) (sh : W) : DF :=
    cond (BitVec.slt 0#32 sh)
      (let sc : W := ((127#32 - sh) <<< 23)
      let fdf := { fdf with hi := (fmul fdf.hi sc) }
      let fdf := { fdf with lo := (fmul fdf.lo sc) }
      fdf)
      (fdf)

def signed (fdf : DF) (neg_r : W) : DF :=
    cond (neg_r != 0)
      (let fdf := { fdf with hi := (fneg fdf.hi) }
      let fdf := { fdf with lo := (fneg fdf.lo) }
      fdf)
      (fdf)

/-- The angle from the fraction of a quadrant. -/
def turn (fdf : DF) : DF :=
  asif_df_add_f (asif_df_mul fdf (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)) (fmul fdf.hi 0xa6f72ced#32)

theorem reduce_eq (x : W) : asif_bessel_payne_hanek x =
    let acc := product (window ((((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32)) ((x &&& 0x7fffff#32) ||| 0x800000#32)
    match fold ((at1 acc 1#32) &&& 0x3fffffff#32) (at1 acc 2#32) (at1 acc 3#32) (at1 acc 4#32) with
    | (f0, neg_r, f3, f2, f1) => match leading f0 f1 f2 f3 with
      | (top64, sh) => ((((at1 acc 1#32) >>> 30) &&& 3#32), turn (signed (scaled (parts top64) sh) neg_r)) := rfl

/-! ### The bits of `2/π` -/

/-- The table as one number: `2/π*2^288`, except for the last bits. -/
def TT : Nat := 0x00000000a2f9836e4e441529fc2757d1f534ddc0db6295993c439041fe5163abdebbc561b7246e25

/-- The 160 bits for the exponent `E`. -/
def bits (E : Nat) : Nat := TT / 2^(280-E) % 2^160

def words5 (P : Nat) : List W := [BitVec.ofNat 32 (P/2^128), BitVec.ofNat 32 (P/2^96), BitVec.ofNat 32 (P/2^64), BitVec.ofNat 32 (P/2^32),
  BitVec.ofNat 32 P]

theorem window_eq : ∀ i < 125, window (BitVec.ofNat 32 (i+10)) = words5 (bits (i+130)) := by decide +kernel

/-! ### The product -/

theorem mac (p m : W) (c : W64) (hm : m.toNat < 2^24) (hc : c.toNat < 2^32) :
    ((BitVec.setWidth 64 p) * (BitVec.setWidth 64 m) + c).toNat = p.toNat*m.toNat + c.toNat ∧
      (((BitVec.setWidth 64 p) * (BitVec.setWidth 64 m) + c) >>> 32).toNat = (p.toNat*m.toNat + c.toNat)/2^32 ∧
      (p.toNat*m.toNat + c.toNat)/2^32 < 2^32 := by
  have hp := p.isLt
  have b : p.toNat*m.toNat ≤ (2^32-1)*(2^24-1) := Nat.mul_le_mul (by omega) (by omega)
  have e : ((BitVec.setWidth 64 p) * (BitVec.setWidth 64 m) + c).toNat = p.toNat*m.toNat + c.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := p.toNat) (by omega),
      Nat.mod_eq_of_lt (a := m.toNat) (by omega)]
    generalize p.toNat*m.toNat = a at *
    omega
  refine ⟨e, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]
  · generalize p.toNat*m.toNat = a at *
    omega

theorem product_eq (p0 p1 p2 p3 p4 m : W) : product [p0, p1, p2, p3, p4] m =
    let t4 : W64 := (BitVec.setWidth 64 p4) * (BitVec.setWidth 64 m) + BitVec.signExtend 64 0#32
    let t3 : W64 := (BitVec.setWidth 64 p3) * (BitVec.setWidth 64 m) + (t4 >>> 32)
    let t2 : W64 := (BitVec.setWidth 64 p2) * (BitVec.setWidth 64 m) + (t3 >>> 32)
    let t1 : W64 := (BitVec.setWidth 64 p1) * (BitVec.setWidth 64 m) + (t2 >>> 32)
    let t0 : W64 := (BitVec.setWidth 64 p0) * (BitVec.setWidth 64 m) + (t1 >>> 32)
    [BitVec.setWidth 32 (t0 >>> 32), BitVec.setWidth 32 t0, BitVec.setWidth 32 t1, BitVec.setWidth 32 t2, BitVec.setWidth 32 t3,
      BitVec.setWidth 32 t4] := rfl

/-- The words of the product `Y = P*m`: the quadrant and the first 126 bits of the fraction. -/
theorem product_spec {P : Nat} (hP : P < 2^160) {m : W} (hm : m.toNat < 2^24) : ∃ d0 d1 d2 d3 d4 d5 : W,
    product (words5 P) m = [d0, d1, d2, d3, d4, d5] ∧
      ((d1 >>> 30) &&& 3#32) = BitVec.ofNat 32 (P*m.toNat % 2^160 / 2^158) ∧ (d1 &&& 0x3fffffff#32).toNat < 2^30 ∧
      (d1 &&& 0x3fffffff#32).toNat*2^96 + d2.toNat*2^64 + d3.toNat*2^32 + d4.toNat = P*m.toNat % 2^158 / 2^32 := by
  unfold words5
  rw [product_eq]
  refine ⟨_, _, _, _, _, _, rfl, ?_⟩
  have h4 := mac (BitVec.ofNat 32 P) m (BitVec.signExtend 64 0#32) hm (by decide)
  have h3 := mac (BitVec.ofNat 32 (P/2^32)) m _ hm (by rw [h4.2.1]; exact h4.2.2)
  have h2 := mac (BitVec.ofNat 32 (P/2^64)) m _ hm (by rw [h3.2.1]; exact h3.2.2)
  have h1 := mac (BitVec.ofNat 32 (P/2^96)) m _ hm (by rw [h2.2.1]; exact h2.2.2)
  have h0 := mac (BitVec.ofNat 32 (P/2^128)) m _ hm (by rw [h1.2.1]; exact h1.2.2)
  rw [h1.2.1] at h0
  rw [h2.2.1] at h1 h0
  rw [h3.2.1] at h2 h1 h0
  rw [h4.2.1] at h3 h2 h1 h0
  rw [show (BitVec.signExtend 64 0#32).toNat = 0 by decide] at h4 h3 h2 h1 h0
  simp only [BitVec.toNat_ofNat] at h4 h3 h2 h1 h0
  -- the product by its parts
  have split : P*m.toNat = P/2^128%2^32*m.toNat*2^128 + P/2^96%2^32*m.toNat*2^96 + P/2^64%2^32*m.toNat*2^64 +
      P/2^32%2^32*m.toNat*2^32 + P%2^32*m.toNat := by
    have e : P = P/2^128%2^32*2^128 + P/2^96%2^32*2^96 + P/2^64%2^32*2^64 + P/2^32%2^32*2^32 + P%2^32 := by omega
    have : P*m.toNat = (P/2^128%2^32*2^128 + P/2^96%2^32*2^96 + P/2^64%2^32*2^64 + P/2^32%2^32*2^32 + P%2^32)*m.toNat := by
      rw [← e]
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_right_comm _ _ m.toNat]
  generalize P/2^128%2^32*m.toNat = A0 at *
  generalize P/2^96%2^32*m.toNat = A1 at *
  generalize P/2^64%2^32*m.toNat = A2 at *
  generalize P/2^32%2^32*m.toNat = A3 at *
  generalize P%2^32*m.toNat = A4 at *
  generalize P*m.toNat = Y at *
  have and30 (d : W) : (d &&& 0x3fffffff#32).toNat = d.toNat % 2^30 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 30
  have q3 (d : W) : ((d >>> 30) &&& 3#32) = BitVec.ofNat 32 (d.toNat/2^30) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (3#32).toNat = 2^2-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    have := d.isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [q3, BitVec.toNat_setWidth, h0.1]
    congr 1
    omega
  · rw [and30]; exact Nat.mod_lt _ (by decide)
  · rw [and30]
    simp only [BitVec.toNat_setWidth]
    rw [h0.1, h1.1, h2.1, h3.1]
    omega

/-! ### The distance from 1/2 -/

/-- Four words as one number. -/
def join4 (f0 f1 f2 f3 : W) : Nat := f0.toNat*2^96 + f1.toNat*2^64 + f2.toNat*2^32 + f3.toNat

theorem borrow (f : W) (c : W64) (hc : c.toNat ≤ 1) : (BitVec.setWidth 32 ((0#64 - BitVec.setWidth 64 f) - c)).toNat =
      (2^32 - f.toNat - c.toNat) % 2^32 ∧ (((0#64 - BitVec.setWidth 64 f) - c) >>> 63).toNat = if f.toNat + c.toNat = 0 then 0 else 1 := by
  have hf := f.isLt
  have e : ((0#64 - BitVec.setWidth 64 f) - c).toNat = (2^64 - f.toNat - c.toNat) % 2^64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := f.toNat) (by omega), BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  constructor
  · omega
  · split <;> omega

theorem bit29 {f : W} (h : f.toNat < 2^30) : ((f &&& 0x20000000#32) != 0) = decide (2^29 ≤ f.toNat) := by
  have e : (f &&& 0x20000000#32).toNat = if 2^29 ≤ f.toNat then 2^29 else 0 := by
    rw [BitVec.toNat_and, show (0x20000000#32).toNat = 2^29 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases i29 : 29 = i
    · subst i29
      rw [decide_eq_true rfl, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      split
      · rw [Nat.testBit_two_pow_self, decide_eq_true_eq]; omega
      · rw [Nat.zero_testBit, decide_eq_false_iff_not]; omega
    · rw [decide_eq_false i29, Bool.and_false]
      split
      · rw [Nat.testBit_two_pow, decide_eq_false i29]
      · rw [Nat.zero_testBit]
  by_cases c : 2^29 ≤ f.toNat
  · rw [decide_eq_true c, bne_iff_ne]
    intro z
    rw [z, ite_eq_left c] at e
    exact absurd e (by decide)
  · rw [decide_eq_false c, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [e, ite_eq_right c]; rfl

/-- The fraction minus 1/2, as a sign and a number `G ≤ 2^125`. -/
theorem fold_spec {f0 f1 f2 f3 : W} (h : f0.toNat < 2^30) : ∃ g0 g1 g2 g3 n : W, fold f0 f1 f2 f3 = (g0, n, g3, g2, g1) ∧
    g0.toNat ≤ 2^29 ∧ ((n = 0#32 ∧ join4 g0 g1 g2 g3 + 2^125 = join4 f0 f1 f2 f3) ∨
      (n = 1#32 ∧ join4 g0 g1 g2 g3 + join4 f0 f1 f2 f3 = 2^125)) := by
  have l1 := f1.isLt
  have l2 := f2.isLt
  have l3 := f3.isLt
  unfold fold
  rw [bit29 h]
  by_cases c : 2^29 ≤ f0.toNat
  · rw [decide_eq_true c, Bool.cond_true]
    refine ⟨_, _, _, _, _, rfl, ?_, .inl ⟨rfl, ?_⟩⟩
    · rw [BitVec.toNat_and, show (0x1fffffff#32).toNat = 2^29-1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
    · unfold join4
      rw [BitVec.toNat_and, show (0x1fffffff#32).toNat = 2^29-1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [decide_eq_false c, Bool.cond_false]
    refine ⟨_, _, _, _, _, rfl, ?_, .inr ⟨rfl, ?_⟩⟩
    all_goals
      have b3 := borrow f3 0#64 (by decide)
      have z : (0#64 - BitVec.setWidth 64 f3) - 0#64 = 0#64 - BitVec.setWidth 64 f3 := by simp
      rw [z] at b3
      have b2 := borrow f2 _ (by rw [b3.2]; split <;> decide)
      have b1 := borrow f1 _ (by rw [b2.2]; split <;> decide)
      have b0 : (BitVec.setWidth 32 ((0x20000000#64 - (BitVec.setWidth 64 f0)) -
          (((0#64 - BitVec.setWidth 64 f1) - (((0#64 - BitVec.setWidth 64 f2) - ((0#64 - BitVec.setWidth 64 f3) >>> 63)) >>> 63)) >>> 63))).toNat =
          (2^29 - f0.toNat - (if f1.toNat + (((0#64 - BitVec.setWidth 64 f2) - ((0#64 - BitVec.setWidth 64 f3) >>> 63)) >>> 63).toNat = 0 then 0 else 1) + 2^32) % 2^32 ∨
          f0.toNat = 2^29 := by
        left
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_setWidth, b1.2, Nat.mod_eq_of_lt (a := f0.toNat) (by omega),
          show (0x20000000#64).toNat = 2^29 by decide]
        split <;> omega
      rw [show (0#64).toNat = 0 by decide] at b3
      rcases b0 with b0 | b0
      · first
        | (rw [b0]; split <;> omega)
        | (unfold join4
           rw [b0, b1.1, b2.1, b3.1, b2.2, b3.2]
           split <;> split <;> split <;> omega)
      · omega

/-! ### The leading bits -/

theorem or_add {a b k : Nat} (hb : b < 2^k) (ha : a % 2^k = 0) : a ||| b = a + b := by
  have e : a = 2^k*(a/2^k) := by have := Nat.div_add_mod a (2^k); omega
  rw [e]; exact (Nat.two_pow_add_eq_or_of_lt hb _).symm

theorem top_spec {g0 g1 g2 : W} (g3 : W) (h : g0.toNat ≤ 2^29) :
    ((((BitVec.setWidth 64 g0) <<< 34) ||| ((BitVec.setWidth 64 g1) <<< 2)) ||| (BitVec.setWidth 64 (g2 >>> 30))).toNat = join4 g0 g1 g2 g3 / 2^62 ∧
    (((BitVec.setWidth 64 (g2 &&& 0x3fffffff#32)) <<< 32) ||| (BitVec.setWidth 64 g3)).toNat = join4 g0 g1 g2 g3 % 2^62 := by
  have l1 := g1.isLt
  have l2 := g2.isLt
  have l3 := g3.isLt
  unfold join4
  constructor
  · rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (a := g0.toNat) (by omega), Nat.mod_eq_of_lt (a := g1.toNat) (by omega), Nat.mod_eq_of_lt (a := g2.toNat/2^30) (by omega),
      Nat.mod_eq_of_lt (a := g0.toNat*2^34) (by omega), Nat.mod_eq_of_lt (a := g1.toNat*2^2) (by omega),
      or_add (a := g0.toNat*2^34) (b := g1.toNat*2^2) (k := 34) (by omega) (by omega),
      or_add (a := g0.toNat*2^34 + g1.toNat*2^2) (b := g2.toNat/2^30) (k := 2) (by omega) (by omega)]
    omega
  · rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (0x3fffffff#32).toNat = 2^30-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := g2.toNat%2^30) (by omega), Nat.mod_eq_of_lt (a := g3.toNat) (by omega),
      Nat.mod_eq_of_lt (a := g2.toNat%2^30*2^32) (by omega),
      or_add (a := g2.toNat%2^30*2^32) (b := g3.toNat) (k := 32) (by omega) (by omega)]
    omega

/-- The 64 leading bits of `G`, and the number of zeros before them. -/
theorem leading_spec {g0 g1 g2 g3 : W} (h : g0.toNat ≤ 2^29) (big : 2^70 ≤ join4 g0 g1 g2 g3) : ∃ s : Nat, s ≤ 55 ∧
    leading g0 g1 g2 g3 = (BitVec.ofNat 64 (join4 g0 g1 g2 g3*2^s/2^62), BitVec.ofNat 32 s) ∧
      2^63 ≤ join4 g0 g1 g2 g3*2^s/2^62 ∧ join4 g0 g1 g2 g3*2^s/2^62 < 2^64 := by
  obtain ⟨t1, t2⟩ := top_spec g3 h (g1 := g1) (g2 := g2)
  have le : join4 g0 g1 g2 g3 < 2^126 := by
    have l1 := g1.isLt
    have l2 := g2.isLt
    have l3 := g3.isLt
    unfold join4; omega
  unfold leading
  dsimp only
  generalize (((BitVec.setWidth 64 g0) <<< 34) ||| ((BitVec.setWidth 64 g1) <<< 2)) ||| (BitVec.setWidth 64 (g2 >>> 30)) = T at *
  generalize ((BitVec.setWidth 64 (g2 &&& 0x3fffffff#32)) <<< 32) ||| (BitVec.setWidth 64 g3) = B at *
  generalize join4 g0 g1 g2 g3 = G at *
  have ne : T.toNat ≠ 0 := by omega
  have log1 : T.toNat.log2 < 64 := (Nat.log2_lt ne).mpr (by omega)
  have log2 : 8 ≤ T.toNat.log2 := (Nat.le_log2 ne).mpr (by omega)
  have p1 := Nat.log2_self_le ne
  have p2 := Nat.lt_log2_self (n := T.toNat)
  rw [show (T == 0#64) = false by rw [beq_eq_false_iff_ne]; rintro rfl; exact ne rfl, Bool.cond_false]
  have lz : clzll T = BitVec.ofNat 32 (63 - T.toNat.log2) := rfl
  rw [lz]
  generalize T.toNat.log2 = l at *
  obtain ⟨s, hs⟩ : ∃ s, s = 63 - l := ⟨_, rfl⟩
  have s55 : s ≤ 55 := by omega
  rw [← hs]
  have k1 : BitVec.slt 0#32 (BitVec.ofNat 32 s) = decide (0 < s) :=
    (by decide : ∀ s < 64, BitVec.slt 0#32 (BitVec.ofNat 32 s) = decide (0 < s)) s (by omega)
  have k2 : (BitVec.ofNat 32 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  have k3 : (62#32 - BitVec.ofNat 32 s).toNat = 62-s :=
    (by decide : ∀ s < 60, (62#32 - BitVec.ofNat 32 s).toNat = 62-s) s (by omega)
  have w1 : 2^l*2^s = 2^63 := by rw [← Nat.pow_add]; congr 1; omega
  have w2 : 2^(l+1)*2^s = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  have w3 : 2^(62-s)*2^s = 2^62 := by rw [← Nat.pow_add]; congr 1; omega
  have b1 : T.toNat*2^s + 2^s ≤ 2^64 := by rw [← w2, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p2
  have b0 : 2^63 ≤ T.toNat*2^s := by rw [← w1]; exact Nat.mul_le_mul_right _ p1
  have B1 : B.toNat < 2^62 := by omega
  have B2 : B.toNat*2^s/2^62 = B.toNat/2^(62-s) := by rw [← w3]; exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)
  have B3 : B.toNat/2^(62-s) < 2^s := Nat.div_lt_of_lt_mul (by rw [w3]; exact B1)
  have e : G*2^s/2^62 = T.toNat*2^s + B.toNat/2^(62-s) := by
    have g : G*2^s = 2^62*(T.toNat*2^s) + B.toNat*2^s := by
      rw [show G = 2^62*T.toNat + B.toNat by omega, Nat.add_mul, Nat.mul_assoc]
    rw [g, Nat.mul_add_div (by decide), B2]
  refine ⟨s, s55, ?_, by omega, by omega⟩
  rw [k1]
  by_cases s0 : s = 0
  · subst s0
    rw [show decide (0 < 0) = false by decide, Bool.cond_false]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, e]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero] at *
    rw [Nat.div_eq_of_lt B1]; omega
  · rw [decide_eq_true (show 0 < s by omega), Bool.cond_true]
    dsimp only
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, k2, k3, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (a := T.toNat*2^s) (by omega), or_add B3 (Nat.mul_mod_left _ _), BitVec.toNat_ofNat, e]
    omega

/-! ### The distance is never small

For every exponent a fraction `p/q` close to `bits E/2^158` leaves three candidates for `m`. -/

/-- `m*A` modulo `2^158` as a distance from the half. -/
def apartHalf (A m : Nat) : Nat := (((m*A % 2^158 : Nat) : Int) - 2^157).natAbs

def candidate (A q u : Nat) (k : Int) : Bool :=
  let s := (q:Int) + k
  s % 2 != 0 || (let c := (s/2*u) % q
    decide (c < 2^23) || decide (2^24 ≤ c) || decide (2^124 ≤ apartHalf A c.toNat))

def gapOk (A p q u : Nat) : Bool :=
  let t : Int := (q:Int)*A - p*2^158
  decide (2^24 ≤ q) && decide (2*q*2^124 + 2^25*t.natAbs < 2*2^158) && decide ((p*u) % q = 1) &&
    candidate A q u (-1) && candidate A q u 0 && candidate A q u 1

theorem gap_sound {A p q u m : Nat} (ok : gapOk A p q u = true) (m0 : 2^23 ≤ m) (m1 : m < 2^24) : 2^124 ≤ apartHalf A m := by
  unfold gapOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨q24, small⟩, inv⟩, c1⟩, c2⟩, c3⟩ := ok
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = 2^157 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Nat, D = 2^124 := ⟨_, rfl⟩
  have pN : 0 < N := by rw [hN]; exact Nat.two_pow_pos _
  have N2 : (2:Nat)^158 = 2*N := by rw [hN]
  have cast : ((2:Int)^158) = 2*(N:Int) := by rw [hN]; decide +kernel
  apply Decidable.byContradiction
  intro no
  have no' : apartHalf A m < D := by rw [hD]; omega
  -- the nearest multiple
  obtain ⟨n, hn⟩ : ∃ n : Int, ((m*A % 2^158 : Nat) : Int) = m*A - n*(2*N) := ⟨((m*A/2^158 : Nat) : Int), by
    have := Nat.div_add_mod (m*A) (2^158)
    have e : ((m*A : Nat) : Int) = ((2^158*(m*A/2^158) + m*A%2^158 : Nat) : Int) := by rw [this]
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul (2^158), N2] at e
    rw [N2, e]; push_cast; rw [Int.mul_comm (_/_)]; omega⟩
  have a1 : (((m:Int)*A - n*(2*N)) - N).natAbs < D := by
    have : apartHalf A m = (((m:Int)*A - n*(2*N)) - N).natAbs := by
      unfold apartHalf
      rw [hn, show ((2:Int)^157) = (N:Int) by rw [hN]; decide +kernel]
    omega
  obtain ⟨t, ht⟩ : ∃ t : Int, t = (q:Int)*A - p*(2*N) := ⟨_, rfl⟩
  rw [cast, ← ht, ← hD, N2] at small
  obtain ⟨k, hk⟩ : ∃ k : Int, k = 2*(m*p) - q - 2*(n*q) := ⟨_, rfl⟩
  have key : (N:Int)*(2*k) = 2*q*(((m:Int)*A - n*(2*N)) - N) - 2*m*t := by rw [hk, ht]; grind
  have k1 : k.natAbs ≤ 1 := by
    have b1 : (2*(q:Int)*(((m:Int)*A - n*(2*N)) - N)).natAbs ≤ 2*q*D := by
      rw [Int.natAbs_mul, show (2*(q:Int)).natAbs = 2*q by omega]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt a1)
    have b2 : (2*(m:Int)*t).natAbs ≤ 2^25*t.natAbs := by
      rw [Int.natAbs_mul, show (2*(m:Int)).natAbs = 2*m by omega]
      exact Nat.mul_le_mul_right _ (by omega)
    have b3 : ((N:Int)*(2*k)).natAbs = N*(2*k.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]; rfl
    have b4 : N*(2*k.natAbs) < 2*(2*N) := by
      rw [← b3, key]
      calc _ ≤ _ := Int.natAbs_sub_le _ _
        _ ≤ 2*q*D + 2^25*t.natAbs := Nat.add_le_add b1 b2
        _ < _ := small
    have b5 : N*(2*k.natAbs) < N*4 := by omega
    have := Nat.lt_of_mul_lt_mul_left b5
    omega
  have one (c : candidate A q u k = true) : False := by
    unfold candidate at c
    dsimp only at c
    have even : ((q:Int)+k) % 2 = 0 := by rw [hk]; omega
    have half : ((q:Int)+k)/2 = m*p - n*q := by rw [hk]; omega
    have qp : (0:Int) < q := by omega
    have res : ((q:Int)+k)/2*u % q = m := by
      rw [half]
      have i1 : ((p:Int)*u) % q = 1 := by
        have := congrArg (Nat.cast (R := Int)) inv
        push_cast at this; exact this
      have i2 : ((m:Int)*p - n*q)*u = m*(p*u) - (n*u)*q := by grind
      rw [i2, Int.sub_mul_emod_self_right, Int.mul_emod, i1, Int.mul_one, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [even, res] at c
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Int.toNat_natCast] at c
    rcases c with (c | c) | c
    · omega
    · omega
    · exact no c
  rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with h | h | h <;> rw [h] at one
  · exact one c1
  · exact one c2
  · exact one c3

/-- `(p, q, u)` for the exponents from 130 on. -/
def gapTable : List (Nat × Nat × Nat) := [
  (79, 130120847, 4941298), (158, 130120847, 2470649), (155, 63825099, 2470649), (149, 30677225, 2470649),
  (3518, 362155965, 16573937), (3357, 172791014, 16573937), (3357, 86395507, 16573937), (2713, 34910785, 16573937),
  (4001, 25742361, 16573937), (8002, 25742361, 21158149), (16004, 25742361, 23450255), (33433, 26888414, 25742361),
  (236881, 95255502, 13444207), (236881, 47627751, 13444207), (170015, 17091772, 13444207), (777509, 39081865, 30535979),
  (1725033, 43354808, 39081865), (1725033, 21677404, 17404461), (12755291, 80143857, 10838702), (25510582, 80143857, 5419351),
  (23785549, 37362253, 5419351), (5844813, 21390802, 5419351), (73021007, 133620862, 10695401), (6210576, 66810431, 10695401),
  (5216351, 28057515, 10695401), (7204801, 19376458, 10695401), (49684608, 66810431, 9688229), (13918706, 28561101, 9688229),
  (18640079, 19124665, 9688229), (18155493, 19124665, 14406447), (19306327, 21483774, 19124665), (618520583, 775774973, 10741887),
  (227439600, 382516543, 10741887), (35165279, 185887328, 10741887), (35165279, 92943664, 10741887), (35165279, 46471832, 10741887),
  (11929363, 23235916, 10741887), (5893213, 219865131, 208247173), (12097831, 225674110, 219865131), (12097831, 112837055, 107028076),
  (11475021, 53514038, 47705059), (11475021, 26757019, 20948040), (22950042, 26757019, 10474020), (15396294, 21520009, 5237010),
  (9272579, 21520009, 2618505), (18545158, 21520009, 12069257), (12151370, 16794633, 12069257), (7508107, 16794633, 14431945),
  (15016214, 16794633, 15613289), (13703372, 17385305, 16794633), (10191680, 17680641, 17385305), (2702719, 17680641, 17532973),
  (5428011, 17754475, 17680641), (10878595, 17791392, 17754475), (25785916, 115680965, 8895696), (51571832, 115680965, 4447848),
  (105126563, 117904889, 2223924), (92348237, 117904889, 1111962), (66791585, 117904889, 555981), (7802175, 58674454, 555981),
  (7802175, 29337227, 555981), (23554387, 44283831, 14946604), (2824943, 44283831, 7473302), (6126621, 48020482, 3736651),
  (6126621, 24010241, 3736651), (12253242, 24010241, 13873446), (639611, 30946964, 6936723), (1565958, 37883687, 22410205),
  (3131916, 37883687, 30146946), (3771527, 22810214, 15073473), (23842245, 72099008, 60693901), (23842245, 36049504, 24644397),
  (5817493, 18024752, 6619645), (135346848, 209677379, 9012376), (62327622, 214183567, 4506188), (124655244, 214183567, 2253094),
  (35126921, 214183567, 1126547), (34942163, 106528510, 1126547), (34942163, 53264255, 1126547), (8134277, 26068854, 1126547),
  (25105865, 40229828, 27195401), (4990951, 20114914, 7080487), (116269176, 234298481, 10057457), (111278225, 112120512, 10057457),
  (55217969, 56060256, 10057457), (27187841, 28030128, 10057457), (114835233, 122177969, 108162905), (113657742, 129185501, 122177969),
  (98129983, 129185501, 125681735), (67984061, 130937384, 129185501), (2515369, 65468692, 63716809), (2515369, 32734346, 30982463),
  (148676007, 967415090, 16367173), (148676007, 483707545, 16367173), (143645269, 233670186, 16367173), (26810176, 116835093, 16367173),
  (23054397, 50233960, 16367173), (23054397, 25116980, 16367173), (76654501, 91718113, 79159623), (61590889, 91718113, 85438868),
  (14654793, 42719434, 36440189), (14654793, 21359717, 15080472), (13093339, 35179198, 21359717), (13093339, 17589599, 3770118),
  (8597079, 17589599, 1885059), (17194158, 17589599, 9737329), (16798717, 17589599, 13663464), (16007835, 17589599, 6831732),
  (119047075, 145153196, 130979463), (46470477, 72576598, 58402865), (10182178, 36288299, 22114566), (14159203, 25231016, 11057283),
  (4440413, 36288299, 23672791), (10424521, 42596053, 36288299), (20849042, 42596053, 39442176), (19305347, 19721088, 16567211),
  (21910509, 22874965, 9860544), (20946053, 22874965, 4930272), (19017141, 22874965, 2465136), (15976144, 24107533, 1232568),
  (8045298, 24723817, 616284), (16090596, 24723817, 308142), (7503847, 24877888, 154071), (37612179, 62348791, 49909847),
  (12875567, 62348791, 56129319)]

theorem gap_table : (List.range 125).all (fun i => match gapTable.getD i (0, 0, 0) with
    | (p, q, u) => gapOk (bits (i+130) % 2^158) p q u) = true := by decide +kernel

theorem gap {E m : Nat} (E0 : 130 ≤ E) (E1 : E < 255) (m0 : 2^23 ≤ m) (m1 : m < 2^24) :
    2^124 ≤ (((m*bits E % 2^158 : Nat) : Int) - 2^157).natAbs := by
  have t := List.all_eq_true.mp gap_table (E-130) (List.mem_range.mpr (by omega))
  dsimp only at t
  rw [show E-130+130 = E by omega] at t
  have g := gap_sound t m0 m1
  unfold apartHalf at g
  rwa [Nat.mul_mod_mod] at g

/-! ### Exact steps in binary32 -/

/-- A product with a power of two is exact down to the smallest unit. -/
theorem scale_word {a c : W} {s : Nat} (fa : finite a) (fc : finite c) (hc : val c = ((2^(149-s) : Nat) : Int)) (hs : s ≤ 126)
    (small : (val a).natAbs ≤ 2^200) :
    finite (fmul a c) ∧ 2*(val (fmul a c)*((2^s : Nat) : Int) - val a).natAbs ≤ 2^s := by
  have pw : 2^149 = 2^s*2^(149-s) := by rw [← Nat.pow_add]; congr 1; omega
  have bound : (val a*((2^(149-s) : Nat) : Int)).natAbs < 2^(149+274) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc _ ≤ 2^200*2^149 := Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide) (by omega))
      _ < _ := by rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have i := mul_is fa rfl fc hc bound
  refine ⟨i.fin, ?_⟩
  rw [i.eq]
  obtain ⟨m, u, e, hm, -, -⟩ := mantissa fa
  have v := value_round bound
  rw [Int.natAbs_mul, Int.natAbs_natCast] at v bound
  have core : 2*(value F.n (round F (2^149) ((val a).natAbs*2^(149-s)))*2^s) ≤ 2*(val a).natAbs + 2^s ∧
      2*(val a).natAbs ≤ 2*(value F.n (round F (2^149) ((val a).natAbs*2^(149-s)))*2^s) + 2^s := by
    generalize value F.n (round F (2^149) ((val a).natAbs*2^(149-s))) = q at *
    generalize (val a).natAbs = n at *
    have L0 : 0 < 2^(149-s) := Nat.two_pow_pos _
    by_cases t : (n*2^(149-s)).log2 - 23 ≤ 149
    · have sp := nearestShift_spec (n*2^(149-s)) 149
      dsimp only at sp
      rw [Nat.max_eq_left t] at v
      rw [← v, pw] at sp
      generalize 2^(149-s) = L at *
      generalize 2^s = S at *
      have e1 : 2*(q*S)*L = 2*(q*(S*L)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      have e2 : (2*n+S)*L = 2*(n*L) + S*L := by rw [Nat.add_mul, Nat.mul_assoc]
      have e3 : (2*(q*S)+S)*L = 2*(q*(S*L)) + S*L := by rw [Nat.add_mul, e1]
      have e4 : 2*n*L = 2*(n*L) := Nat.mul_assoc _ _ _
      constructor
      · apply Nat.le_of_mul_le_mul_right _ L0
        rw [e1, e2]; exact sp.2.1
      · apply Nat.le_of_mul_le_mul_right _ L0
        rw [e3, e4]; exact sp.1
    · rw [Nat.max_eq_right (by omega)] at v
      have ne : n*2^(149-s) ≠ 0 := by intro z; rw [z] at t; simp at t
      have big := Nat.log2_self_le ne
      have N : n*2^(149-s) = m*2^(u+(149-s)) := by rw [e, Nat.mul_assoc, ← Nat.pow_add]
      have lt : (n*2^(149-s)).log2 < 24 + (u+(149-s)) := by
        apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
        rw [Nat.pow_add]
        refine Nat.lt_of_le_of_lt big ?_
        rw [N]
        exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
      generalize (n*2^(149-s)).log2 = l at *
      obtain ⟨w, hw⟩ : ∃ w, u+(149-s) = w + (l-23) := ⟨u+(149-s)-(l-23), by omega⟩
      have K : n*2^(149-s) = m*2^w*2^(l-23) := by rw [N, hw, Nat.pow_add, Nat.mul_assoc]
      have sp := nearestShift_spec (n*2^(149-s)) (l-23)
      dsimp only at sp
      have T0 : 0 < 2^(l-23) := Nat.two_pow_pos _
      have same : nearestShift (n*2^(149-s)) (l-23) = m*2^w := by
        generalize nearestShift (n*2^(149-s)) (l-23) = p at *
        rw [K] at sp
        generalize m*2^w = k at *
        generalize 2^(l-23) = T at *
        rcases Nat.lt_trichotomy p k with h | h | h
        · have := Nat.mul_le_mul_right T h
          rw [Nat.succ_mul] at this
          omega
        · exact h
        · have := Nat.mul_le_mul_right T h
          rw [Nat.succ_mul] at this
          omega
      rw [same, ← K, pw, ← Nat.mul_assoc] at v
      have := Nat.eq_of_mul_eq_mul_right L0 v
      have S0 : 0 < 2^s := Nat.two_pow_pos _
      omega
  unfold near
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have L0 : (0:Int) < ((2^(149-s) : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  generalize value F.n (round F (2^149) ((val a).natAbs*2^(149-s))) = q at *
  have c1 : ((q*2^s : Nat) : Int) = (q:Int)*((2^s : Nat) : Int) := Int.natCast_mul _ _
  split
  · next neg =>
    have := Int.neg_of_mul_neg_left neg L0
    rw [Int.neg_mul, ← c1]
    omega
  · next neg =>
    have : 0 ≤ val a := by
      apply Decidable.byContradiction
      intro h
      exact neg (Int.mul_neg_of_neg_of_pos (by omega) L0)
    rw [← c1]
    omega

theorem ofUInt_word {i : W} (h : i.toNat < 2^24) : finite (ofUInt i) ∧ val (ofUInt i) = (i.toNat : Int)*2^149 := by
  have fit : Fits F ((i.toNat : Int)*2^149) :=
    fits_of i.toNat 149 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by decide)
  exact (store_result _ false).exact fit

/-- The four parts of the leading bits, without an error. -/
theorem parts_words (t : W64) : ∃ a0 a1 a2 a3 : W, parts t = asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3) ∧
    (finite a0 ∧ val a0 = ((t.toNat/2^48 : Nat) : Int)*2^133) ∧ (finite a1 ∧ val a1 = ((t.toNat/2^32%2^16 : Nat) : Int)*2^117) ∧
    (finite a2 ∧ val a2 = ((t.toNat/2^16%2^16 : Nat) : Int)*2^101) ∧ (finite a3 ∧ val a3 = ((t.toNat%2^16 : Nat) : Int)*2^85) := by
  have lt := t.isLt
  have hi : (BitVec.setWidth 32 (t >>> 32)).toNat = t.toNat/2^32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have lo : (BitVec.setWidth 32 t).toNat = t.toNat%2^32 := BitVec.toNat_setWidth _ _
  have low (x : W) : (x &&& 0xffff#32).toNat = x.toNat%2^16 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  have top (x : W) : (x >>> 16).toNat = x.toNat/2^16 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have one {i c : W} {n s : Nat} (hi : i.toNat = n) (hn : n < 2^16) (hs : s ≤ 64) (fc : finite c)
      (hc : val c = ((2^(149-s) : Nat) : Int)) : finite (fmul (ofUInt i) c) ∧
      2*(val (fmul (ofUInt i) c)*((2^s : Nat) : Int) - (n:Int)*2^149).natAbs ≤ 2^s := by
    have u := ofUInt_word (i := i) (by omega)
    have := scale_word u.1 fc hc (by omega) (by rw [u.2]; omega)
    rwa [u.2, hi] at this
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, e⟩ := one (i := BitVec.setWidth 32 (t >>> 32) >>> 16) (c := 0x37800000#32) (n := t.toNat/2^48) (s := 16)
      (by rw [top, hi]; omega) (by omega) (by decide) (by unfold finite; decide) (by decide +kernel)
    exact ⟨f, by omega⟩
  · obtain ⟨f, e⟩ := one (i := BitVec.setWidth 32 (t >>> 32) &&& 0xffff#32) (c := 0x2f800000#32) (n := t.toNat/2^32%2^16) (s := 32)
      (by rw [low, hi]) (by omega) (by decide) (by unfold finite; decide) (by decide +kernel)
    exact ⟨f, by omega⟩
  · obtain ⟨f, e⟩ := one (i := BitVec.setWidth 32 t >>> 16) (c := 0x27800000#32) (n := t.toNat/2^16%2^16) (s := 48)
      (by rw [top, lo]; omega) (by omega) (by decide) (by unfold finite; decide) (by decide +kernel)
    exact ⟨f, by omega⟩
  · obtain ⟨f, e⟩ := one (i := BitVec.setWidth 32 t &&& 0xffff#32) (c := 0x1f800000#32) (n := t.toNat%2^16) (s := 64)
      (by rw [low, lo]; omega) (by omega) (by decide) (by unfold finite; decide) (by decide +kernel)
    exact ⟨f, by omega⟩

/-- The power of two that `scaled` multiplies by. -/
theorem shift_word : ∀ s ≤ 55, finite ((127#32 - BitVec.ofNat 32 s) <<< 23) ∧
    val ((127#32 - BitVec.ofNat 32 s) <<< 23) = ((2^(149-s) : Nat) : Int) := by
  unfold finite; decide +kernel

theorem scaled_words {f : DF} (f1 : finite f.hi) (f2 : finite f.lo) (s1 : (val f.hi).natAbs ≤ 2^200) (s2 : (val f.lo).natAbs ≤ 2^200)
    {s : Nat} (hs : s ≤ 55) : finite (scaled f (BitVec.ofNat 32 s)).hi ∧ finite (scaled f (BitVec.ofNat 32 s)).lo ∧
      2*(val (scaled f (BitVec.ofNat 32 s)).hi*((2^s : Nat) : Int) - val f.hi).natAbs ≤ 2^s ∧
      2*(val (scaled f (BitVec.ofNat 32 s)).lo*((2^s : Nat) : Int) - val f.lo).natAbs ≤ 2^s := by
  unfold scaled
  rw [(by decide : ∀ s < 64, BitVec.slt 0#32 (BitVec.ofNat 32 s) = decide (0 < s)) s (by omega)]
  by_cases s0 : s = 0
  · subst s0
    rw [show decide (0 < 0) = false by decide, Bool.cond_false]
    refine ⟨f1, f2, ?_, ?_⟩ <;> simp
  · rw [decide_eq_true (show 0 < s by omega), Bool.cond_true]
    obtain ⟨fc, hc⟩ := shift_word s hs
    have h1 := scale_word f1 fc hc (by omega) s1
    have h2 := scale_word f2 fc hc (by omega) s2
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-! ### The whole reduction -/

theorem index_word {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    (((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32 = BitVec.ofNat 32 (x.toNat/2^23 - 130 + 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (255#32).toNat = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem mant_word {x : W} : ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat = 2^23 + x.toNat%2^23 := by
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#32).toNat = 2^23 by decide, Nat.or_comm, or_add (k := 23) (Nat.mod_lt _ (by decide)) (by decide)]

theorem reduce_words {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ F G s : Nat, ∃ neg : Bool,
    asif_bessel_payne_hanek x = (BitVec.ofNat 32 ((2^23 + x.toNat%2^23)*bits (x.toNat/2^23) % 2^160 / 2^158),
      turn (signed (scaled (parts (BitVec.ofNat 64 (G*2^s/2^62))) (BitVec.ofNat 32 s)) (cond neg 1#32 0#32))) ∧
    F = (2^23 + x.toNat%2^23)*bits (x.toNat/2^23) % 2^158 / 2^32 ∧ s ≤ 55 ∧ 2^63 ≤ G*2^s/2^62 ∧ G*2^s/2^62 < 2^64 ∧ 2^91 ≤ G ∧
      (F:Int) - 2^125 = cond neg (-(G:Int)) G := by
  have mw := mant_word (x := x)
  have ml : ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat < 2^24 := by rw [mw]; omega
  have P : bits (x.toNat/2^23) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨d0, d1, d2, d3, d4, d5, pe, qe, d30, fe⟩ := product_spec P ml
  have g := gap (E := x.toNat/2^23) (m := 2^23 + x.toNat%2^23) (by omega) (by omega) (by omega) (by omega)
  rw [mw, Nat.mul_comm (bits _)] at qe fe
  obtain ⟨g0, g1, g2, g3, n, fo, g29, sg⟩ := fold_spec (f1 := d2) (f2 := d3) (f3 := d4) d30
  have j4 : join4 (d1 &&& 0x3fffffff#32) d2 d3 d4 = (2^23 + x.toNat%2^23)*bits (x.toNat/2^23) % 2^158 / 2^32 := fe
  rw [j4] at sg
  generalize (2^23 + x.toNat%2^23)*bits (x.toNat/2^23) = Y at *
  have big : 2^91 ≤ join4 g0 g1 g2 g3 := by omega
  obtain ⟨s, s55, le, l1, l2⟩ := leading_spec g29 (Nat.le_trans (by decide) big)
  have shape : asif_bessel_payne_hanek x = (BitVec.ofNat 32 (Y % 2^160 / 2^158),
      turn (signed (scaled (parts (BitVec.ofNat 64 (join4 g0 g1 g2 g3*2^s/2^62))) (BitVec.ofNat 32 s)) n)) := by
    have wi := window_eq (x.toNat/2^23 - 130) (by omega)
    rw [show x.toNat/2^23 - 130 + 130 = x.toNat/2^23 by omega] at wi
    rw [reduce_eq, index_word lo hi, wi, pe]
    change (match fold (d1 &&& 0x3fffffff#32) d2 d3 d4 with
      | (f0, neg_r, f3, f2, f1) => match leading f0 f1 f2 f3 with
        | (top64, sh) => (((d1 >>> 30) &&& 3#32), turn (signed (scaled (parts top64) sh) neg_r))) = _
    rw [fo]
    dsimp only
    rw [le]
    dsimp only
    rw [qe]
  rcases sg with ⟨n0, sg⟩ | ⟨n1, sg⟩
  · refine ⟨_, _, s, false, ?_, rfl, s55, l1, l2, big, ?_⟩
    · rw [shape, n0]; rfl
    · rw [Bool.cond_false]; omega
  · refine ⟨_, _, s, true, ?_, rfl, s55, l1, l2, big, ?_⟩
    · rw [shape, n1]; rfl
    · rw [Bool.cond_true]; omega

end AsIf.BesselJ.Run
