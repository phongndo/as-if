import AsIfReal.WindowProbes

/-!
# What a reduction probe reads

Keep the existing word loops and the quadrant and fraction expressions
from the two `reduce_eq` expansions. At the literal table the input words
come from the actual load and alignment loops. For any other table the
interface is the extracted sequence of four or five words.
-/

namespace AsIfReal.WindowProbes

open AsIf AsIf.MathCore AsIf.Observation
open AsIf.BesselJ.Run (bits index_word mant_word TT)

set_option exponentiation.threshold 600

def trig (words : List W) (m : W) : ℕ :=
  let a := Trig.Reduce.product words m
  (((at1 a 1#32) >>> 30) &&& 3#32).toNat * 2^64 +
    (Trig.Reduce.fraction (at1 a 1#32) (at1 a 2#32) (at1 a 3#32)).toNat

def bessel (words : List W) (m : W) : ℕ :=
  let a := BesselJ.Run.product words m
  (((at1 a 1#32) >>> 30) &&& 3#32).toNat * 2^126 +
    BesselJ.Run.join4 (at1 a 1#32 &&& 0x3fffffff#32)
      (at1 a 2#32) (at1 a 3#32) (at1 a 4#32)

theorem trig_word {P : ℕ} (hP : P < 2^128) {m : W} (hm : m.toNat < 2^24) :
    trig (Trig.Reduce.words4 P) m = P*m.toNat / 2^62 % 2^66 := by
  obtain ⟨d0,d1,d2,d3,d4,eq,quad,frac⟩ := Trig.Reduce.product_spec hP hm
  unfold trig
  rw [eq]
  change ((d1 >>> 30) &&& 3#32).toNat * 2^64 + (Trig.Reduce.fraction d1 d2 d3).toNat = _
  rw [quad, frac, BitVec.toNat_ofNat]
  generalize P*m.toNat = y
  clear * - y
  omega

theorem bessel_word {P : ℕ} (hP : P < 2^160) {m : W} (hm : m.toNat < 2^24) :
    bessel (BesselJ.Run.words5 P) m = P*m.toNat / 2^32 % 2^128 := by
  obtain ⟨d0,d1,d2,d3,d4,d5,eq,quad,_,frac⟩ := BesselJ.Run.product_spec hP hm
  unfold bessel
  rw [eq]
  change ((d1 >>> 30) &&& 3#32).toNat * 2^126 +
    BesselJ.Run.join4 (d1 &&& 0x3fffffff#32) d2 d3 d4 = _
  unfold BesselJ.Run.join4
  rw [quad, frac, BitVec.toNat_ofNat]
  generalize P*m.toNat = y
  clear * - y
  omega

def productRead (t : ℕ) (p : Probe) : ℤ :=
  let c := slice t (26 + p.shift) p.width
  let m := BitVec.ofNat 32 p.m.toNat
  if p.width = 160 then bessel (BesselJ.Run.words5 c) m
  else trig (Trig.Reduce.words4 c) m

theorem productRead_eq (t : ℕ) (p : Probe) : productRead t p = read (view t) p := by
  have normal := p.normal
  have mant : (BitVec.ofNat 32 p.m.toNat).toNat = p.m.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have small : (BitVec.ofNat 32 p.m.toNat).toNat < 2^24 := by omega
  have bound : slice t (26 + p.shift) p.width < 2^p.width := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [read, productRead, crop, WindowSlack.window]
  split
  · next h =>
    rw [h] at bound ⊢
    rw [bessel_word bound small, mant, Nat.mul_comm]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  · next h =>
    have w : p.width = 128 := by have := p.shape; omega
    rw [w] at bound ⊢
    rw [trig_word bound small, mant, Nat.mul_comm]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]

theorem suite_iff (t : ℕ) :
    Verification.agrees productRead suite t TT ↔ view t = target := by
  simp only [Verification.agrees, productRead_eq]
  refine ⟨sufficient (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
  intro eq p _
  rw [eq]
  rfl

theorem equivalent (t : ℕ) :
    (∀ p, productRead t p = productRead TT p) ↔ view t = target := by
  constructor
  · exact fun h => (suite_iff _).mp fun p _ => h p
  · intro eq p
    rw [productRead_eq, productRead_eq, eq]
    rfl

/-- The bit-field expressions common to both reducers. -/
def index (x : W) := (((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32
def mantissa (x : W) := (x &&& 0x7fffff#32) ||| 0x800000#32

def forTrig (x : W) (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : Probe :=
  ⟨286 - x.toNat/2^23, 128, (mantissa x).toNat, by omega, by
    unfold mantissa
    rw [mant_word]
    omega⟩

def forBessel (x : W) (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : Probe :=
  ⟨254 - x.toNat/2^23, 160, (mantissa x).toNat, by omega, by
    unfold mantissa
    rw [mant_word]
    omega⟩

theorem trig_source {x : W} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    ↑(trig (Trig.Reduce.window (index x)) (mantissa x)) = productRead TT (forTrig x lo hi) := by
  have wi := Trig.Reduce.window_eq (x.toNat/2^23 - 142) (by omega)
  rw [show x.toNat/2^23 - 142 + 142 = x.toNat/2^23 by omega,
      show x.toNat/2^23 - 142 + 22 = x.toNat/2^23 - 130 + 10 by omega] at wi
  have val : bits (x.toNat/2^23)/2^32 = slice TT (26+(286-x.toNat/2^23)) 128 := by
    unfold bits slice
    rw [show (2^160 : ℕ) = 2^32 * 2^128 by decide +kernel, Nat.mod_mul_right_div_self,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 280-x.toNat/2^23+32 = 26+(286-x.toNat/2^23) by omega]
  unfold index
  rw [index_word (by omega) hi, wi, val]
  simp only [productRead, forTrig, Int.toNat_natCast, BitVec.ofNat_toNat]
  rfl

theorem bessel_source {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    ↑(bessel (BesselJ.Run.window (index x)) (mantissa x)) = productRead TT (forBessel x lo hi) := by
  have wi := BesselJ.Run.window_eq (x.toNat/2^23 - 130) (by omega)
  rw [show x.toNat/2^23 - 130 + 130 = x.toNat/2^23 by omega] at wi
  have val : bits (x.toNat/2^23) = slice TT (26+(254-x.toNat/2^23)) 160 := by
    unfold bits slice
    rw [show 280-x.toNat/2^23 = 26+(254-x.toNat/2^23) by omega]
  unfold index
  rw [index_word lo hi, wi, val]
  simp only [productRead, forBessel, Int.toNat_natCast, BitVec.ofNat_toNat, ite_true]
  rfl

end AsIfReal.WindowProbes
