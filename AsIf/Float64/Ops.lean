import AsIf.Float64.Lane
import AsIf.Float.IEEE754
import AsIf.Float.ProdEven

/-! Products, fused operations, quotients and roots of binary64 words. -/

namespace AsIf.Float64
open Grid Fused EFT EFT.Product

set_option exponentiation.threshold 2200
variable {a b c p e : Word}

def mul (a b : Word) : Word :=
  BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 ((read F a.toNat).mul (read F b.toNat)))

def fused (a b c : Word) : Word :=
  BitVec.ofNat 64
    (fma F .nearest 0x7ff8000000000000 (read F a.toNat) (read F b.toNat) (read F c.toNat))

def div (a b : Word) : Word :=
  BitVec.ofNat 64 (IEEE754.fdiv F .rn 0x7ff8000000000000 a.toNat b.toNat)

def sqrt (a : Word) : Word :=
  BitVec.ofNat 64 (IEEE754.fsqrt F .rn 0x7ff8000000000000 a.toNat)

def prodError (a b : Word) : Word := fused a b (neg (mul a b))

structure RoundedWord (x : Int) (w : Word) : Prop where
  iff : finite w ↔ round F (scale F) x.natAbs < F.inf
  spec : finite w → Rounded F x (val w)

/-- The rounded value of `x` units of `2^-2148`. -/
theorem write_product (x : Int) (z : Bool) :
    RoundedWord x (BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.finite x z))) := by
  let w := BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.finite x z))
  have bound : write F .nearest 0x7ff8000000000000 (.finite x z) < 2^64 :=
    write_bound (f := F) (by decide) _ _
  have enc : w.toNat = F.pack (negative x z) (round F (scale F) x.natAbs) := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    rfl
  have room := Nat.lt_of_le_of_lt (round_correct F (positive F) x.natAbs).1 F.room
  have fin : finite w ↔ round F (scale F) x.natAbs < F.inf := by
    unfold finite
    rw [enc,(Format.packed _ room).1]
  obtain ⟨mag,pos,neg⟩ := packed_value room enc (by rintro rfl; decide +kernel)
  exact ⟨fin,fun h => ⟨fin.mp h,mag,pos,neg⟩⟩

theorem mul_result (ha : finite a) (hb : finite b) :
    RoundedWord (val a*val b) (mul a b) := by
  unfold mul
  rw [read_val ha,read_val hb]
  exact write_product _ _

theorem fused_result (ha : finite a) (hb : finite b) (hc : finite c) :
    RoundedWord (val a*val b + val c*(scale F : Int)) (fused a b c) := by
  unfold fused
  rw [read_val ha,read_val hb,read_val hc]
  exact write_product _ _

structure ProductResult (a b p e : Word) : Prop where
  high : finite p
  low : finite e
  product : Rounded F (val a*val b) (val p)
  residual : Rounded F (val a*val b - (scale F : Int)*val p) (val e)
  closest : Closest F (val a*val b) (val p + val e)

/-- TwoProd with a fused operation. The pair is the exact product when that lies on the grid. -/
theorem product_result (ha : finite a) (hb : finite b) (hp : finite (mul a b)) :
    ProductResult a b (mul a b) (prodError a b) := by
  have h := (mul_result ha hb).spec hp
  have g := fused_result ha hb (finite_neg hp)
  rw [neg_val,Int.neg_mul,Int.mul_comm (val (mul a b)),← Int.sub_eq_add_neg] at g
  have he := g.iff.mpr (residual_round (fits ha) (fits hb) h).1
  have er := g.spec he
  exact ⟨hp,he,h,er,Product.twoProd (fits ha) (fits hb) h er⟩

theorem ProductResult.exact (h : ProductResult a b p e) :
    val a*val b = (scale F : Int)*(val p + val e) ↔ (scale F : Int) ∣ val a*val b :=
  h.closest.exact_iff

/-! TwoSum -/

def residual (a b : Word) : Word :=
  let s := add a b
  let v := sub s a
  add (sub a (sub s v)) (sub b v)

/-- **TwoSum.** The error of a rounded sum is a word, and six operations find it. The first
difference must be finite, which only an operand near the overflow threshold can prevent. -/
theorem twoSum_exact (ha : finite a) (hb : finite b) (hs : finite (add a b))
    (hv : finite (sub (add a b) a)) :
    RN F (val a + val b) (val (add a b)) ∧ finite (residual a b) ∧
      val (add a b) + val (residual a b) = val a + val b := by
  have sr := (add_result ha hb).spec hs
  have vr := (sub_result hs ha).spec hv
  obtain ⟨fp,fu,fw⟩ := components (by decide) (fits ha) (fits hb) sr vr
  obtain ⟨hp,ep⟩ := (sub_result hs hv).exact fp
  rw [← ep] at fu
  obtain ⟨hu,eu⟩ := (sub_result ha hp).exact fu
  obtain ⟨hw,ew⟩ := (sub_result hb hv).exact fw
  have h := add_result hu hw
  rw [eu,ew,ep,show val a - (val (add a b) - val (sub (add a b) a)) +
      (val b - val (sub (add a b) a)) = val a + val b - val (add a b) by omega] at h
  obtain ⟨hr,er⟩ := h.exact (sr.residual (fits ha) (fits hb))
  refine ⟨sr,hr,?_⟩
  unfold residual
  dsimp only
  rw [er]
  omega

/-- **FastTwoSum.** Three operations suffice for operands in order. -/
theorem fastTwoSum_exact (ha : finite a) (hb : finite b) (hs : finite (add a b))
    (order : (val b).natAbs ≤ (val a).natAbs) :
    RN F (val a + val b) (val (add a b)) ∧ finite (sub b (sub (add a b) a)) ∧
      val (add a b) + val (sub b (sub (add a b) a)) = val a + val b := by
  have sr := (add_result ha hb).spec hs
  have fv := sr.difference (fits ha) (fits hb) order
  obtain ⟨hv,ev⟩ := (sub_result hs ha).exact fv
  have h := sub_result hb hv
  rw [ev,show val b - (val (add a b) - val a) = val a + val b - val (add a b) by omega] at h
  obtain ⟨hr,er⟩ := h.exact (sr.residual (fits ha) (fits hb))
  exact ⟨sr,hr,by rw [er]; omega⟩

end AsIf.Float64
