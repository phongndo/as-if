import AsIf.Float.Lane
import AsIf.Float.ProdEven

/-! Connect the grid theorem to finite binary32 inputs, the product
and the single-rounded FMA with the product sign bit flipped. -/

namespace AsIf.EFT.Lane
open Grid Fused Product
variable {a b c p e : Word}

def mul (a b : Word) : Word :=
  BitVec.ofNat 32 (write F .nearest 0x7fc00000 ((read F a.toNat).mul (read F b.toNat)))

def fused (a b c : Word) : Word :=
  BitVec.ofNat 32 (fma F .nearest 0x7fc00000 (read F a.toNat) (read F b.toNat) (read F c.toNat))

def prodError (a b : Word) : Word := fused a b (neg (mul a b))

structure RoundedWord (x : Int) (w : Word) : Prop where
  iff : finite w ↔ round F (scale F) x.natAbs < F.inf
  spec : finite w → Rounded F x (val w)

private theorem write_product (x : Int) (z : Bool) :
    RoundedWord x (BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite x z))) := by
  let w := BitVec.ofNat 32 (write F .nearest 0x7fc00000 (.finite x z))
  have bound : write F .nearest 0x7fc00000 (.finite x z) < 2^32 :=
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
  ties : 2*(val a*val b - (scale F : Int)*(val p + val e)).natAbs = scale F →
      (val p + val e)%2 = 0

theorem product_result (ha : finite a) (hb : finite b) (hp : finite (mul a b)) :
    ProductResult a b (mul a b) (prodError a b) := by
  have h := (mul_result ha hb).spec hp
  have g := fused_result ha hb (finite_neg hp)
  rw [neg_val,Int.neg_mul,Int.mul_comm (val (mul a b)),← Int.sub_eq_add_neg] at g
  have he := g.iff.mpr (residual_round (fits ha) (fits hb) h).1
  have er := g.spec he
  exact ⟨hp,he,h,er,Product.twoProd (fits ha) (fits hb) h er,Product.even h er⟩

theorem ProductResult.exact (h : ProductResult a b p e) :
    val a*val b = (scale F : Int)*(val p + val e) ↔ (scale F : Int) ∣ val a*val b :=
  h.closest.exact_iff

end AsIf.EFT.Lane
