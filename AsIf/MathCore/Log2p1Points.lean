import AsIf.MathCore.Log2p1Core
import AsIf.MathCore.Log10Points

/-!
One input of the main branch of `log2p1f`: the kernel runs the arithmetic of `asif_mc_log2_df` on the
significand `1 + m/2^23`, the low word `ml` and the exponent `e`, and compares the sum with the
exact polynomial.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT.Lane LogTools
open Log2 (reciprocals significand body tail)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

def reduceM : List Macro := reduction.map .op
def tailM : List Macro := tail.map .op

theorem reduce_macros : expand 3 reduceM = reduction := rfl
theorem tail_macros : expand 5 tailM = tail := rfl

/-- The programs with integer constants. -/
def reduceI : List Inst := [
  .const (-713623846352979940529142984724747568191373312), .mul 0 2, .neg 4, .fused 0 2 5,
  .fused 1 2 6, .add 4 7, .sub 8 4, .sub 7 9, .twoSum 8 3, .add 12 10, .add 11 13, .sub 14 11,
  .sub 13 15]
def tailI : List Inst := [
  .twoSum 2 0, .twoSum 3 1, .add 6 7, .add 5 9, .sub 10 5, .sub 9 11, .add 12 8, .add 10 13,
  .sub 14 10, .sub 13 15, .twoSum 14 4, .add 18 16, .add 17 19, .sub 20 17, .sub 19 21]

theorem compiled : reduceM.map compile = reduceI ∧ tailM.map compile = tailI := by decide +kernel

theorem good : allGood reduceM 3 = true ∧ allGood tailM 5 = true := by decide +kernel

theorem sizes : (reduction.map width).sum = 14 ∧ (tail.map width).sum = 18 := by decide +kernel

/-- Run the arithmetic on `y.hi = 2^e*(1 + m/2^23)` with the low word `v/2^149` and compare the sum
with the polynomial. -/
noncomputable def pointOk (m : Nat) (v e : Int) : Bool :=
  forceNat ((m+2^16)/2^17) fun j => forceNat (reciprocals.getD j 0) fun I =>
  forceInt (((I*2^141 : Nat) : Int)) fun c => forceInt (((2^23+m)*2^126 : Nat) : Int) fun s =>
  evalI reduceI [c, v, s] 3 fun r => evalI Log10.bodyI [at_ r 17 16, at_ r 17 14] 2 fun b =>
  forceInt (val (ASIF_LOG2_HI.getD j 0)) fun hi => forceInt (val (ASIF_LOG2_LO.getD j 0)) fun lo =>
  forceInt (e*2^149) fun w => evalI tailI [w, lo, hi, at_ b 110 109, at_ b 110 107] 5 fun t =>
  forceInt (Int.add (at_ t 23 20) (at_ t 23 22)) fun S => !decide (S = 0) &&
  forceInt (target j m v e) fun P => forceWord (Logf.sumCode S) fun y => sideOk P y

/-- The rounded result of the main branch, without the table of hard cases. -/
def roundC (m : Nat) (l : W) (e : Int) : W :=
  fadd (sumC ((m+2^16)/2^17) m l (Log2.expWord e)).hi (sumC ((m+2^16)/2^17) m l (Log2.expWord e)).lo

theorem point_sound {m : Nat} {l : W} {e : Int} (h : pointOk m (val l) e = true) (hm : m < 2^23)
    (fl : finite l) (e1 : -149 ≤ e) (e2 : e < 128) :
    Side (target ((m+2^16)/2^17) m (val l) e) (roundC m l e) := by
  have hj : (m+2^16)/2^17 < 65 := by omega
  simp only [pointOk, forceNat_eq, forceInt_eq] at h
  obtain ⟨fw, vw⟩ := Log2.exp_word e1 e2
  obtain ⟨fs, vs⟩ := Log2.significand_val hm
  unfold roundC sumC
  rw [reduce_eq]
  generalize (m+2^16)/2^17 = j at *
  obtain ⟨fc, fhi, flo, vc, -, -, -, -, -, -, -⟩ := Log2.cell hj
  have three : Values [val (ASIF_LOG2_INVC.getD j 0), val l, val (significand m)]
      [significand m, l, ASIF_LOG2_INVC.getD j 0] :=
    ⟨rfl, fun i hi => by
      match i, hi with
      | 0, _ => exact ⟨fs, rfl⟩
      | 1, _ => exact ⟨fl, rfl⟩
      | 2, _ => exact ⟨fc, rfl⟩⟩
  -- The reduction.
  rw [← compiled.1] at h
  obtain ⟨r, vr, h⟩ := evalI_sound reduceM (ws := [significand m, l, ASIF_LOG2_INVC.getD j 0]) good.1
    (by rwa [vs, vc] at three) h
  change Values r (run (expand 3 reduceM) _) at vr
  rw [reduce_macros] at vr
  have len : (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]).length = 17 := by
    rw [run_length, sizes.1]; rfl
  have r1 := vr.2 14 (by rw [len]; decide)
  have r2 := vr.2 16 (by rw [len]; decide)
  rw [len] at r1 r2
  rw [r1.2, r2.2, ← Log10.compiled.2.1] at h
  replace r1 := r1.1
  replace r2 := r2.1
  clear vr len
  generalize get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 14 = a at *
  generalize get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 16 = b at *
  -- The polynomial.
  have two : Values [val b, val a] [a, b] :=
    ⟨rfl, fun i hi => by match i, hi with | 0, _ => exact ⟨r1, rfl⟩ | 1, _ => exact ⟨r2, rfl⟩⟩
  obtain ⟨p, vp, h⟩ := evalI_sound Log10.bodyM (ws := [a, b]) Log10.good.2.1 two h
  change Values p (run (expand 2 Log10.bodyM) _) at vp
  rw [Log10.body_macros] at vp
  have len : (run body [a, b]).length = 110 := by rw [run_length, Log10.sizes.2.1]; rfl
  have p1 := vp.2 107 (by rw [len]; decide)
  have p2 := vp.2 109 (by rw [len]; decide)
  rw [len] at p1 p2
  rw [p1.2, p2.2, ← compiled.2] at h
  replace p1 := p1.1
  replace p2 := p2.1
  clear vp len
  rw [Log2.body_eq]
  dsimp only
  generalize get (run body [a, b]) 107 = p at *
  generalize get (run body [a, b]) 109 = q at *
  -- The table entry and the exponent.
  rw [← vw] at h
  have five : Values [val (Log2.expWord e), val (ASIF_LOG2_LO.getD j 0), val (ASIF_LOG2_HI.getD j 0), val q, val p]
      [p, q, ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0, Log2.expWord e] :=
    ⟨rfl, fun i hi => by
      match i, hi with
      | 0, _ => exact ⟨p1, rfl⟩
      | 1, _ => exact ⟨p2, rfl⟩
      | 2, _ => exact ⟨fhi, rfl⟩
      | 3, _ => exact ⟨flo, rfl⟩
      | 4, _ => exact ⟨fw, rfl⟩⟩
  obtain ⟨t, vt, h⟩ := evalI_sound tailM (ws := [p, q, ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0, Log2.expWord e])
    good.2 five h
  change Values t (run (expand 5 tailM) _) at vt
  rw [tail_macros] at vt
  rw [Log2.tail_eq]
  dsimp only
  have len : (run tail [p, q, ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0, Log2.expWord e]).length = 23 := by
    rw [run_length, sizes.2]; rfl
  have t1 := vt.2 20 (by rw [len]; decide)
  have t2 := vt.2 22 (by rw [len]; decide)
  rw [len] at t1 t2
  rw [t1.2, t2.2] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, forceWord_eq] at h
  obtain ⟨ne, h⟩ := h
  rw [Logf.sum_word t1.1 t2.1 ne]
  exact side_of_check h

end AsIf.Log2p1
