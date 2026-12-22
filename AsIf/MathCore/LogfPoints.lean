import AsIf.MathCore.LogfNear
import AsIf.MathCore.LogfEval
import AsIf.MathCore.Log2Side

/-!
The inputs of `logf` that the walks over midpoints list. The kernel runs the arithmetic on each of them. The
result lies between the same midpoints as the exact polynomial, except for the inputs that the C function
looks up in a table.
-/

namespace AsIf.Logf
open Poly Program MathCore EFT.Lane LogTools
open Log2 (reciprocals raised reduceC significand word valid)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-! One input. -/

/-- Registers 0 and 1 hold the significand and the reciprocal, 9 and 11 the reduced argument. -/
def reduceM : List Macro := [.op (.const 0xbf800000#32), .prod 0 1, .op (.twoSum 3 2), .op (.add 7 5), .fast 6 8]

theorem reduce_eq (s c : W) : reduceC s c = ⟨get (run (expand 2 reduceM) [s, c]) 9,
    get (run (expand 2 reduceM) [s, c]) 11⟩ := rfl

/-- The programs with integer constants. -/
def reduceI : List Inst := [
  .const (-713623846352979940529142984724747568191373312), .prod 0 1, .twoSum 3 2, .add 7 5,
  .fast 6 8]
def bodyI : List Inst := [
  .const 79291539074432435963200719593330645479194624,
  .const (-89202980794122492566142873090593446023921664), .fused 0 2 3,
  .const 101946268322064548481017704916588144988520448, .fused 0 4 5,
  .const (-118937311270104645514632825197610088779481088), .fused 0 6 7,
  .const 142724771397360781361693993591040810086825984,
  .const (-2126764824947130402351826333866131456), .mul 0 8, .twoSum 9 11, .add 13 10,
  .fast 12 14, .const (-178405961588244985132285746181186892047843328), .const 0, .prod 15 0,
  .fused 17 0 22, .fused 15 1 23, .fast 20 24, .twoSum 18 25, .twoSum 19 27, .add 29 30,
  .fast 28 32, .add 35 31, .fast 33 36, .const 237874622540209291029265650395220177558962176,
  .const (-7089216188794651360191871237612371968), .prod 37 0, .fused 39 0 44, .fused 37 1 45,
  .fast 42 46, .twoSum 40 47, .twoSum 41 49, .add 51 52, .fast 50 54, .add 57 53, .fast 55 58,
  .const (-356811923176489970264571492362373784095686656), .prod 59 0, .fused 61 0 65,
  .fused 59 1 66, .fast 63 67, .twoSum 62 68, .twoSum 19 70, .add 72 73, .fast 71 75, .add 78 74,
  .fast 76 79, .prod 0 0, .fused 1 0 85, .fused 0 1 86, .fast 83 87, .prod 80 88, .fused 82 88 93,
  .fused 80 90 94, .fast 91 95, .twoSum 0 96, .twoSum 1 98, .add 100 101, .fast 99 103,
  .add 106 102, .fast 104 107]
def tailI : List Inst := [
  .twoSum 2 4, .add 6 3, .fast 5 7, .const 494646358439118383336582547474078384059842560,
  .const (-1359206664829713270019802594384281600), .prod 8 11, .fused 10 11 15, .fused 8 12 16,
  .fast 13 17, .twoSum 18 0, .twoSum 20 1, .add 22 23, .fast 21 25, .add 28 24, .fast 26 29,
  .const (-62678893627570706642278285312), .mul 8 33, .twoSum 30 34, .add 36 32, .fast 35 37]

theorem compiled : reduceM.map compile = reduceI ∧ bodyM.map compile = bodyI ∧ tailM.map compile = tailI := by
  decide +kernel

theorem good : allGood reduceM 2 = true ∧ allGood bodyM 2 = true ∧ allGood tailM 5 = true := by decide +kernel

theorem sizes : ((expand 2 reduceM).map width).sum = 10 ∧ (body.map width).sum = 109 ∧ (tail.map width).sum = 36 := by
  decide +kernel

/-- `raised 0 coeffs`. -/
def steps : List Int := [
  0x0,
  0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2aaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000000000000000,
  -0x400000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x6666666666666666666666666000000000000000000000000000000000000000000000000,
  -0xaaaaaaaaaaaaaaaaaaaaaaaac0000000000000000000000000000000000000000,
  0x1249249249249249249249249000000000000000000000000000000000,
  -0x20000000000000000000000000000000000000000000000000,
  0x38e38e38e38e38e38e38e38e400000000000000000,
  -0x6666666666666666666666668000000000,
  0xba2e8ba2e8ba2e8ba2e8ba2e80]

theorem steps_eq : raised 0 coeffs = steps := by decide +kernel

/-- The rounded sum of two words whose values add up to `S`. -/
noncomputable def sumCode (S : Int) : W :=
  BitVec.ofNat 32 (roundOnce (S.natAbs*2^149) + cond (decide (S < 0)) (2^31) 0)

theorem sum_word {h l : W} (fh : finite h) (fl : finite l) (ne : val h + val l ≠ 0) :
    fadd h l = sumCode (val h + val l) := by
  obtain ⟨c, top⟩ := sum_code fh fl ne
  apply BitVec.eq_of_toNat_eq
  unfold sumCode
  rw [c, roundOnce_eq, ← roundTo_eq, cancel_scale F (Nat.pow_pos (by decide)), Bool.cond_decide, toNat_small]
  split <;> omega

/-- Run the arithmetic on the input `2^e*(1 + m/2^23)` and compare the sum with the polynomial. -/
noncomputable def pointOk (m : Nat) (e : Int) : Bool :=
  forceNat ((m+2^16)/2^17) fun j => forceNat (reciprocals.getD j 0) fun I =>
  forceInt (((I*2^141 : Nat) : Int)) fun c => forceInt (((2^23+m)*2^126 : Nat) : Int) fun s =>
  evalI reduceI [c, s] 2 fun r => evalI bodyI [at_ r 12 11, at_ r 12 9] 2 fun b =>
  forceInt (val (ASIF_LOG2_HI.getD j 0)) fun hi => forceInt (val (ASIF_LOG2_LO.getD j 0)) fun lo =>
  forceInt (e*2^149) fun w => evalI tailI [w, lo, hi, at_ b 111 110, at_ b 111 108] 5 fun t =>
  forceInt (Int.add (at_ t 41 38) (at_ t 41 40)) fun S => !decide (S = 0) &&
  forceInt (centers.getD j 0*2^348 + eval steps (arg j m) + e*(ln2*2^348)) fun P =>
  forceWord (sumCode S) fun y => sideOk P y

/-- The rounded result, without the table of hard cases. -/
def roundC (j m : Nat) (e : Int) : W := fadd (sumC j m (Log2.expWord e)).hi (sumC j m (Log2.expWord e)).lo

theorem point_sound {m : Nat} {e : Int} (h : pointOk m e = true) (hm : m < 2^23) (e1 : -149 ≤ e) (e2 : e < 128) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) := by
  have hj : (m+2^16)/2^17 < 65 := by omega
  simp only [pointOk, forceNat_eq, forceInt_eq] at h
  obtain ⟨fw, vw⟩ := Log2.exp_word e1 e2
  obtain ⟨fs, vs⟩ := Log2.significand_val hm
  unfold roundC sumC target
  rw [reduce_eq, steps_eq]
  generalize (m+2^16)/2^17 = j at *
  have cl := Log2.cell hj
  obtain ⟨fc, fhi, flo, vc, -, -, -, -, -, -, -⟩ := cl
  have two {a b : W} (fa : finite a) (fb : finite b) : Values [val b, val a] [a, b] :=
    ⟨rfl, fun i hi => by match i, hi with | 0, _ => exact ⟨fa, rfl⟩ | 1, _ => exact ⟨fb, rfl⟩⟩
  -- The reduction.
  rw [← compiled.1] at h
  obtain ⟨r, vr, h⟩ := evalI_sound reduceM (ws := [significand m, ASIF_LOG2_INVC.getD j 0]) good.1
    (by have := two fs fc; rwa [vs, vc] at this) h
  change Values r (run (expand 2 reduceM) _) at vr
  have len : (run (expand 2 reduceM) [significand m, ASIF_LOG2_INVC.getD j 0]).length = 12 := by
    rw [run_length, sizes.1]; rfl
  have r1 := vr.2 9 (by rw [len]; decide)
  have r2 := vr.2 11 (by rw [len]; decide)
  rw [len] at r1 r2
  rw [r1.2, r2.2, ← compiled.2.1] at h
  replace r1 := r1.1
  replace r2 := r2.1
  clear vr len
  generalize get (run (expand 2 reduceM) [significand m, ASIF_LOG2_INVC.getD j 0]) 9 = a at *
  generalize get (run (expand 2 reduceM) [significand m, ASIF_LOG2_INVC.getD j 0]) 11 = b at *
  -- The polynomial.
  obtain ⟨p, vp, h⟩ := evalI_sound bodyM (ws := [a, b]) good.2.1 (two r1 r2) h
  change Values p (run (expand 2 bodyM) _) at vp
  rw [body_macros] at vp
  have len : (run body [a, b]).length = 111 := by rw [run_length, sizes.2.1]; rfl
  have p1 := vp.2 108 (by rw [len]; decide)
  have p2 := vp.2 110 (by rw [len]; decide)
  rw [len] at p1 p2
  rw [p1.2, p2.2, ← compiled.2.2] at h
  replace p1 := p1.1
  replace p2 := p2.1
  clear vp len
  rw [body_eq]
  dsimp only
  generalize get (run body [a, b]) 108 = p at *
  generalize get (run body [a, b]) 110 = q at *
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
    good.2.2 five h
  change Values t (run (expand 5 tailM) _) at vt
  rw [tail_macros] at vt
  rw [tail_eq]
  dsimp only
  have len : (run tail [p, q, ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0, Log2.expWord e]).length = 41 := by
    rw [run_length, sizes.2.2]; rfl
  have t1 := vt.2 38 (by rw [len]; decide)
  have t2 := vt.2 40 (by rw [len]; decide)
  rw [len] at t1 t2
  rw [t1.2, t2.2] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, forceWord_eq] at h
  obtain ⟨ne, h⟩ := h
  rw [sum_word t1.1 t2.1 ne]
  exact side_of_check h

/-! The lists of the walks. -/

/-- Inputs from 0x3f7c0000 to 0x3f820000 take another path. -/
def generic (e : Int) (m : Nat) : Bool :=
  !(decide (e = 0) && Nat.ble m 0x20000) && !(decide (e = -1) && Nat.ble 0x7c0000 m)

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG.map fun l => at1 l 0#32

noncomputable def inputOk (m : Nat) (e : Int) : Bool :=
  !generic e m || (!valid e m || (pointOk m e || hardWords.contains (word e m)))

/-- An entry of a walk: `n` counts units in the last place for the exponent `e`. From `2^24` on, the
exponent of the input is `e+1`, and an odd `n` is not an input. -/
noncomputable def hitOk (x : Nat × Nat × Int) : Bool :=
  cond (Nat.blt x.2.1 (2^24)) (forceNat (x.2.1-2^23) fun m => inputOk m x.2.2)
    (cond (Nat.beq (x.2.1%2) 1) true
      (forceNat (x.2.1/2-2^23) fun m => forceInt (x.2.2+1) fun e => inputOk m e))

theorem input_sound {m : Nat} {e : Int} (h : inputOk m e = true) (hm : m < 2^23) (e1 : -149 ≤ e) (e2 : e < 128)
    (g : generic e m = true) (v : valid e m = true) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
  simp only [inputOk, g, v, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h.imp (point_sound · hm e1 e2) List.contains_iff_mem.mp

theorem hit_sound {t n m d : Nat} {e : Int} (h : hitOk (t, n, e) = true) (hm : m < 2^23) (hd : d ≤ 1)
    (hn : n = (2^23+m)*2^d) (e1 : -149 ≤ e+d) (e2 : e+d < 128) (g : generic (e+d) m = true)
    (v : valid (e+d) m = true) :
    Side (target ((m+2^16)/2^17) m (e+d)) (roundC ((m+2^16)/2^17) m (e+d)) ∨ word (e+d) m ∈ hardWords := by
  subst hn
  simp only [hitOk, forceNat_eq, forceInt_eq] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · rw [Nat.pow_zero, Nat.mul_one, Nat.blt_eq.mpr (by omega), Nat.add_sub_cancel_left, Bool.cond_true] at h
    rw [Int.natCast_zero, Int.add_zero] at *
    exact input_sound h hm e1 e2 g v
  · rw [Nat.pow_one, Bool.eq_false_iff.mpr fun e => absurd (Nat.blt_eq.mp e) (by omega), Bool.cond_false,
      Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel_left] at h
    exact input_sound h hm e1 e2 g v

/-- The relative distance from midpoints that the walks need, in units of `2^-60`. It serves the exponents
`e` and `e+1`. -/
def grain (e : Int) : Nat := (if 0 ≤ e then e.toNat+3 else (1-e).toNat)*30720 + 2600

end AsIf.Logf
