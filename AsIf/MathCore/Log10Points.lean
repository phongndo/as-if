import AsIf.MathCore.Log10Near
import AsIf.MathCore.LogfPoints

/-!
The inputs of `log10f` that the walks over midpoints list. The kernel runs the arithmetic on each of them. The
result lies between the same midpoints as the exact polynomial, except for the inputs that the C function
looks up in a table.
-/

namespace AsIf.Log10
open Poly Program MathCore EFT.Lane LogTools
open Log2 (reciprocals raised reduceC significand word valid body bodyC body_eq coeffs line)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-! One input. -/

/-- Registers 0 and 1 hold the significand and the reciprocal, 9 and 11 the reduced argument. -/
def reduceM : List Macro := [.op (.const 0xbf800000#32), .prod 0 1, .op (.twoSum 3 2), .op (.add 7 5), .fast 6 8]

theorem reduce_eq (s c : W) : reduceC s c = ⟨get (run (expand 2 reduceM) [s, c]) 9,
    get (run (expand 2 reduceM) [s, c]) 11⟩ := rfl

/-- `body` with its fast two-sums and products. -/
def bodyM : List Macro := [
  .op (.const 0x3e530bb1#32), .op (.const 0xbe76384f#32), .op (.fused 0 2 3),
  .op (.const 0x3e93bb63#32), .op (.const 0xb2710640#32), .op (.mul 0 4), .op (.twoSum 5 7),
  .op (.add 9 6), .fast 8 10, .op (.const 0xbeb8aa3b#32), .op (.const 0xb1a57060#32), .prod 11 0,
  .op (.fused 13 0 18), .op (.fused 11 1 19), .fast 16 20, .op (.twoSum 14 21),
  .op (.twoSum 15 23), .op (.add 25 26), .fast 24 28, .op (.add 31 27), .fast 29 32,
  .op (.const 0x3ef6384f#32), .op (.const 0xb1717f01#32), .prod 33 0, .op (.fused 35 0 40),
  .op (.fused 33 1 41), .fast 38 42, .op (.twoSum 36 43), .op (.twoSum 37 45), .op (.add 47 48),
  .fast 46 50, .op (.add 53 49), .fast 51 54, .op (.const 0xbf38aa3b#32),
  .op (.const 0xb2257060#32), .prod 55 0, .op (.fused 57 0 62), .op (.fused 55 1 63), .fast 60 64,
  .op (.twoSum 58 65), .op (.twoSum 59 67), .op (.add 69 70), .fast 68 72, .op (.add 75 71),
  .fast 73 76, .op (.const 0x3fb8aa3b#32), .op (.const 0x32a57060#32), .prod 77 0,
  .op (.fused 79 0 84), .op (.fused 77 1 85), .fast 82 86, .op (.twoSum 80 87),
  .op (.twoSum 81 89), .op (.add 91 92), .fast 90 94, .op (.add 97 93), .fast 95 98, .prod 99 0,
  .op (.fused 101 0 104), .op (.fused 99 1 105), .fast 102 106]

theorem body_macros : expand 2 bodyM = body := rfl

/-- The programs with integer constants. -/
def reduceI : List Inst := [
  .const (-713623846352979940529142984724747568191373312), .prod 0 1, .twoSum 3 2, .add 7 5,
  .fast 6 8]
def bodyI : List Inst := [
  .const 147077365687942370365161951116526486250586112,
  .const (-171590265286178081899019101251175808413728768), .fused 0 2 3,
  .const 205908326850472871302284508085776155890679808,
  .const (-10011762463735330251327994285300645888), .mul 0 4, .twoSum 5 7, .add 9 6, .fast 8 10,
  .const (-257385392612355139708865160261535471499214848),
  .const (-3436032869749827660685691866738327552), .prod 11 0, .fused 13 0 18, .fused 11 1 19,
  .fast 16 20, .twoSum 14 21, .twoSum 15 23, .add 25 26, .fast 24 28, .add 31 27, .fast 29 32,
  .const 343180530572356163798038202502351616827457536,
  .const (-2507838976309439469768057019598635008), .prod 33 0, .fused 35 0 40, .fused 33 1 41,
  .fast 38 42, .twoSum 36 43, .twoSum 37 45, .add 47 48, .fast 46 50, .add 53 49, .fast 51 54,
  .const (-514770785224710279417730320523070942998429696),
  .const (-6872065739499655321371383733476655104), .prod 55 0, .fused 57 0 62, .fused 55 1 63,
  .fast 60 64, .twoSum 58 65, .twoSum 59 67, .add 69 70, .fast 68 72, .add 75 71, .fast 73 76,
  .const 1029541570449420558835460641046141885996859392,
  .const 13744131478999310642742767466953310208, .prod 77 0, .fused 79 0 84, .fused 77 1 85,
  .fast 82 86, .twoSum 80 87, .twoSum 81 89, .add 91 92, .fast 90 94, .add 97 93, .fast 95 98,
  .prod 99 0, .fused 101 0 104, .fused 99 1 105, .fast 102 106]
def tailI : List Inst := [
  .twoSum 2 0, .twoSum 3 1, .add 6 7, .add 5 9, .sub 10 5, .sub 9 11, .add 12 8, .add 10 13,
  .sub 14 10, .sub 13 15, .twoSum 14 4, .add 18 16, .fast 17 19,
  .const 214822193593150314821939337614755040073875456,
  .const (-10219799139039985434866421241741312000), .prod 20 23, .fused 22 23 27, .fused 20 24 28,
  .fast 25 29]

theorem compiled : reduceM.map compile = reduceI ∧ bodyM.map compile = bodyI ∧ tailM.map compile = tailI := by
  decide +kernel

theorem good : allGood reduceM 2 = true ∧ allGood bodyM 2 = true ∧ allGood tailM 5 = true := by decide +kernel

theorem sizes : ((expand 2 reduceM).map width).sum = 10 ∧ (body.map width).sum = 108 ∧ (tail.map width).sum = 28 := by
  decide +kernel

/-- `raised 0 coeffs`. -/
def steps : List Int := [
  0x0,
  0x2e2a8eca5705fc2eefa1ffb41a0000000000000000000000000000000000000000000000000000000000000000000000000000000,
  -0x2e2a8eca5705fc2eefa1ffb41c00000000000000000000000000000000000000000000000000000000000000000000000,
  0x3d8e13b87407fae93f82aa4578000000000000000000000000000000000000000000000000000000000000000,
  -0x5c551d94ae0bf85ddf43ff68300000000000000000000000000000000000000000000000000000000,
  0x93bb62877cdff3c9653998a6c000000000000000000000000000000000000000000000000,
  -0xf6384ee1d01feba4fe0aa91600000000000000000000000000000000000000000,
  0x1a61762a7aded93f645c921dc800000000000000000000000000000000,
  -0x2e2a8eca5705fc2eefa1ffb420000000000000000000000000,
  0x5212c4f5f00aa3e1aa038db2000000000000000000,
  -0x93bb62877cdff3c9653998a6c000000000,
  0x10c9a84994022d285723a2cd200]

theorem steps_eq : raised 0 coeffs = steps := by decide +kernel

/-- Run the arithmetic on the input `2^e*(1 + m/2^23)` and compare the sum with the polynomial. -/
noncomputable def pointOk (m : Nat) (e : Int) : Bool :=
  forceNat ((m+2^16)/2^17) fun j => forceNat (reciprocals.getD j 0) fun I =>
  forceInt (((I*2^141 : Nat) : Int)) fun c => forceInt (((2^23+m)*2^126 : Nat) : Int) fun s =>
  evalI reduceI [c, s] 2 fun r => evalI bodyI [at_ r 12 11, at_ r 12 9] 2 fun b =>
  forceInt (val (ASIF_LOG2_HI.getD j 0)) fun hi => forceInt (val (ASIF_LOG2_LO.getD j 0)) fun lo =>
  forceInt (e*2^149) fun w => evalI tailI [w, lo, hi, at_ b 110 109, at_ b 110 107] 5 fun t =>
  forceInt (Int.add (at_ t 33 30) (at_ t 33 32)) fun S => !decide (S = 0) &&
  forceInt (Log2.table.getD j 0*2^348 + eval steps ((((2^23+m)*I : Nat) : Int) - 2^31) + e*2^448) fun P =>
  forceInt (P*lg2/2^100) fun P =>
  forceWord (Logf.sumCode S) fun y => sideOk P y

/-- The rounded result, without the table of hard cases. -/
def roundC (j m : Nat) (e : Int) : W := fadd (sumC j m (Log2.expWord e)).hi (sumC j m (Log2.expWord e)).lo

theorem point_sound {m : Nat} {e : Int} (h : pointOk m e = true) (hm : m < 2^23) (e1 : -149 ≤ e) (e2 : e < 128) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) := by
  have hj : (m+2^16)/2^17 < 65 := by omega
  simp only [pointOk, forceNat_eq, forceInt_eq] at h
  obtain ⟨fw, vw⟩ := Log2.exp_word e1 e2
  obtain ⟨fs, vs⟩ := Log2.significand_val hm
  unfold roundC sumC target Log2.target
  rw [reduce_eq, Log2.eval_line, steps_eq]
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
  have len : (run body [a, b]).length = 110 := by rw [run_length, sizes.2.1]; rfl
  have p1 := vp.2 107 (by rw [len]; decide)
  have p2 := vp.2 109 (by rw [len]; decide)
  rw [len] at p1 p2
  rw [p1.2, p2.2, ← compiled.2.2] at h
  replace p1 := p1.1
  replace p2 := p2.1
  clear vp len
  rw [body_eq]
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
    good.2.2 five h
  change Values t (run (expand 5 tailM) _) at vt
  rw [tail_macros] at vt
  rw [tail_eq]
  dsimp only
  have len : (run tail [p, q, ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0, Log2.expWord e]).length = 33 := by
    rw [run_length, sizes.2.2]; rfl
  have t1 := vt.2 30 (by rw [len]; decide)
  have t2 := vt.2 32 (by rw [len]; decide)
  rw [len] at t1 t2
  rw [t1.2, t2.2] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, forceWord_eq] at h
  obtain ⟨ne, h⟩ := h
  rw [Logf.sum_word t1.1 t2.1 ne]
  exact side_of_check h

/-! The lists of the walks. -/

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG10.map fun l => at1 l 0#32

noncomputable def inputOk (m : Nat) (e : Int) : Bool :=
  !valid e m || (pointOk m e || hardWords.contains (word e m))

/-- An entry of a walk: `n` counts units in the last place for the exponent `e`. From `2^24` on, the
exponent of the input is `e+1`, and an odd `n` is not an input. -/
noncomputable def hitOk (x : Nat × Nat × Int) : Bool :=
  cond (Nat.blt x.2.1 (2^24)) (forceNat (x.2.1-2^23) fun m => inputOk m x.2.2)
    (cond (Nat.beq (x.2.1%2) 1) true
      (forceNat (x.2.1/2-2^23) fun m => forceInt (x.2.2+1) fun e => inputOk m e))

theorem input_sound {m : Nat} {e : Int} (h : inputOk m e = true) (hm : m < 2^23) (e1 : -149 ≤ e) (e2 : e < 128)
    (v : valid e m = true) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
  simp only [inputOk, v, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h.imp (point_sound · hm e1 e2) List.contains_iff_mem.mp

theorem hit_sound {t n m d : Nat} {e : Int} (h : hitOk (t, n, e) = true) (hm : m < 2^23) (hd : d ≤ 1)
    (hn : n = (2^23+m)*2^d) (e1 : -149 ≤ e+d) (e2 : e+d < 128) (v : valid (e+d) m = true) :
    Side (target ((m+2^16)/2^17) m (e+d)) (roundC ((m+2^16)/2^17) m (e+d)) ∨ word (e+d) m ∈ hardWords := by
  subst hn
  simp only [hitOk, forceNat_eq, forceInt_eq] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · rw [Nat.pow_zero, Nat.mul_one, Nat.blt_eq.mpr (by omega), Nat.add_sub_cancel_left, Bool.cond_true] at h
    rw [Int.natCast_zero, Int.add_zero] at *
    exact input_sound h hm e1 e2 v
  · rw [Nat.pow_one, Bool.eq_false_iff.mpr fun e => absurd (Nat.blt_eq.mp e) (by omega), Bool.cond_false,
      Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel_left] at h
    exact input_sound h hm e1 e2 v

/-- The relative distance from midpoints that the walks need, in units of `2^-60`. It serves the exponents
`e` and `e+1`. -/
def grain (e : Int) : Nat := (if 0 ≤ e then e.toNat+3 else (1-e).toNat)*28295 + 21700

end AsIf.Log10
