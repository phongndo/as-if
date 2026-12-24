import AsIf.Machine.Math64.Exp
import AsIf.Machine.Math64.Log
import AsIf.Machine.Math64.Pow

/-!
What the proofs of `pow_ln` and `pow_exp` on both machines share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

/-- `pow_ln` after the table, with the operations of both machines. -/
theorem pow_ln_form {n : Sscaled} {r w v : W64} (red : asif_m64_ln_reduce n = ⟨w, v, r⟩) :
    let p := dmul r r
    let l := dfma r r (dneg p)
    let c := dmul r p
    let g := dfma r 0xbfd0000000000000#64 (dmul p (dfma (dmul p p)
      (dfma p 0x3fb745d1745d1746#64 (dfma r 0xbfb999999999999a#64 0x3fbc71c71c71c71c#64))
      (dfma p (dfma r 0xbfc0000000000000#64 0x3fc2492492492492#64)
        (dfma r 0xbfc5555555555555#64 0x3fc999999999999a#64))))
    let q := dadd g 0x3fd5555555555555#64
    let h := dmul p 0xbfe0000000000000#64
    let d := dmul c q
    let s := dadd r w
    let t := dadd s h
    let u := dadd t d
    let low := dadd (dadd (dsub r (dsub s w)) (dsub h (dsub t s)))
      (dadd (dsub d (dsub u t))
        (dadd (dfma c (dadd (dsub g (dadd q 0xbfd5555555555555#64)) 0x3c75555555555555#64)
          (dfma (dfma r l (dfma r p (dneg c))) q (dfma c q (dneg d))))
          (dadd v (dmul l 0xbfe0000000000000#64))))
    asif_m64_pow_ln n = ⟨dadd u low, dsub low (dsub (dadd u low) u)⟩ := by
  simp only [asif_m64_pow_ln, red, asif_m64_pow_tail, asif_m64_two_prod, asif_m64_fast_two_sum,
    asif_m64_dd_mul, dadd_half, dsub_half, half_dsub]
  simp only [machine_float]

/-! ### `pow_exp` -/

theorem dsub_dmul (x y c : W64) : dsub x (dmul y c) = dadd x (dmul y (dneg c)) := by
  rw [dmul_comm y (dneg c), dmul_comm y c]
  exact (dadd_see x (see_dmul_dneg c y)).2.symm

/-- An exponent in the place of the exponent. -/
theorem shl_exponent (e : W) : e.signExtend 64 <<< 52 = up e <<< 52 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_shiftLeft, up_bits, BitVec.getLsbD_signExtend, h, decide_true,
    Bool.true_and, show i - 52 < 64 by omega, show i - 52 < 32 by omega, ite_true]

/-- The test for an infinity. -/
theorem ule_infinity (c : W64) :
    BitVec.ule 0x7ff0000000000000#64 c = !BitVec.ult (c >>> 52) 0x7ff#64 := by
  rw [ult_lit (by decide), shr64_toNat, BitVec.ule_eq_decide, ← decide_not]
  refine decide_eq_decide.mpr ?_
  change 0x7ff0000000000000 ≤ c.toNat ↔ _
  omega

/-- `pow_exp` with the operations of both machines. -/
theorem pow_exp_form (a b : W64) :
    let k := drint (dmul a 0x40671547652b82fe#64)
    let u := dadd a (dmul k 0xbf762e42fefa0000#64)
    let v := dfma k 0xbd0cf79abc9e3b3a#64 b
    let p := asif_m64_exp_core (dadd v u) (dsub v (dsub (dadd v u) u)) (d2i32 k &&& 127#32)
    let e := (d2i32 k).sshiftRight 7
    let g := asif_m64_dd_near p 66#32
    let c := up e <<< 52 + g.c
    asif_m64_pow_exp ⟨a, b⟩ = cond (BitVec.slt e 0xfffffc03#32) (asif_m64_dd_code p e 66#32)
      ⟨cond (BitVec.ult (c >>> 52) 0x7ff#64) c 0x7ff0000000000000#64,
        cond (BitVec.ult (c >>> 52) 0x7ff#64) g.sure 1#32⟩ := by
  dsimp only
  simp only [asif_m64_pow_exp, asif_m64_fast_two_sum, dsub_dmul, shl_exponent, ule_infinity,
    cond_not]
  rw [dadd_comm (dadd a _), show dneg 0x3f762e42fefa0000#64 = 0xbf762e42fefa0000#64 from rfl,
    show dneg 0x3d0cf79abc9e3b3a#64 = 0xbd0cf79abc9e3b3a#64 from rfl,
    show -1021#32 = 0xfffffc03#32 from rfl]
  generalize asif_m64_exp_core _ _ _ = p
  generalize BitVec.sshiftRight _ 7 = e
  generalize BitVec.slt e 0xfffffc03#32 = q
  rw [BitVec.add_comm (up e <<< 52)]
  generalize (asif_m64_dd_near p 66#32).c + up e <<< 52 = c
  generalize BitVec.ult (c >>> 52) 0x7ff#64 = t
  cases q <;> cases t <;> rfl

/-- The steps of `pow_exp` fit in 32 bits, and its exponential is finite. -/
theorem pow_exp_steps {a b : W64} (ha : In a (Places.within 0x4087500000000000))
    (hb : In b (Places.within 0x45f0000000000000)) :
    let k := drint (dmul a 0x40671547652b82fe#64)
    let u := dadd a (dmul k 0xbf762e42fefa0000#64)
    let v := dfma k 0xbd0cf79abc9e3b3a#64 b
    Cuts 32 k ∧ ∀ j, Places.FiniteDD
      (asif_m64_exp_core (dadd v u) (dsub v (dsub (dadd v u) u)) j) := by
  dsimp only
  refine ⟨by num64_range, fun j => ⟨?_, ?_⟩⟩ <;>
    num64_range [asif_m64_exp_core, asif_m64_two_prod, asif_m64_fast_two_sum]

theorem sar_7 (n : W) : -2^30 ≤ (n.sshiftRight 7).toInt ∧ (n.sshiftRight 7).toInt < 2^30 := by
  have h0 := BitVec.toInt_lt (x := n)
  have h1 := BitVec.le_toInt (x := n)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  omega

theorem and_127 (n : W) : (n &&& 127#32).toNat < 128 := by
  rw [BitVec.toNat_and, show (127#32).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `b.gt` after `cmn w, 1022`. -/
theorem cmn_gt (w : W) : (!w == 0xfffffc02#32 && BitVec.slt (w + 1022#32) 0#32 ==
      BitVec.slt ((w ^^^ w + 1022#32) &&& (w + 1022#32 ^^^ 1022#32)) 0#32) =
    !BitVec.slt w 0xfffffc03#32 := by
  have o : BitVec.slt ((w ^^^ w + 1022#32) &&& (w + 1022#32 ^^^ 1022#32)) 0#32 =
      addOver w 1022#32 (w + 1022#32) := by
    rw [← msb_slt32, BitVec.msb_and, BitVec.xor_comm (w + 1022#32) 1022#32, BitVec.msb_xor,
      BitVec.msb_xor]
    rfl
  rw [o, slt_arm_cmn32 w _ 1022 (by decide) (by decide) rfl, ← Bool.not_or]
  congr 1
  have c2 : (0xfffffc02#32).toInt = -1022 := by decide
  have c3 : (0xfffffc03#32).toInt = -1021 := by decide
  rw [show BitVec.ofNat 32 (4294967296 - 1022) = 0xfffffc02#32 from rfl, Bool.eq_iff_iff,
    Bool.or_eq_true, beq_iff_eq, BitVec.slt_iff_toInt_lt, BitVec.slt_iff_toInt_lt, c2, c3,
    ← BitVec.toInt_inj, c2]
  omega

end AsIf.Machine.Math64
