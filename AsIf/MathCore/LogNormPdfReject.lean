import AsIf.MathCore.LogNormPdfMain

/-! Planted errors in `as_if_log_norm_pdf_f_cr` and in its checks. -/

namespace AsIf.LogNormPdf
open MathCore EFT EFT.Lane Alg Grid Fused

set_option exponentiation.threshold 700

/-- The word `y` is the magnitude of the result for `a`: the exact result is between its two midpoints. -/
def chosen (y a : W) : Bool :=
  Nat.blt (mid (y.toNat-1) + 2^70) (2*(half (a.toNat/2^23) (2^23 + a.toNat%2^23) + KI)) &&
    Nat.blt (2*(half (a.toNat/2^23) (2^23 + a.toNat%2^23) + KI) + 2^70) (mid y.toNat)

/-- `near` with ordinary additions at the end. -/
noncomputable def plainNear (a : W) (f : W → Bool) : Bool :=
  twoProdF a a fun p => mulF 0x3f000000#32 p.hi fun u => mulF 0x3f000000#32 p.lo fun v =>
  twoSumF u c0 fun s1 => twoSumF v c1 fun s2 => twoSumF s1.lo s2.hi fun t1 =>
  addF t1.lo s2.lo fun r => addF r c2 fun w => addF t1.hi w fun z => addF s1.hi z f

/-- `wide` with one word of the constant. -/
noncomputable def oneWord (a : W) (f : W → Bool) : Bool :=
  twoProdF a a fun p => mulF 0x3f000000#32 p.hi fun u => mulF 0x3f000000#32 p.lo fun v =>
  twoSumF v c0 fun l => forceWord (LogTools.odded l.hi l.lo) fun z => addF u z f

theorem needs_odd : [(0x3b167f89#32, 0x3f6b3fbb#32), (0x3babab66#32, 0x3f6b4075#32), (0x3e696b1d#32, 0x3f71e62f#32)].all (fun p =>
    chosen p.2 p.1 && plainNear p.1 fun y => !chosen y p.1) = true := by decide +kernel

theorem needs_second_word : [(0x4382d556#32, 0x4705bba6#32), (0x4383a550#32, 0x47076621#32)].all (fun p =>
    chosen p.2 p.1 && oneWord p.1 fun y => !chosen y p.1) = true := by decide +kernel

/-- The constant result for small inputs is wrong from `0x393082c8` on. -/
theorem needs_small_input : (chosen 0x3f6b3f8e#32 0x393082c7#32 && !chosen 0x3f6b3f8e#32 0x393082c8#32 &&
    chosen 0x3f6b3f8f#32 0x393082c8#32) = true := by decide +kernel

/-- Without the small positive term, a square that is a tie rounds down. The scaling adds 127 to the exponent. -/
theorem needs_tie_term : (chosen 0x7c001001#32 0x5e000800#32 && mulF 0x5e000800#32 0x1f800000#32 fun s =>
    twoProdF s s fun p => !chosen (p.hi + 0x3f800000#32) 0x5e000800#32) = true := by decide +kernel

/-- The margin at the exponent field 116 is less than `2^74`. -/
theorem spacing_is_tight : (Nat.blt (err 116 + 2^74) (KI % 2^80) && Nat.blt (KI % 2^80 + err 116 + 2^74) (2^80)) = false := by
  decide +kernel

/-- A constant that is off by `2^-69` is rejected. -/
theorem constant_is_checked : ((val c0 + val c1 + val c2) - ((KI + 2^80 : Nat):Int)).natAbs > 2^71 := by decide +kernel

end AsIf.LogNormPdf
