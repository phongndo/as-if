import AsIf.MathCore.Source
import AsIf.MathCore.Word
import AsIf.Float.CbrtKernel

/-!
The definition of `as_if_cbrtf_cr` that is generated from the C source returns the
correctly rounded cube root. It equals the kernel that `CbrtKernel` proves.
-/

namespace AsIf.MathCore
open Grid EFT EFT.Lane

/-- `CbrtKernel.value` with the constant chosen by the word `r`. -/
theorem cbrt_value {r : W} {k : Nat} (h : r = BitVec.ofNat 32 k) (hk : k < 3) (z X : W) :
    CbrtKernel.value k z X =
      let z2 : W := (fmul z z)
      let z4 : W := (fmul z2 z2)
      let p01 : W := (fmaf 0x3f71988a#32 z 0x3ee5b47d#32)
      let p23 : W := (fmaf 0x3ec01356#32 z 0xbf27b293#32)
      let p45 : W := (fmaf 0x3cf1a313#32 z 0xbe0e972b#32)
      let p46 : W := (fmaf 0xbb312a6b#32 z2 p45)
      let yz : W := (fmaf p46 z4 (fmaf p23 z2 p01))
      let esc : W := (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3fa14518#32 0x3fcb2ff5#32))
      let y : W := (fmul yz esc)
      let y2_hi : W := (fmul y y)
      let y2_lo : W := (fmaf y y (fneg y2_hi))
      let y3_hi : W := (fmul y2_hi y)
      let y3_lo : W := (fmaf y2_lo y (fmaf y2_hi y (fneg y3_hi)))
      let res : W := (fadd (fsub y3_hi X) y3_lo)
      let inv : W := (fdiv 0x3f800000#32 (fmul 0x40400000#32 y2_hi))
      let delta1 : W := (fmul res inv)
      let res_h : W := (fmaf (fmul (fmul 0x40400000#32 y) delta1) delta1 res)
      fmaf (fneg res_h) inv y := by
  subst h
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- The integer steps after the significand `m` and the exponent `e` are known. -/
theorem cbrt_tail {m e : W} {M E : Nat} (hm : m.toNat = M) (he : e + 150#32 = BitVec.ofNat 32 E)
    (lm : M < 2^23) (lE : E ≤ 277) :
    let q := E*43691/2^17
    let r := E - 3*q
    let Q : W := ((e + 150#32) * 0xaaab#32).sshiftRight 17
    let R : W := (e + 150#32) - 3#32 * Q
    r < 3 ∧ R = BitVec.ofNat 32 r ∧
    0x3f800000#32 ||| m = BitVec.ofNat 32 (0x3f800000 + M) ∧
    (0x3f800000#32 ||| m) + (R <<< 23) = BitVec.ofNat 32 (0x3f800000 + M + r*2^23) ∧
    (Q - 50#32) <<< 23 = BitVec.ofInt 32 (((q:Int) - 50)*2^23) := by
  have all : ∀ n : Fin 278,
      let q := n.val*43691/2^17
      let r := n.val - 3*q
      let Q : W := (BitVec.ofNat 32 n.val * 0xaaab#32).sshiftRight 17
      let R : W := BitVec.ofNat 32 n.val - 3#32 * Q
      r < 3 ∧ R = BitVec.ofNat 32 r ∧ R <<< 23 = BitVec.ofNat 32 (r*2^23) ∧
      (Q - 50#32) <<< 23 = BitVec.ofInt 32 (((q:Int) - 50)*2^23) := by decide +kernel
  have h := all ⟨E, by omega⟩
  have join : 0x3f800000#32 ||| m = BitVec.ofNat 32 (0x3f800000 + M) := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by omega) (by decide), hm, toNat_small (n := 0x3f800000 + M) (by omega)]
    rfl
  dsimp only at h ⊢
  rw [he, join]
  refine ⟨h.1, h.2.1, rfl, ?_, h.2.2.2⟩
  rw [h.2.2.1, ← BitVec.ofNat_add]

theorem cbrt_eq (x : W) : as_if_cbrtf_cr x = CbrtKernel.kernel x := by
  have hmag := mag_eq x
  have hsign : x &&& 0x80000000#32 = BitVec.ofNat 32 (x.toNat / 2^31 * 2^31) := by
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  unfold as_if_cbrtf_cr CbrtKernel.kernel
  dsimp only
  rw [hsign]
  generalize x &&& 0x7fffffff#32 = ax at *
  generalize x.toNat % 2^31 = a at *
  subst hmag
  have zero : (ax == 0#32) = decide (ax.toNat = 0) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.toNat_eq]
  have special : BitVec.ule 0x7f800000#32 ax = decide (0x7f800000 ≤ ax.toNat) := rfl
  rw [zero, special]
  by_cases z : ax.toNat = 0
  · simp only [z, decide_true, Bool.cond_true, ↓reduceIte]
  by_cases sp : 0x7f800000 ≤ ax.toNat
  · simp only [z, decide_false, Bool.cond_false, ↓reduceIte, sp, decide_true, Bool.cond_true]
    rfl
  simp only [z, decide_false, Bool.cond_false, ↓reduceIte, sp]
  obtain ⟨lm, le, he, _⟩ := CbrtKernel.fields_spec (Nat.pos_of_ne_zero z) (Nat.lt_of_not_le sp)
  have split : ∃ m e : W, (cond (BitVec.ult ax 0x800000#32)
      (((ax <<< (clz ax - 8#32).toNat) &&& 0x7fffff#32, (-126#32) - (clz ax - 8#32)))
      ((ax &&& 0x7fffff#32, (ax >>> 23) - 127#32))) = (m, e) ∧
      m.toNat = (CbrtKernel.fields ax.toNat).1 ∧
      e + 150#32 = BitVec.ofNat 32 (CbrtKernel.fields ax.toNat).2 := by
    refine ⟨_, _, rfl, ?_⟩
    unfold CbrtKernel.fields
    have sub : BitVec.ult ax 0x800000#32 = decide (ax.toNat < 0x800000) := rfl
    rw [sub]
    by_cases s : ax.toNat < 0x800000
    · have small : ax.toNat.log2 ≤ 22 := by
        have := Nat.log2_self_le z
        apply Decidable.byContradiction
        intro no
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ ax.toNat.log2 by omega)
        omega
      have hz : (clz ax - 8#32).toNat = CbrtKernel.clz ax.toNat - 8 := by
        rw [BitVec.toNat_sub, clz_eq]
        unfold CbrtKernel.clz
        change (2^32 - 8 + _) % 2^32 = _
        omega
      simp only [s, decide_true, ↓reduceIte]
      constructor
      · rw [frac_eq, BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _
          (show 2^23 ∣ 2^32 by decide)]
      · apply BitVec.eq_of_toNat_eq
        have : CbrtKernel.clz ax.toNat - 8 ≤ 23 := by unfold CbrtKernel.clz; omega
        rw [BitVec.toNat_add, BitVec.toNat_sub, hz,
          toNat_small (n := 24 - (CbrtKernel.clz ax.toNat - 8)) (by omega),
          show (-126#32 : W).toNat = 2^32 - 126 from rfl, show (150#32 : W).toNat = 150 from rfl]
        omega
    · simp only [s, decide_false, ↓reduceIte]
      refine ⟨frac_eq ax, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        toNat_small (n := ax.toNat/2^23 + 23) (by omega), show (127#32 : W).toNat = 127 from rfl,
        show (150#32 : W).toNat = 150 from rfl]
      omega
  obtain ⟨m, e, eq, hm, hE⟩ := split
  rw [eq]
  dsimp only
  generalize (CbrtKernel.fields ax.toNat).1 = M at *
  generalize (CbrtKernel.fields ax.toNat).2 = E at *
  obtain ⟨lr, hR, hz, hX, hq⟩ := cbrt_tail hm hE lm he
  rw [cbrt_value hR lr, hX, hq, hz]

/-- **`as_if_cbrtf_cr` is correctly rounded**, for every binary32 word. -/
theorem cbrt_correct (x : W) :
    (as_if_cbrtf_cr x).toNat = Cbrt.cbrt F 0x7fc00000 x.toNat := by
  rw [cbrt_eq, CbrtKernel.kernel_eq]

end AsIf.MathCore
