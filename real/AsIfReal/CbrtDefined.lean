import AsIf.MathCore.Cbrt
import AsIfReal.CbrtSource

/-!
When does the erased cube-root proof justify a result of the typed model?

For both spellings, erasing checks recovers the word term by reduction.
The integer argument reduces to a small interval of biased exponents.
The divisor check uses the existing error certificate backwards. A
zero divisor makes the reciprocal infinite, so the last fused operation
cannot have produced the finite result in the certificate.
-/

namespace AsIfReal.Checked32.Cbrt

open AsIf AsIf.MathCore

/-- The type on the left of the shift changes no bit in the word model. -/
theorem erased (x : W) :
    (program current (fp x)).val = as_if_cbrtf_cr x ∧
    (program former (fp x)).val = as_if_cbrtf_cr x := by
  exact ⟨rfl, rfl⟩

private abbrev B := EFT.Lane.F

open AsIf.Fused in
private theorem inf_product (a c : Exact) (s : Bool) :
    0x7f800000 ≤ (BitVec.ofNat 32 (fma B .nearest 0x7fc00000 a (.infinity s) c)).toNat := by
  have prod : a.mul (.infinity s) = .nan ∨ ∃ t, a.mul (.infinity s) = .infinity t := by
    cases a with
    | nan => exact .inl rfl
    | infinity u => exact .inr ⟨u ^^ s,rfl⟩
    | finite v z =>
      simp only [Exact.mul]
      split
      · exact .inl rfl
      · exact .inr ⟨_,rfl⟩
  unfold fma
  rcases prod with h | ⟨t,h⟩
  · rw [h]
    cases c <;> exact (show 0x7f800000 ≤ 0x7fc00000 by decide)
  rw [h]
  cases c with
  | nan => exact (show 0x7f800000 ≤ 0x7fc00000 by decide)
  | infinity v => cases t <;> cases v <;> decide +kernel
  | finite v z =>
    change 0x7f800000 ≤ (BitVec.ofNat 32 (B.pack t B.inf)).toNat
    cases t <;> decide +kernel

private theorem inverse {a d c : W}
    (finite : (fmaf a (fdiv 0x3f800000#32 d) c).toNat < 0x7f800000) :
    d.toNat % 2^31 ≠ 0 := by
  intro zero
  obtain ⟨s,hs⟩ : ∃ s, Fused.read B (fdiv 0x3f800000#32 d).toNat = .infinity s := by
    have := d.isLt
    have cases : d = 0#32 ∨ d = 0x80000000#32 := by
      rw [BitVec.toNat_eq, BitVec.toNat_eq]
      change d.toNat = 0 ∨ d.toNat = 2^31
      omega
    rcases cases with rfl | rfl
    · exact ⟨false, by decide +kernel⟩
    · exact ⟨true, by decide +kernel⟩
  unfold fmaf EFT.Lane.fused at finite
  rw [hs] at finite
  exact Nat.not_lt_of_ge (inf_product _ _ s) finite

private theorem core_bound {m r : Nat} (hm : m < 2^23) (hr : r < 3) :
    (CbrtKernel.value r (BitVec.ofNat 32 (0x3f800000 + m))
       (BitVec.ofNat 32 (0x3f800000 + m + r * 2^23))).toNat < 0x7f800000 := by
  obtain ⟨n,h⟩ := CbrtUnit.right hr (m := 2^23 + m) (by omega) (by omega)
  have upper := Nat.mul_le_mul (show 2^23 + m ≤ 2^24 by omega)
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show r+49 ≤ 51 by omega))
  have small : n ≤ 2^24 := by
    apply Decidable.byContradiction
    intro large
    have low : 2^25 ≤ 2*n-1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul low low) low
    have := h.2.2.1
    omega
  have eq := h.1
  unfold CbrtUnit.core at eq
  rw [← CbrtKernel.value_run] at eq
  unfold CbrtUnit.unitWord at eq
  rw [show 0x3f000000 + (2^23+m) + 0*2^23 = 0x3f800000 + m by omega,
      show 0x3f000000 + (2^23+m) + r*2^23 = 0x3f800000 + m + r*2^23 by omega] at eq
  rw [eq]
  omega

private def divisor (r z : W) : W :=
  let z2 := fmul z z
  let p01 := fmaf 0x3f71988a#32 z 0x3ee5b47d#32
  let p23 := fmaf 0x3ec01356#32 z 0xbf27b293#32
  let p45 := fmaf 0x3cf1a313#32 z 0xbe0e972b#32
  let p46 := fmaf 0xbb312a6b#32 z2 p45
  let yz := fmaf p46 (fmul z2 z2) (fmaf p23 z2 p01)
  let esc := cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3fa14518#32 0x3fcb2ff5#32)
  let y := fmul yz esc
  fmul 0x40400000#32 (fmul y y)

private theorem divisor_ok {m r : W} (hm : m.toNat < 2^23) (hr : r.toNat < 3) :
    (divisor r (0x3f800000#32 ||| m)).toNat % 2^31 ≠ 0 := by
  have bound := core_bound hm hr
  have z : 0x3f800000#32 ||| m = BitVec.ofNat 32 (0x3f800000 + m.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) hm (by decide), toNat_small (n := 0x3f800000 + m.toNat) (by omega)]
    rfl
  have re : r = BitVec.ofNat 32 r.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [cbrt_value re hr, ← z] at bound
  exact inverse bound

private abbrev Parts := Expr (.pair .u .i)

/-- Keep the source's branch and bindings. In particular `zeros` is
evaluated only for a nonzero subnormal. -/
private def unpack (a : W) : Parts :=
  let u := uint a
  branch (ltU u (uint 0x800000#32))
    (bind (subI (zeros u) (int 8#32)) fun n =>
     bind (andU (shlU u n) (uint 0x7fffff#32)) fun m =>
     bind (subI (negI (int 126#32)) n) fun e =>
     pair m e)
    (bind (andU u (uint 0x7fffff#32)) fun m =>
     bind (subI (toI (shrU u (int 23#32))) (int 127#32)) fun e =>
     pair m e)

private def raised (e : W) := addI (int e) (int 150#32)
private def quotient (e : W) :=
  shrI (mulI (int (raised e).val) (int 0xaaab#32)) (int 17#32)
private def residue (e : W) :=
  subI (int (raised e).val) (mulI (int 3#32) (int (quotient e).val))

private def arithmetic (adjust : I → U) (m e : W) : Bool :=
  (raised e).ok && ((quotient e).ok && ((residue e).ok &&
    (decide ((divisor (residue e).val (0x3f800000#32 ||| m)).toNat % 2^31 ≠ 0) &&
     (adjust (int (quotient e).val)).ok)))

private theorem checks (adjust : I → U) (x : W) :
    (program adjust (fp x)).ok =
      let a := x &&& 0x7fffffff#32
      let p := unpack a
      cond (a == 0#32) true <|
      cond (BitVec.ule 0x7f800000#32 a) true <|
      p.ok && arithmetic adjust p.val.1 p.val.2 := by
  simp only [program, arithmetic, raised, quotient, residue, divisor, unpack,
    bind, branch, bits, uint, int, fp, first, second, pair, eqU, eqI, leU, ltU,
    fromBits, toU, andU, orU, addU, shlU, addF, subF, mulF, divF, fused, negF,
    Bool.true_and, Bool.and_true, Bool.cond_self]
  rfl

/-- All signed arithmetic, including subtraction before the final cast.
The sign of the old shift is the only guard which varies. -/
private theorem exponents : ∀ E : Fin 278,
    let e := BitVec.ofNat 32 E.val - 150#32
    (raised e).ok = true ∧ (quotient e).ok = true ∧
    (residue e).ok = true ∧ (residue e).val.toNat < 3 ∧
    (current (int (quotient e).val)).ok = true ∧
    (former (int (quotient e).val)).ok = decide (150 ≤ E.val) := by
  decide +kernel

private theorem unpack_ok {a : W} (lo : 0 < a.toNat) (hi : a.toNat < 0x7f800000) :
    (unpack a).ok = true ∧ (unpack a).val.1.toNat < 2^23 ∧
    ∃ E : Fin 278, (unpack a).val.2 = BitVec.ofNat 32 E.val - 150#32 ∧
      (150 ≤ E.val ↔ 0x3f800000 ≤ a.toNat) := by
  have sub : BitVec.ult a 0x800000#32 = decide (a.toNat < 2^23) := rfl
  unfold unpack
  dsimp only [branch, ltU, uint, bind, pair, andU, int, Bool.true_and]
  rw [sub]
  by_cases small : a.toNat < 2^23
  · have log : a.toNat.log2 ≤ 22 := by
      have := Nat.log2_self_le (show a.toNat ≠ 0 by omega)
      apply Decidable.byContradiction
      intro h
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ a.toNat.log2 by omega)
      omega
    have nz : (a != 0#32) = true := by
      simp only [bne_iff_ne, ne_eq, BitVec.toNat_eq, show (0#32).toNat = 0 from rfl]
      omega
    have table : ∀ z : Fin 32, 9 ≤ z.val →
        let n := subI (int (BitVec.ofNat 32 z.val)) (int 8#32)
        let v := subI (negI (int 126#32)) (int n.val)
        n.ok = true ∧ count (int n.val) = true ∧ v.ok = true ∧
          v.val = BitVec.ofNat 32 (32 - z.val) - 150#32 := by decide +kernel
    obtain ⟨hn, hc, hv, he⟩ := table ⟨31 - a.toNat.log2, by omega⟩ (by dsimp; omega)
    simp only [small, decide_true, Bool.cond_true]
    refine ⟨?_,?_,⟨32 - (31 - a.toNat.log2),by omega⟩,?_,by dsimp; omega⟩
    · simp only [zeros, nz, clz, int, shlU, Bool.true_and, Bool.and_true] at hn hc hv ⊢
      rw [hn, hc, hv]
      rfl
    · rw [frac_eq]
      omega
    · simp only [zeros, nz, clz, int, Bool.true_and] at he ⊢
      exact he
  · simp only [small, decide_false, Bool.cond_false]
    have table : ∀ z : Fin 255,
        let e := subI (toI (uint (BitVec.ofNat 32 z.val))) (int 127#32)
        e.ok = true ∧ e.val = BitVec.ofNat 32 (z.val+23) - 150#32 := by decide +kernel
    have shift : (a >>> 23) = BitVec.ofNat 32 (a.toNat / 2^23) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small (by omega)]
    obtain ⟨safe,eq⟩ := table ⟨a.toNat / 2^23, by omega⟩
    have key : shrU (uint a) (int 23#32) = uint (BitVec.ofNat 32 (a.toNat / 2^23)) := by
      rw [← shift]
      rfl
    dsimp only [uint, int] at key safe eq
    rw [key]
    refine ⟨?_,?_,⟨a.toNat / 2^23 + 23,by omega⟩,eq,by dsimp; omega⟩
    · rw [safe]
      rfl
    · rw [frac_eq]
      omega

/-- The current spelling always passes. The former spelling passes
exactly on zeros, magnitudes at least one and exceptional inputs. -/
theorem defined (x : W) :
    (program current (fp x)).ok = true ∧
    (program former (fp x)).ok = decide (x.toNat % 2^31 = 0 ∨ 0x3f800000 ≤ x.toNat % 2^31) := by
  rw [checks, checks, ← mag_eq]
  generalize x &&& 0x7fffffff#32 = a
  have zero : (a == 0#32) = decide (a.toNat = 0) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.toNat_eq]
  have special : BitVec.ule 0x7f800000#32 a = decide (0x7f800000 ≤ a.toNat) := rfl
  dsimp only
  rw [zero, special]
  by_cases z : a.toNat = 0
  · simp [z]
  by_cases s : 0x7f800000 ≤ a.toNat
  · simp [z,s,show 0x3f800000 ≤ a.toNat by omega]
  obtain ⟨valid,hm,E,he,threshold⟩ := unpack_ok (Nat.pos_of_ne_zero z) (Nat.lt_of_not_le s)
  obtain ⟨a1,a2,a3,hr,new,old⟩ := exponents E
  have div := divisor_ok hm hr
  simp only [z, s, decide_false, Bool.cond_false, valid, Bool.true_and, arithmetic, he,
    a1, a2, a3, decide_eq_true div, new, old, threshold, false_or, and_self]

/-- Combine source guards with the original rounding theorem. NaN payloads
are canonicalized by the model, as in `cbrt_correct`. -/
theorem correct (x : W) :
    ((report (program current (fp x))).map BitVec.toNat) =
      some (AsIf.Cbrt.cbrt B 0x7fc00000 x.toNat) := by
  rw [report, (defined x).1, ite_eq_left rfl, (erased x).1]
  exact congrArg some (cbrt_correct x)

end AsIfReal.Checked32.Cbrt
