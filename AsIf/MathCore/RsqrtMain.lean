import AsIf.MathCore.RsqrtCore
import AsIf.MathCore.Word
import AsIf.Float.CbrtKernel

/-!
`as_if_rsqrtf_cr` on all words. A positive finite `x = 4^k*a` with `a` in `[1,4)` gives the core
result for `a`, with its exponent lowered by `k`. Zeros, infinities, NaNs and negative numbers are
listed.
-/

namespace AsIf.Rsqrt
open MathCore Grid EFT EFT.Lane

/-- The C function after the decoding: the core result, scaled by `2^-k`. -/
def tail (mant e : W) : W :=
  let k : W := cond (BitVec.sle 0#32 e) (e.sshiftRight 1) (-(((-e) + 1#32).sshiftRight 1))
  let odd : W := e - 2#32 * k
  let ua : W := ((127#32 + odd) <<< 23) ||| mant
  let out_u : W := core ua
  let out_e : W := (out_u >>> 23) - k
  (out_e <<< 23) ||| (out_u &&& 0x7fffff#32)

/-- The generated definition, with the core named. -/
def kernel (x : W) : W :=
  cond (x == 0#32) 0x7f800000#32 <|
  cond (x == 0x80000000#32) 0xff800000#32 <|
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x80000000#32) != 0) 0x7fc00000#32 <|
  cond (x == 0x7f800000#32) 0x00000000#32 <|
  let (mant, e) := cond (BitVec.ult x 0x800000#32)
      (((x <<< (clz x - 8#32).toNat) &&& 0x7fffff#32, (-126#32) - (clz x - 8#32)))
      ((x &&& 0x7fffff#32, (x >>> 23) - 127#32))
  tail mant e

theorem source_eq (x : W) : as_if_rsqrtf_cr x = kernel x := rfl

theorem beq_false {x : W} {c : Nat} (h : x.toNat ≠ c % 2^32) : (x == BitVec.ofNat 32 c) = false := by
  cases hb : (x == BitVec.ofNat 32 c)
  · rfl
  · exact absurd (by rw [beq_iff_eq.mp hb, BitVec.toNat_ofNat]) h

/-- The significand and the exponent `e`, with `e + 150` as in `CbrtKernel.fields`. -/
theorem decode {x : W} (pos : 0 < x.toNat) (fin : x.toNat < 0x7f800000) :
    ∃ m e : W, (cond (BitVec.ult x 0x800000#32)
      (((x <<< (clz x - 8#32).toNat) &&& 0x7fffff#32, (-126#32) - (clz x - 8#32)))
      ((x &&& 0x7fffff#32, (x >>> 23) - 127#32))) = (m, e) ∧
      m.toNat = (CbrtKernel.fields x.toNat).1 ∧
      e + 150#32 = BitVec.ofNat 32 (CbrtKernel.fields x.toNat).2 := by
  refine ⟨_, _, rfl, ?_⟩
  unfold CbrtKernel.fields
  have sub : BitVec.ult x 0x800000#32 = decide (x.toNat < 0x800000) := rfl
  rw [sub]
  by_cases s : x.toNat < 0x800000
  · have small : x.toNat.log2 ≤ 22 := by
      have := Nat.log2_self_le (Nat.ne_of_gt pos)
      apply Decidable.byContradiction
      intro no
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ x.toNat.log2 by omega)
      omega
    have hz : (clz x - 8#32).toNat = CbrtKernel.clz x.toNat - 8 := by
      rw [BitVec.toNat_sub, clz_eq]
      unfold CbrtKernel.clz
      change (2^32 - 8 + _) % 2^32 = _
      omega
    simp only [s, decide_true, ↓reduceIte]
    constructor
    · rw [frac_eq, BitVec.toNat_shiftLeft, hz, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _
        (show 2^23 ∣ 2^32 by decide)]
    · apply BitVec.eq_of_toNat_eq
      have : CbrtKernel.clz x.toNat - 8 ≤ 23 := by unfold CbrtKernel.clz; omega
      rw [BitVec.toNat_add, BitVec.toNat_sub, hz,
        toNat_small (n := 24 - (CbrtKernel.clz x.toNat - 8)) (by omega),
        show (-126#32 : W).toNat = 2^32 - 126 from rfl, show (150#32 : W).toNat = 150 from rfl]
      omega
  · simp only [s, decide_false, ↓reduceIte]
    refine ⟨frac_eq x, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_small (n := x.toNat/2^23 + 23) (by omega), show (127#32 : W).toNat = 127 from rfl,
      show (150#32 : W).toNat = 150 from rfl]
    omega

/-- The exponent steps for every value `E = e + 150`. -/
theorem steps : ∀ E : Fin 278,
    let e : W := BitVec.ofNat 32 E.val - 150#32
    let k : W := cond (BitVec.sle 0#32 e) (e.sshiftRight 1) (-(((-e) + 1#32).sshiftRight 1))
    (127#32 + (e - 2#32 * k)) <<< 23 = BitVec.ofNat 32 ((127 + E.val % 2)*2^23) ∧
      (126#32 - k) <<< 23 = BitVec.ofNat 32 ((201 - E.val/2)*2^23) ∧
      (127#32 - k) <<< 23 = BitVec.ofNat 32 ((202 - E.val/2)*2^23) := by decide +kernel

/-- The last steps: the core word `n/2^24` with its exponent lowered by `k = E/2 - 75`. -/
theorem tail_eq {m e : W} {M E n : Nat} (hm : m.toNat = M) (lm : M < 2^23)
    (he : e + 150#32 = BitVec.ofNat 32 E) (lE : E ≤ 277)
    (hn : core (unit (E%2) (2^23 + M)) = root n) (lo : 2^23 ≤ n) (hi : n ≤ 2^24) :
    tail m e = BitVec.ofNat 32 ((200 - E/2)*2^23 + n) := by
  have he' : e = BitVec.ofNat 32 E - 150#32 := by rw [← he, BitVec.add_sub_cancel]
  have h := steps ⟨E, by omega⟩
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold tail
  rw [he']
  dsimp only
  rw [h1]
  have hua : BitVec.ofNat 32 ((127 + E%2)*2^23) ||| m = unit (E%2) (2^23 + M) := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by omega) (by rw [toNat_small (by omega)]; omega),
      toNat_small (by omega), (unit_spec (r := E%2) (m := 2^23 + M) (by omega) (by omega)
        (by omega)).2.1]
    omega
  rw [hua, hn]
  have ty := (root_spec lo hi).2.1
  apply BitVec.eq_of_toNat_eq
  have fr : (root n &&& 0x7fffff#32).toNat < 2^23 := by rw [frac_eq]; omega
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  · have sh : root n >>> 23 = 126#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ty]
      show _ = 126
      omega
    rw [sh, h2, or_eq_add (x := root n &&& 0x7fffff#32) (y := BitVec.ofNat 32 ((201 - E/2)*2^23))
      (k := 23) fr (by rw [toNat_small (by omega)]; omega), toNat_small (n := (201 - E/2)*2^23)
      (by omega), frac_eq, ty, toNat_small (by omega)]
    omega
  · have sh : root n >>> 23 = 127#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ty]
      show _ = 127
      omega
    rw [sh, h3, or_eq_add (x := root n &&& 0x7fffff#32) (y := BitVec.ofNat 32 ((202 - E/2)*2^23))
      (k := 23) fr (by rw [toNat_small (by omega)]; omega), toNat_small (n := (202 - E/2)*2^23)
      (by omega), frac_eq, ty, toNat_small (by omega)]
    omega

/-- **`as_if_rsqrtf_cr` on a positive finite word** `x = M*2^E/2^173`: the result is the word
`n*2^(200 - E/2)/2^149`, and `n/2^24` rounds `1/sqrt(2^(E%2)*M/2^23)` to nearest. -/
theorem positive {x : W} (pos : 0 < x.toNat) (fin : x.toNat < 0x7f800000) :
    ∃ M E n : Nat, value F.n x.toNat * 2^24 = M*2^E ∧ 2^23 ≤ M ∧ M < 2^24 ∧ 1 ≤ E ∧ E ≤ 277 ∧
      as_if_rsqrtf_cr x = BitVec.ofNat 32 ((200 - E/2)*2^23 + n) ∧ 2^23 ≤ n ∧ n ≤ 2^24 ∧
      2^(E%2)*M*((2*n-1)*(2*n-1)) < 2^73 ∧ 2^73 < 2^(E%2)*M*((2*n+1)*(2*n+1)) := by
  obtain ⟨lm, E1, E2, hv⟩ := CbrtKernel.fields_spec pos fin
  obtain ⟨m, e, eq, hm, he⟩ := decode pos fin
  generalize (CbrtKernel.fields x.toNat).1 = M at *
  generalize (CbrtKernel.fields x.toNat).2 = E at *
  obtain ⟨n, hn, lo, hi, below, above⟩ := core_right (r := E%2) (m := 2^23 + M) (by omega) (by omega)
    (by omega)
  refine ⟨2^23 + M, E, n, hv, by omega, by omega, E1, E2, ?_, lo, hi, below, above⟩
  rw [source_eq]
  unfold kernel
  have lt := x.isLt
  have c1 : (x == 0#32) = false := beq_false (by omega)
  have c2 : (x == 0x80000000#32) = false := beq_false (by omega)
  have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [show BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) =
      decide (0x7f800000 < (x &&& 0x7fffffff#32).toNat) from rfl, mag_eq]
    exact decide_eq_false (by omega)
  have c4 : ((x &&& 0x80000000#32) != 0) = false := by
    have : x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [sign_eq, Nat.div_eq_of_lt (by omega : x.toNat < 2^31)]
      all_goals rfl
    rw [this]
    rfl
  have c5 : (x == 0x7f800000#32) = false := beq_false (by omega)
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, eq]
  exact tail_eq hm lm he E2 hn lo hi

/-- Zeros, `+inf`, negative numbers with `-inf`, and NaNs. -/
theorem special : as_if_rsqrtf_cr 0#32 = 0x7f800000#32 ∧
    as_if_rsqrtf_cr 0x80000000#32 = 0xff800000#32 ∧ as_if_rsqrtf_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : W, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_rsqrtf_cr x = 0x7fc00000#32) ∧
    ∀ x : W, 0x7f800000 < x.toNat % 2^31 → as_if_rsqrtf_cr x = fadd x x := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun x lo hi => ?_, fun x h => ?_⟩
  · rw [source_eq]
    unfold kernel
    have lt := x.isLt
    have c1 : (x == 0#32) = false := beq_false (by omega)
    have c2 : (x == 0x80000000#32) = false := beq_false (by omega)
    have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
      rw [show BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) =
        decide (0x7f800000 < (x &&& 0x7fffffff#32).toNat) from rfl, mag_eq]
      exact decide_eq_false (by omega)
    have c4 : ((x &&& 0x80000000#32) != 0) = true := by
      have : x &&& 0x80000000#32 = 0x80000000#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [sign_eq, show x.toNat/2^31 = 1 by omega]
        all_goals rfl
      rw [this]
      rfl
    rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]
  · rw [source_eq]
    unfold kernel
    have lt := x.isLt
    have c1 : (x == 0#32) = false := beq_false (by omega)
    have c2 : (x == 0x80000000#32) = false := beq_false (by omega)
    have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
      rw [show BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) =
        decide (0x7f800000 < (x &&& 0x7fffffff#32).toNat) from rfl, mag_eq]
      exact decide_eq_true (by omega)
    rw [c1, cond_f, c2, cond_f, c3, cond_t]

end AsIf.Rsqrt
