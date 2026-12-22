import AsIf.MathCore.RcbrtCore
import AsIf.MathCore.RsqrtMain

/-!
`as_if_rcbrtf_cr` on all words. A finite nonzero `|x| = M*2^E/2^173`, with `E = 3*q + r`, gives the
core result for `2^r*M/2^23` with its exponent raised by `50 - q`, and the sign of `x`. Zeros,
infinities and NaNs are listed.
-/

namespace AsIf.Rcbrt
open MathCore Grid EFT EFT.Lane

/-- The generated definition, with the core named. -/
def kernel (x : W) : W :=
  let ax : W := x &&& 0x7fffffff#32
  let sign : W := x &&& 0x80000000#32
  cond (BitVec.ule 0x7f800000#32 ax) (cond (BitVec.ult 0x7f800000#32 ax) 0x7fc00000#32 sign) <|
  cond (ax == 0#32) (sign ||| 0x7f800000#32) <|
  let (e, m) := cond (BitVec.ult ax 0x800000#32)
    ((-126#32) - (clz ax - 8#32), ((ax <<< (clz ax - 8#32).toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
    ((ax >>> 23) - 127#32, (ax &&& 0x7fffff#32) ||| 0x3f800000#32)
  let q : W := ((e + 150#32) * 0xaaab#32).sshiftRight 17
  sign ||| (body m ((e + 150#32) - 3#32 * q) + ((50#32 - q) <<< 23))

theorem source_eq (x : W) : as_if_rcbrtf_cr x = kernel x := rfl

/-- The exponent steps for every value `E = e + 150`. -/
theorem steps : ∀ E : Fin 278,
    let Q : W := (BitVec.ofNat 32 E.val * 0xaaab#32).sshiftRight 17
    BitVec.ofNat 32 E.val - 3#32 * Q = BitVec.ofNat 32 (E.val % 3) ∧
      (50#32 - Q) <<< 23 = BitVec.ofNat 32 (2^32 + 50*2^23 - E.val/3*2^23) := by decide +kernel

theorem sign_word (x : W) : x &&& 0x80000000#32 = BitVec.ofNat 32 (x.toNat / 2^31 * 2^31) := by
  apply BitVec.eq_of_toNat_eq
  rw [sign_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

theorem with_sign (x : W) {o : Nat} (h : o < 2^31) :
    BitVec.ofNat 32 (x.toNat / 2^31 * 2^31) ||| BitVec.ofNat 32 o =
      BitVec.ofNat 32 (x.toNat / 2^31 * 2^31 + o) := by
  have lt := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [or_eq_add (k := 31) (by rw [toNat_small (by omega)]; omega)
    (by rw [toNat_small (by omega)]; omega), toNat_small (by omega), toNat_small (by omega),
    toNat_small (by omega)]

/-- **`as_if_rcbrtf_cr` on a finite nonzero word** `|x| = M*2^E/2^173`: given the core result
`n/2^24` for `2^(E%3)*M/2^23`, the result is `n*2^(175 - E/3)/2^149` with the sign of `x`. -/
theorem finite {x : W} (pos : 0 < x.toNat % 2^31) (fin : x.toNat % 2^31 < 0x7f800000) :
    ∃ M E : Nat, value F.n (x.toNat % 2^31) * 2^24 = M*2^E ∧ 2^23 ≤ M ∧ M < 2^24 ∧ 1 ≤ E ∧
      E ≤ 277 ∧ ∀ n, core (E%3) M = Rsqrt.root n → 2^23 ≤ n → n ≤ 2^24 →
      as_if_rcbrtf_cr x = BitVec.ofNat 32 (x.toNat/2^31*2^31 + ((175 - E/3)*2^23 + n)) := by
  have hmag := mag_eq x
  obtain ⟨lm, E1, E2, hv⟩ := CbrtKernel.fields_spec pos fin
  refine ⟨_, _, hv, by omega, by omega, E1, E2, fun n hn lo hi => ?_⟩
  rw [source_eq]
  unfold kernel
  dsimp only
  rw [sign_word]
  generalize x &&& 0x7fffffff#32 = ax at *
  generalize x.toNat % 2^31 = a at *
  subst hmag
  have c1 : BitVec.ule 0x7f800000#32 ax = false := by
    rw [show BitVec.ule 0x7f800000#32 ax = decide (0x7f800000 ≤ ax.toNat) from rfl]
    exact decide_eq_false (by omega)
  have c2 : (ax == 0#32) = false := Rsqrt.beq_false (by omega)
  rw [c1, cond_f, c2, cond_f]
  obtain ⟨m, e, eq, hm, he⟩ := Rsqrt.decode pos fin
  have swap : cond (BitVec.ult ax 0x800000#32)
      ((-126#32) - (clz ax - 8#32), ((ax <<< (clz ax - 8#32).toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
      ((ax >>> 23) - 127#32, (ax &&& 0x7fffff#32) ||| 0x3f800000#32) = (e, m ||| 0x3f800000#32) := by
    revert eq
    cases BitVec.ult ax 0x800000#32 <;>
      (intro eq; simp only [cond_t, cond_f, Prod.mk.injEq] at eq ⊢; exact ⟨eq.2, by rw [eq.1]⟩)
  rw [swap]
  dsimp only
  generalize (CbrtKernel.fields ax.toNat).1 = M at *
  generalize (CbrtKernel.fields ax.toNat).2 = E at *
  have hs : m ||| 0x3f800000#32 = sig (2^23 + M) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.or_comm, or_eq_add (k := 23) (by omega) (by decide), hm]
    unfold sig
    rw [toNat_small (n := 126*2^23 + (2^23 + M)) (by omega),
      show (0x3f800000#32 : W).toNat = 0x3f800000 from rfl]
    omega
  obtain ⟨h1, h2⟩ := steps ⟨E, by omega⟩
  dsimp only at h1 h2
  rw [he, h1, h2, hs, show body (sig (2^23 + M)) (BitVec.ofNat 32 (E%3)) = core (E%3) (2^23 + M)
    from rfl, hn]
  have ty := (Rsqrt.root_spec lo hi).2.1
  have sum : Rsqrt.root n + BitVec.ofNat 32 (2^32 + 50*2^23 - E/3*2^23) =
      BitVec.ofNat 32 ((175 - E/3)*2^23 + n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ty, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [sum, with_sign x (by omega)]

/-- Signed zeros give infinities of the same sign, infinities give zeros of the same sign, and
NaNs give the quiet NaN `0x7fc00000`. -/
theorem special (x : W) :
    (x.toNat % 2^31 = 0 →
      as_if_rcbrtf_cr x = BitVec.ofNat 32 (x.toNat/2^31*2^31 + 0x7f800000)) ∧
    (x.toNat % 2^31 = 0x7f800000 → as_if_rcbrtf_cr x = BitVec.ofNat 32 (x.toNat/2^31*2^31)) ∧
    (0x7f800000 < x.toNat % 2^31 → as_if_rcbrtf_cr x = 0x7fc00000#32) := by
  have hmag := mag_eq x
  rw [source_eq]
  unfold kernel
  dsimp only
  rw [sign_word]
  generalize x &&& 0x7fffffff#32 = ax at *
  have ule : BitVec.ule 0x7f800000#32 ax = decide (0x7f800000 ≤ ax.toNat) := rfl
  have ult : BitVec.ult 0x7f800000#32 ax = decide (0x7f800000 < ax.toNat) := rfl
  refine ⟨fun z => ?_, fun i => ?_, fun n => ?_⟩
  · have c2 : (ax == 0#32) = true := by
      rw [show ax = 0#32 from BitVec.eq_of_toNat_eq (by rw [hmag, z]; rfl)]
      rfl
    rw [ule, decide_eq_false (by omega), cond_f, c2, cond_t,
      show (0x7f800000#32 : W) = BitVec.ofNat 32 0x7f800000 from rfl, with_sign x (by omega)]
  · rw [ule, decide_eq_true (by omega), cond_t, ult, decide_eq_false (by omega), cond_f]
  · rw [ule, decide_eq_true (by omega), cond_t, ult, decide_eq_true (by omega), cond_t]

end AsIf.Rcbrt
