import AsIf.MathCore.K0eMain

/-! `as_if_k0f_cr`: its branches, and a fast evaluation of them. -/

namespace AsIf.K0
open MathCore EFT.Lane Alg Erf BesselK
open BesselI (eval04 evalT T04 nearArg shiftOf halfExpo mant)
open Atan (ult_t ult_f ule_t ule_f)

variable {x : W}

/-- The value below 102 before the table of hard inputs is consulted. -/
def main (a : W) : W := cond (flt a 0x40000000#32)
  (fadd (cond (BitVec.ult a 0x32800000#32) (tiny0 a) (near0 a)).hi (cond (BitVec.ult a 0x32800000#32) (tiny0 a) (near0 a)).lo)
  (farOut (farSum 0 a) a)

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (x : W) : W :=
    let ux : W := x
    cond (flt x 0x40000000#32)
        (let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
        let lnx2 : DF := (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32)) (DF.mk (fneg ln2.hi) (fneg ln2.lo)))
        let v : DF := default
        let v :=
          cond (BitVec.ult ux 0x32800000#32)
            (let neg_g : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
            let v := (asif_df_add neg_g (DF.mk (fneg lnx2.hi) (fneg lnx2.lo)))
            v)
            (let t : DF := (asif_df_2prod x x)
            let u_i : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let u_r : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x40000000#32)) 0x3f000000#32)
            let i0 : DF := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u_i)
            let r0 : DF := (asif_ibessel_eval_df ASIF_K0_R0_HI ASIF_K0_R0_LO 12#32 u_r)
            let prod : DF := (asif_df_mul lnx2 i0)
            let v := (asif_df_add r0 (DF.mk (fneg prod.hi) (fneg prod.lo)))
            v)
        (fadd v.hi v.lo))
      <|
    let e : W := ((ux >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let spio2 : DF := (DF.mk 0x3fa06c99#32 0xaf1d8fa7#32)
    let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
    let Q : DF := default
    let Q :=
      cond (fle 0x41000000#32 x)
        (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x3f800000#32))
        let Q := (asif_ibessel_eval_df ASIF_Q0_0_8_HI ASIF_Q0_0_8_LO 11#32 u)
        Q)
        (let Q :=
          cond (fle 0x40800000#32 x)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41800000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q0_8_4_HI ASIF_Q0_8_4_LO 11#32 u)
            Q)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x41000000#32) (fneg 0x40400000#32))
            let Q := (asif_ibessel_eval_df ASIF_Q0_4_2_HI ASIF_Q0_4_2_LO 11#32 u)
            Q)
        Q)
    let base : DF := (asif_df_mul Q (asif_df_mul isq spio2))
    let ke : W := 0#32
    let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg x) 0x00000000#32))
    let ev : DF := r2
    (asif_mc_scale_df_pow2 (asif_df_mul base ev) (ke - k))

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_K0 >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_K0 >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_K0 (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_K0 (BitVec.ofNat 32 k)) 1#32)) none) 49

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_K0.map fun l => at1 l 0#32

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_div asif_df_fast2sum asif_exp_df_scaled asif_mc_scale_df_pow2 asif_bessel_inv_sqrt_norm asif_ibessel_eval_df evalT
  asif_lgamma_log_df_pos

theorem raw_eq (a : W) : raw a = main a := by
  have b1 : Nat.beq 0 0 = true := rfl
  have b2 : Nat.beq 1 0 = false := rfl
  have b3 : Nat.beq 2 0 = false := rfl
  have b4 : Nat.beq 0 2 = false := rfl
  have b5 : Nat.beq 1 2 = false := rfl
  have b6 : Nat.beq 2 2 = true := rfl
  unfold raw main farOut farBase farSum farPart farArg starW starS shiftOf near0 tiny0 restArg nearArg lnHalf BesselK.neg mant halfExpo rootHalfPi
  dsimp only
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = q
  obtain ⟨r2, ke⟩ := q
  dsimp only
  cases flt a 0x40000000#32
  · cases fle 0x41000000#32 a <;> cases fle 0x40800000#32 a <;>
      (simp only [evalQ00, evalQ01, evalQ02, b1, b2, b3, b4, b5, b6, cond_t, cond_f] <;> rfl)
  · cases BitVec.ult a 0x32800000#32 <;> (simp only [eval04, evalR0, cond_t, cond_f] <;> rfl)

theorem shape (x : W) : as_if_k0f_cr x =
    cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (cond ((x &&& 0x80000000#32) != 0) (cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32)
    (cond (x == 0#32) 0x7f800000#32 (cond (BitVec.ule 0x42cc0000#32 x) 0x00000000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main x) (main x))))) := by
  rw [← raw_eq]
  rfl

/-! ### The branches -/

theorem lookup_hit : ∀ l ∈ ASIF_HARD_K0, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss {a : W} (h : a ∉ hardWords) : lookup a = none := table_none 49 h (by decide +kernel)

/-- The table entry of a positive input, or the computed value. -/
theorem eq_main (lo : 0 < x.toNat) (hi : x.toNat < 0x42cc0000) :
    (∃ l ∈ ASIF_HARD_K0, x = at1 l 0#32 ∧ as_if_k0f_cr x = at1 l 1#32) ∨ (x ∉ hardWords ∧ as_if_k0f_cr x = main x) := by
  have n0 : (x == 0#32) = false := word_beq_f (by change _ ≠ 0; omega)
  rw [shape, ult_f (by rw [mag_eq]; change _ ≤ 0x7f800000; omega), cond_f, sign_test, decide_eq_false (by omega), cond_f, n0,
    cond_f, ule_f (by change _ < 0x42cc0000; omega), cond_f]
  by_cases h : x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, by simp only [cond_t]⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> simp only [cond_t, cond_f]

/-- From 102 on, `+∞` included. -/
theorem eq_zero (lo : 0x42cc0000 ≤ x.toNat) (hi : x.toNat ≤ 0x7f800000) : as_if_k0f_cr x = 0#32 := by
  have n0 : (x == 0#32) = false := word_beq_f (by change _ ≠ 0; omega)
  rw [shape, ult_f (by rw [mag_eq]; change _ ≤ 0x7f800000; omega), cond_f, sign_test, decide_eq_false (by omega), cond_f, n0,
    cond_f, ule_t (by change 0x42cc0000 ≤ _; omega), cond_t]

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_k0f_cr x = fadd x x := by
  rw [shape, ult_t (by rw [mag_eq]; change 0x7f800000 < _; omega)]; rfl

/-- Negative numbers and `-∞`. -/
theorem eq_neg (lo : 0x80000000 < x.toNat) (hi : x.toNat ≤ 0xff800000) : as_if_k0f_cr x = 0x7fc00000#32 := by
  rw [shape, ult_f (by rw [mag_eq]; change _ ≤ 0x7f800000; omega), cond_f, sign_test, decide_eq_true (by omega), cond_t,
    mag_beq_f (by change _ ≠ 0; omega)]
  rfl

/-- The result from `2^-26` to 2, for the kernel. -/
noncomputable def nearF (a : W) (k : W → Bool) : Bool := near0F a fun v => forceWord (fadd v.hi v.lo) k

theorem nearF_sound {a : W} {k : W → Bool} (h : nearF a k = true) : k (fadd (near0 a).hi (near0 a).lo) = true := by
  rwa [nearF, near0F_eq, forceWord_eq] at h

end AsIf.K0
