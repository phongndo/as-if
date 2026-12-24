import AsIf.AArch64.Math32.LambertW0f
import AsIf.X86.Math32.LambertW0f
import AsIfReal.LambertWDomain
import AsIfReal.LambertWStart

/-!
**The premise about `lambert_w0f`.** The AsIf files about the bytes of `as_if_lambert_w0f_cr` have
the premise `Lambert.InRange`: the iterates of the loop are never so large that the conversion to an
integer fails. The error bounds of the iteration say more. Each iterate is at most `2^7`. With this
the theorems about the bytes hold without the premise.
-/

namespace AsIfReal.Machine.LambertW0f

open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Machine AsIf.Machine.Math32
open AsIfReal.LambertW AsIfReal.Softsign Real

theorem word_fits {a : W} (h : |real a| ≤ 2^22) :
    Span.Is a [(0, 0x4a800000), (0x80000000, 0xca800000)] := by
  rw [Hypot1.abs_code, div_le_iff₀ (by positivity)] at h
  have l : a.toNat % 2^31 ≤ 0x4a800000 := by
    have v : value F.n 0x4a800000 = 2^171 := by decide +kernel
    refine value_le.mp ?_
    rw [v]
    have e : (2:ℝ)^22 * 2^149 = ((2^171 : ℕ) : ℝ) := by rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    have : (value F.n (a.toNat % 2^31) : ℝ) ≤ ((2^171 : ℕ) : ℝ) := h.trans_eq e
    exact Nat.cast_le.mp this
  have := a.isLt
  simp only [Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff]
  omega

theorem fits {V K Q : ℝ} {w : DF} (dom : Dom V) (h : Iter V w K Q) (hK : K ≤ 0.2) (hQ : Q ≤ 1/8) :
    Lambert.Fits w := by
  obtain ⟨-, -, e, he, top, -⟩ := h.run dom hK hQ
  have t : |real w.hi| ≤ 2^7 := top.trans (pow_le_pow_right₀ (by norm_num) he)
  have s := h.ok.small
  exact ⟨word_fits (t.trans (by norm_num)), word_fits (by
    norm_num [-abs_nonneg, -abs_pos] at *; linarith)⟩

theorem in_range : Lambert.InRange := by
  intro x s
  have s : (0x32800000 ≤ x.toNat ∧ x.toNat ≤ 0x7f7fffff) ∨
      (0xb2800000 ≤ x.toNat ∧ x.toNat ≤ 0xbebc5ab1) := by
    simpa only [Lambert.inputs, Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true,
      Span.within_iff] using s
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have h2 : x.toNat < 0xbebc5ab2 := by omega
  obtain ⟨dom, i0⟩ := start fx (by omega) h2
  have hV := (lambertW_spec ((domain_iff fx).mpr h2)).2
  have f0 := fits dom i0 le_rfl le_rfl
  have i1 := i0.next (K' := 0.0062) (Q' := 0.0035) fx hV dom le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f1 := fits dom i1 (by norm_num) (by norm_num)
  have i2 := i0.twice fx hV dom
  have f2 := fits dom i2 (by norm_num) (by norm_num)
  have f3 := fits dom (i2.next fx hV dom) (by norm_num) (by norm_num)
  cases flt x (fneg 0x3eb33333#32) with
  | true => exact ⟨f0, f1, f2, f3, trivial⟩
  | false => exact ⟨f0, f1, f2, trivial⟩

/-- The x86-64 code of `as_if_lambert_w0f_cr` computes the definition in Source.lean. -/
theorem x64 {E Ab} (h : ∀ d ∈ X86.Machine32.as_if_lambert_w0f_cr.callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_lambert_w0f_cr X86.Calls32.as_if_lambert_w0f_cr) :=
  X86.Machine32.as_if_lambert_w0f_cr.fn_of_range in_range h

/-- The AArch64 code of `as_if_lambert_w0f_cr` computes the definition in Source.lean. -/
theorem a64 {E Ab} (h : ∀ d ∈ AArch64.Machine32.as_if_lambert_w0f_cr.callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_lambert_w0f_cr AArch64.Calls32.as_if_lambert_w0f_cr) :=
  AArch64.Machine32.as_if_lambert_w0f_cr.fn_of_range in_range h

end AsIfReal.Machine.LambertW0f
