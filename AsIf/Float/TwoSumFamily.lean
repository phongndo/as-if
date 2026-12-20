import AsIf.Float.TwoSumOverflow
import AsIf.Float.Nearest

/-!
Complete preimage of a finite first sum and an overflowing second
operation in binary32 TwoSum. The enumeration is over signed integer
values in units of 2^-149. Every member is nonzero in both positions.
-/

namespace AsIf.EFT

theorem RN.negate {f : Format} {a s : Int} (h : RN f a s) : RN f (-a) (-s) := by
  refine ⟨?_,?_,fun le => ?_,fun le => ?_⟩
  · rw [Int.natAbs_neg]; exact h.fin
  · rw [Int.natAbs_neg,Int.natAbs_neg]; exact h.mag
  · have := h.neg
    omega
  · have := h.pos
    omega

namespace TwoSumFamily
open Grid Format

def top : Int := 16777215 * 2^253
def small (i : Nat) : Int := (4*(i : Int)+3) * 2^252

private theorem top_value {k : Nat} (lo : 0x7f000000 ≤ k) (hi : k < 0x7f800000) :
    value binary32.n k = (k - 0x7e800000) * 2^253 := by
  have hn : binary32.n = 8388608 := rfl
  rw [value,spacing,hn,show k / 8388608 = 254 by omega,ite_eq_right (by decide)]
  have m := Nat.div_add_mod k 8388608
  rw [show k / 8388608 = 254 by omega] at m
  rw [show 8388608 + k%8388608 = k - 0x7e800000 by omega]

private theorem fits_top : Fits binary32 top :=
  ⟨binary32.last,by decide,by decide +kernel⟩

private theorem fits_small {i : Nat} (hi : i < 4194303) : Fits binary32 (small i) := by
  have top_eq : value binary32.n (binary32.inf - 1) = 16777215 * 2^253 := by decide +kernel
  have h : 4*i+3 < 2*binary32.n := by change 4*i+3 < 16777216; omega
  have u : (4*i+3) * 2^252 ≤ value binary32.n (binary32.inf - 1) := by
    rw [top_eq]
    omega
  obtain ⟨k,hk,eq⟩ := exists_code_of_mant binary32 h u
  refine ⟨k,hk,?_⟩
  unfold small
  omega

/-- Necessity. At equality with the error bound, the spacing on the
left of the rounded result is a full top ulp and its code must be even. -/
private theorem classify {a s : Int} (ha : Fits binary32 a) (h : RN binary32 (a+top) s)
    (bad : 2*(s-(a+top)) = 2^253) : ∃ i < 4194303, a = -small i := by
  have ha' : a.natAbs ≤ 16777215 * 2^253 := ha.bound
  have hx : 0 ≤ a+top := by unfold top; omega
  have hs := h.pos hx
  let k := round binary32 1 (a+top).natAbs
  have high : k < 0x7f800000 := h.fin
  have hv : value binary32.n k = s.natAbs := h.mag
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,show value binary32.n 0 = 0 by decide] at hv
    omega
  have lower := ((round_correct binary32 (by decide : 0 < 1) (a+top).natAbs).2
      (k-1) (show k-1 < 0x7f800000 by omega)).mp (show k-1 < k by omega)
  rw [Above,Nat.one_mul,Nat.one_mul,Nat.sub_add_cancel hk,hv] at lower
  have st := step binary32.nt (k-1)
  rw [Nat.sub_add_cancel hk,hv] at st
  have lim : spacing binary32.n (k-1) ≤ 2^253 :=
    spacing_mono (show k-1 ≤ 0x7f7fffff by omega)
  have prop : spacing binary32.n (k-1) = 2^253 ∧ (k-1)%2 = 1 := by omega
  have lo : 0x7f000000 < k := by
    apply Nat.lt_of_not_ge
    intro le
    have hlt : spacing binary32.n (k-1) ≤ 2^252 :=
      spacing_mono (show k-1 ≤ 0x7effffff by omega)
    omega
  rw [top_value (Nat.le_of_lt lo) high] at hv
  refine ⟨(0x7f7ffffe-k)/2,by omega,?_⟩
  unfold top small at *
  omega

/-- Sufficiency. The exact sum is halfway between two top-binade
numbers. The upper neighbor has an even significand. -/
private theorem realize {i : Nat} (hi : i < 4194303) :
    ∃ s, RN binary32 (-small i + top) s ∧ 2*(s-(-small i + top)) = 2^253 := by
  let k := 0x7f7ffffe - 2*i
  have lo : 0x7f000000 < k := by unfold k; omega
  have up : k+1 < 0x7f800000 := by unfold k; omega
  have h : round binary32 1 (-small i + top).natAbs = k := by
    apply round_eq_of_bracket binary32 (by decide) (show k < 0x7f800000 by omega)
    · right
      rw [Above,Nat.one_mul,Nat.one_mul,top_value (by omega) (by omega),
        top_value (by omega) (by omega)]
      unfold k top small
      omega
    · rw [Above,Nat.one_mul,Nat.one_mul,top_value (by omega) (by omega),
        top_value (by omega) (by omega)]
      unfold k top small
      omega
  refine ⟨↑(value binary32.n k),⟨?_,?_,?_,?_⟩,?_⟩
  · rw [h]
    change k < 0x7f800000
    omega
  · rw [h,Int.natAbs_natCast]
  · intro; omega
  · unfold small top
    omega
  · rw [top_value (by omega) (by omega)]
    unfold k small top
    omega

/-- Ordered integer inputs in smallest-subnormal units. -/
def inputs (j : Nat) : Int × Int :=
  if j < 4194303 then (-small j, top) else (small (j-4194303), -top)

def bad (a b : Int) :=
  Fits binary32 a ∧ Fits binary32 b ∧
    ∃ s, RN binary32 (a+b) s ∧ Overflow binary32 (s-a)

private theorem reflect {a b : Int} (h : bad a b) : bad (-a) (-b) := by
  obtain ⟨ha,hb,s,hs,ho⟩ := h
  refine ⟨ha.neg,hb.neg,-s,?_,?_⟩
  · rw [show -a + -b = -(a+b) by omega]
    exact hs.negate
  · unfold Overflow
    rw [show -s - -a = -(s-a) by omega,Int.natAbs_neg]
    exact ho

private theorem member {i : Nat} (hi : i < 4194303) : bad (-small i) top := by
  obtain ⟨s,hs,err⟩ := realize hi
  refine ⟨(fits_small hi).neg,fits_top,s,hs,(hs.overflow_iff fits_top (by decide)).mpr ?_⟩
  exact Or.inl ⟨by decide +kernel,err⟩

theorem coverage (a b : Int) :
    bad a b ↔ ∃ j < 8388606, inputs j = (a,b) := by
  constructor
  · rintro ⟨ha,hb,s,hs,ho⟩
    have bd := (hs.overflow_iff hb (by decide)).mp ho
    change (b = top ∧ 2*(s-(a+b)) = 2^253) ∨
      (b = -top ∧ 2*((a+b)-s) = 2^253) at bd
    rcases bd with ⟨rfl,err⟩|⟨rfl,err⟩
    · obtain ⟨i,hi,h⟩ := classify ha hs err
      exact ⟨i,by omega,by simp [inputs,hi,h]⟩
    · have neg := hs.negate
      rw [show -(a + -top) = -a + top by omega] at neg
      obtain ⟨i,hi,h⟩ := classify ha.neg neg (by omega)
      refine ⟨i+4194303,by omega,?_⟩
      simp [inputs,show ¬i+4194303 < 4194303 by omega]
      omega
  · rintro ⟨j,hj,eq⟩
    unfold inputs at eq
    split at eq
    · simp only [Prod.mk.injEq] at eq
      rw [← eq.1,← eq.2]
      exact member (by omega)
    · simp only [Prod.mk.injEq] at eq
      rw [← eq.1,← eq.2]
      have h := reflect (member (show j-4194303 < 4194303 by omega))
      rwa [Int.neg_neg] at h

theorem distinct {i j : Nat} (same : inputs i = inputs j) : i = j := by
  unfold inputs at same
  split at same <;> split at same <;> simp only [Prod.mk.injEq,small,top] at same <;> omega

end TwoSumFamily
end AsIf.EFT
