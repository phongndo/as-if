import AsIf.MathCore.Sigmoid1All
import AsIf.MathCore.Expm1Grid

/-! The table of `as_if_sigmoidf_cr`, and the ranges of its inputs. -/

namespace AsIf.Sigmoid1
open MathCore EFT EFT.Lane Grid
open AsIf.Hyp (covers covers_sound)
open AsIf.Exp (wordOf)

/-! The table. -/

/-- `y` is the rounded value at the word `x`. -/
noncomputable def hardOk (mk : Make) (x : W) (y : Nat) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s : Int := cond (Nat.ble (2^31) x.toNat) (-(m : Int)) (m : Int)
  decide (val x = s*2^(149-g)) && Nat.ble g 60 && pointIs mk g s y

theorem entries_ok : (hardWords.all fun x => hardOk (sigmoidAt 1 12) x (as_if_sigmoidf_cr x).toNat) = true := by
  decide +kernel

/-! Ranges of words, as ranges of `s` for each scale `g`. -/

/-- The words with a code from `lo` to `hi-1` and the sign `neg` lie in the spans. -/
def coverOk (spans : List Span) (neg : Bool) (lo hi : Nat) : Bool :=
  (List.range (hi/2^23 + 1 - lo/2^23)).all fun i =>
    let e := lo/2^23 + i
    let a : Int := 2^23 + cond (Nat.beq i 0) ((lo%2^23 : Nat) : Int) 0
    let b : Int := cond (Nat.beq e (hi/2^23)) (2^23 + ((hi%2^23 : Nat) : Int)) (2^24)
    covers ((spans.filter fun r => r.g == 150-e && decide (r.lo < 0) == neg).map fun r => (r.lo, r.hi)) (cond neg (-b+1) a) (cond neg (-a+1) b)

theorem coverOk_sound {spans : List Span} {neg : Bool} {lo hi : Nat} (h : coverOk spans neg lo hi = true) {c g : Nat} {s : Int}
    (h1 : lo ≤ c) (h2 : c < hi) (hg : g = 150 - c/2^23) (hs : s = cond neg (-((2^23 + c%2^23 : Nat) : Int)) ((2^23 + c%2^23 : Nat) : Int)) :
    ∃ r ∈ spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
  have ends : lo/2^23 ≤ c/2^23 ∧ c/2^23 ≤ hi/2^23 := ⟨Nat.div_le_div_right h1, Nat.div_le_div_right (Nat.le_of_lt h2)⟩
  unfold coverOk at h
  have t := List.all_eq_true.mp h (c/2^23 - lo/2^23) (List.mem_range.mpr (by omega))
  dsimp only at t
  rw [show lo/2^23 + (c/2^23 - lo/2^23) = c/2^23 by omega] at t
  obtain ⟨r, mem, a, b⟩ := covers_sound t (s := s) (by
    cases neg
    · simp only [Bool.cond_false] at hs ⊢
      cases z : Nat.beq (c/2^23 - lo/2^23) 0
      · simp only [Bool.cond_false]; omega
      · have := Nat.eq_of_beq_eq_true z
        simp only [Bool.cond_true]; omega
    · simp only [Bool.cond_true] at hs ⊢
      cases z : Nat.beq (c/2^23) (hi/2^23)
      · simp only [Bool.cond_false]; omega
      · have := Nat.eq_of_beq_eq_true z
        simp only [Bool.cond_true]; omega) (by
    cases neg
    · simp only [Bool.cond_false] at hs ⊢
      cases z : Nat.beq (c/2^23) (hi/2^23)
      · simp only [Bool.cond_false]; omega
      · have := Nat.eq_of_beq_eq_true z
        simp only [Bool.cond_true]; omega
    · simp only [Bool.cond_true] at hs ⊢
      cases z : Nat.beq (c/2^23 - lo/2^23) 0
      · simp only [Bool.cond_false]; omega
      · have := Nat.eq_of_beq_eq_true z
        simp only [Bool.cond_true]; omega)
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  rw [Bool.and_eq_true, beq_iff_eq] at e
  exact ⟨r, mem, by rw [hg]; exact e.1, a, b⟩

/-- The separation that the error bounds need, in units of `2^-48` of the value, from `x = s/2^17` on. -/
def rates : Bool → List Nat
  | true => [247, 161, 92, 58, 41, 32, 28, 26, 25, 24, 24]
  | false => [0, 0, 33, 31, 23, 18, 16, 15, 15, 14, 14]

/-- The parameters that the error bounds rely on. -/
def spanFits (r : Span) : Bool :=
  r.sound && decide (17 ≤ r.g) && Nat.beq r.rel (cond (Nat.ble 28 r.g) (2^22) ((rates (decide (r.lo < 0))).getD (r.g-17) 0*2^32)) &&
    decide (r.lo < 0 ↔ r.hi ≤ 0)

theorem spans_fit : spans.all spanFits = true := by decide +kernel

/-- `2^-11 ≤ x < 17.5`, and `-104 < x ≤ -2^-11`. -/
theorem spans_cover : coverOk spans false 0x3a000000 0x418c0000 = true ∧ coverOk spans true 0x3a000000 0x42d00000 = true := by
  decide +kernel

end AsIf.Sigmoid1
