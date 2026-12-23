import AsIf.MathCore.Log2p1Analysis

/-! What the analyses of `Log2p1Analysis` say about the parts of the branch `|x| ≤ 1/8`, in units of `2^-160`. -/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane Real32 LogTools Model Model.Model

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- **The part `p1`**: close to `-1/4` and to the polynomial `coefA1` at `x`, for `|x| ≤ 1/8`. -/
theorem a1_near {x : W} (h : Inside [x] rangeA1) :
    finite (p1C x).hi ∧ finite (p1C x).lo ∧
      Within ((rv (p1C x).hi + ((2^158 : Int) : Rat)/unit)*unit) ((2^155 : Nat) : Rat) ∧
      Within (rv (p1C x).lo*unit) ((2^135 : Nat) : Rat) ∧
      Within ((rv (p1C x).hi + rv (p1C x).lo - series coefA1 (rv x))*unit) ((2^120 : Nat) : Rat) := by
  obtain ⟨ρ, ms, b, f, ok⟩ := analyze_sound a1_analysis (by decide) h
  unfold a1Ok at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨r1, r2⟩, g⟩ := ok
  have h0 : get (run stageA1 [x]) 0 = x := get_run stageA1 (l := [x]) (i := 0) (Nat.zero_lt_succ 0)
  have s3 := gap_sound b f (horner_sound b (2^88) (f.2 0).2 coefA1) g
  rw [h0] at s3
  have s1 := (size_sound b (Model.add_sound (f.2 102).2 (const_sound (ρ := ρ) (2^158)))).mono
    (Rat.natCast_le_natCast.mpr (Nat.ble_eq.mp r1))
  have e1 : (p1C x).hi = get (run stageA1 [x]) 102 := by rw [a1_eq]
  have e2 : (p1C x).lo = get (run stageA1 [x]) 104 := by rw [a1_eq]
  rw [e1, e2]
  exact ⟨(f.2 102).1, (f.2 104).1, s1, reg_bound b f r2, s3⟩

/-- **The part `p`**, from `x` and the pair `p1 = (a, b)`. -/
theorem a2_near {x a b : W} (h : Inside [x, a, b] rangeA2) :
    finite (p2C x ⟨a, b⟩).hi ∧ finite (p2C x ⟨a, b⟩).lo ∧
      Within ((rv (p2C x ⟨a, b⟩).hi + ((2^159 : Int) : Rat)/unit)*unit) ((2^156 : Nat) : Rat) ∧
      Within (rv (p2C x ⟨a, b⟩).lo*unit) ((2^136 : Nat) : Rat) ∧
      Within ((rv (p2C x ⟨a, b⟩).hi + rv (p2C x ⟨a, b⟩).lo -
        ((((rv a + rv b)*rv x + (pairU 0x3eaaaaab#32 0xb22aaaab#32 : Rat)/unit)*rv x +
          (pairU 0xbf000000#32 0x00000000#32 : Rat)/unit)))*unit) ((2^115 : Nat) : Rat) := by
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound a2_analysis (by decide) h
  unfold a2Ok at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨r1, r2⟩, g⟩ := ok
  have old (i : Nat) (lt : i < 3) : get (run stageA2 [x, a, b]) i = get [x, a, b] i := get_run stageA2 lt
  have h0 : get (run stageA2 [x, a, b]) 0 = x := old 0 (by decide)
  have h1 : get (run stageA2 [x, a, b]) 1 = a := old 1 (by decide)
  have h2 : get (run stageA2 [x, a, b]) 2 = b := old 2 (by decide)
  have X := (f.2 0).2
  have A := (f.2 1).2
  have B := (f.2 2).2
  rw [h0] at X
  rw [h1] at A
  rw [h2] at B
  have M := Model.add_sound (mul_sound bd (2^88) (trimmed_sound bd (2^88) (Model.add_sound (mul_sound bd (2^88)
    (Model.add_sound A B) X) (const_sound (ρ := ρ) (pairU 0x3eaaaaab#32 0xb22aaaab#32)))) X)
    (const_sound (ρ := ρ) (pairU 0xbf000000#32 0x00000000#32))
  have s3 := gap_sound bd f M g
  have s1 := (size_sound bd (Model.add_sound (f.2 43).2 (const_sound (ρ := ρ) (2^159)))).mono
    (Rat.natCast_le_natCast.mpr (Nat.ble_eq.mp r1))
  have e1 : (p2C x ⟨a, b⟩).hi = get (run stageA2 [x, a, b]) 43 := by rw [a2_eq]
  have e2 : (p2C x ⟨a, b⟩).lo = get (run stageA2 [x, a, b]) 45 := by rw [a2_eq]
  rw [e1, e2]
  exact ⟨(f.2 43).1, (f.2 45).1, s1, reg_bound bd f r2, s3⟩

/-- **The result** `(x + x^2*p)*log2 e` for the pair `p = (a, b)` and `|x| ≤ 2^(1-k)`. -/
theorem b_near {k : Nat} (k1 : 4 ≤ k) (k2 : k ≤ 51) {x a b : W} (h : Inside [x, a, b] (rangeB k)) :
    finite (resC x ⟨a, b⟩).hi ∧ finite (resC x ⟨a, b⟩).lo ∧
      Within ((rv (resC x ⟨a, b⟩).hi + rv (resC x ⟨a, b⟩).lo -
        (rv x + rv x*rv x*(rv a + rv b))*((pairU 0x3fb8aa3b#32 0x32a57060#32 : Rat)/unit))*unit)
        ((2^(118-k) : Nat) : Rat) := by
  have all := List.all_eq_true.mp b_analysis (k-4) (List.mem_range.mpr (by omega))
  rw [show k-4+4 = k by omega, show 96-(k-4) = 100-k by omega, show 114-(k-4) = 118-k by omega] at all
  obtain ⟨ρ, ms, bd, f, g⟩ := analyze_sound all (by rw [show (rangeB k).length = 3 from rfl]; decide) h
  have old (i : Nat) (lt : i < 3) : get (run stageB [x, a, b]) i = get [x, a, b] i := get_run stageB lt
  have h0 : get (run stageB [x, a, b]) 0 = x := old 0 (by decide)
  have h1 : get (run stageB [x, a, b]) 1 = a := old 1 (by decide)
  have h2 : get (run stageB [x, a, b]) 2 = b := old 2 (by decide)
  have X := (f.2 0).2
  have A := (f.2 1).2
  have B := (f.2 2).2
  rw [h0] at X
  rw [h1] at A
  rw [h2] at B
  have M := mul_sound bd (2^(100-k)) (Model.add_sound X (mul_sound bd (2^(100-k))
    (trimmed_sound bd (2^(100-k)) (mul_sound bd (2^(100-k)) X X)) (Model.add_sound A B)))
    (const_sound (ρ := ρ) (pairU 0x3fb8aa3b#32 0x32a57060#32))
  have s3 := gap_sound bd f M g
  have e1 : (resC x ⟨a, b⟩).hi = get (run stageB [x, a, b]) 34 := by rw [b_eq]
  have e2 : (resC x ⟨a, b⟩).lo = get (run stageB [x, a, b]) 36 := by rw [b_eq]
  rw [e1, e2]
  exact ⟨(f.2 34).1, (f.2 36).1, s3⟩

end AsIf.Log2p1
