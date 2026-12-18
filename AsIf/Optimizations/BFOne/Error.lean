import AsIf.Optimizations.BFOne.Precision

/-!
Compare the two arithmetic definitions on finite BF16 inputs. `Odd.viaNearest`
performs an ordinary, gradually rounded wide FMA then rounds again;
`Fused.fma` rounds the exact sum just once. Both include the sign of zero.
-/

namespace AsIf.BFOne
open Grid AsIf.Dyadic Fused
variable {g : Format} {d : Nat} {h : Odd.Extension .bfloat16 g}

/-- Compare encodings on finite inputs only. NaN choices need not agree. -/
def wrongAt (h : Odd.Extension .bfloat16 g) (x y c : Nat) : Prop :=
  Odd.viaNearest h x y c ≠ fma .bfloat16 .nearest 0x7fc0
    (read .bfloat16 x) (read .bfloat16 y) (read .bfloat16 c)

abbrev wrong := wrongAt Odd.bfloat

private theorem wrong_mag {x y c : Nat} {v : Int} {t : Bool}
    (finite : ((read .bfloat16 x).mul (read .bfloat16 y)).add .nearest
      ((read .bfloat16 c).scale 133) = .finite v t) :
    wrongAt h x y c ↔ Precision.twice h v.natAbs ≠ Precision.direct v.natAbs := by
  rw [wrongAt, Precision.through h finite]
  change _ ≠ write .bfloat16 .nearest _ (Exact.add .nearest _ (Exact.scale 133 _)) ↔ _
  rw [finite]
  change Format.bfloat16.pack (negative v t) _ ≠
    Format.bfloat16.pack (negative v t) (Precision.direct v.natAbs) ↔ _
  unfold Format.pack
  split <;> omega

def sint (s : Bool) (m : Nat) : Int := if s then -↑m else ↑m

private theorem mid_pos (i : Nat) : ulp i < mid i := by
  have pos : 0 < ulp i := Nat.pow_pos (by decide)
  calc ulp i = 1 * ulp i := (Nat.one_mul _).symm
    _ < (65536 * mant 128 i + 32768) * ulp i := Nat.mul_lt_mul_of_pos_right (by omega) pos

private theorem oriented (w : Precision.Width h (16+d)) {p c : Nat} (neg : Bool)
    (hp : Small 65025 (p : Int)) :
    let a := value 128 c * 2^133
    let v := (p : Int) + sint neg a
    Precision.twice h v.natAbs ≠ Precision.direct v.natAbs ↔
    ∃ i, i < 0x7f80 ∧ p = mid i ∧ 0 < c ∧ 2*a * 2^d ≤ ulp i ∧ neg = decide (i%2 = 1) := by
  intro a v
  have nz : 0 < c ↔ 0 < a := by
    constructor
    · intro lt
      have h := increasing (n := 128) (by decide) lt
      rw [show value 128 0 = 0 by rfl] at h
      exact Nat.mul_pos h (by decide)
    · intro pos
      by_cases eq : c = 0
      · simp [a, eq, value] at pos
      omega
  have ha : (sint neg a).natAbs = value 128 c * 2^133 := by
    cases neg <;> simp only [sint, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg,
      Int.natAbs_natCast] <;> rfl
  by_cases h : 0 ≤ v
  · rw [Precision.wrong_iff w hp ha (Int.natAbs_of_nonneg h).symm]
    apply exists_congr
    intro i
    rw [show (sint neg a).natAbs = a from ha, Bool.eq_iff_iff, decide_eq_true_eq]
    cases neg <;> simp only [sint, Bool.false_eq_true, ↓reduceIte, false_iff, true_iff] <;> omega
  · have hp' : Small 65025 (-(p : Int)) := by
      simpa only [Small, Int.natAbs_neg] using hp
    have ha' : (-sint neg a).natAbs = value 128 c * 2^133 := by rw [Int.natAbs_neg, ha]
    have sum : -(p : Int) + -sint neg a = (v.natAbs : Int) := by unfold v at *; omega
    rw [Precision.wrong_iff w hp' ha' sum]
    apply exists_congr
    intro i
    have := mid_pos i
    have := Nat.le_mul_of_pos_right (2*a) (Nat.pow_pos (n := d) (by decide : 0 < 2))
    cases neg <;> simp [v, sint] at h <;> omega

private theorem read_word (s : Bool) {m : Nat} (hm : m < 0x7f80) :
    read .bfloat16 (Format.bfloat16.pack s m) = .finite (sint s (value 128 m)) s := by
  change m < Format.bfloat16.inf at hm
  rw [read_pack s (Nat.lt_trans hm Format.bfloat16.room), ite_eq_right
    (Nat.not_lt.mpr (Nat.le_of_lt hm)), ite_eq_right (Nat.ne_of_lt hm)]
  rfl

private theorem orient (s t u : Bool) (x y z : Nat) :
    (sint s x * sint t y + sint u z * ↑(2^133 : Nat)).natAbs =
      ((↑(x*y) : Int) + sint ((s ^^ t) ^^ u) (z * 2^133)).natAbs := by
  cases s <;> cases t <;> cases u <;>
    simp [sint, Int.neg_mul, Int.mul_neg] <;> omega

/-- All finite magnitudes and sign choices, including signed zero.
For a qualifying product and nonzero addend magnitude, precisely one
addend sign makes double rounding wrong. -/
theorem mismatchAt (w : Precision.Width h (16+d)) (s t u : Bool) {x y c : Nat}
    (hx : x < 0x7f80) (hy : y < 0x7f80) (hc : c < 0x7f80) :
    wrongAt h (Format.bfloat16.pack s x) (Format.bfloat16.pack t y) (Format.bfloat16.pack u c) ↔
      ∃ i, i < 0x7f80 ∧ value 128 x * value 128 y = mid i ∧ 0 < c ∧
        2 * (value 128 c * 2^133) * 2^d ≤ ulp i ∧ ((s ^^ t) ^^ u) = decide (i%2 = 1) := by
  have hp : Small 65025 (↑(value 128 x * value 128 y) : Int) :=
    ⟨mant 128 x * mant 128 y, shift 128 x + shift 128 y, by
      rw [Int.natAbs_natCast, fields, fields, Nat.pow_add, Nat.mul_mul_mul_comm],
      Nat.mul_le_mul (mant_bound _) (mant_bound _)⟩
  have h := read_word s hx
  have g := read_word t hy
  have f := read_word u hc
  have fin : ∃ z, ((read .bfloat16 (Format.bfloat16.pack s x)).mul
      (read .bfloat16 (Format.bfloat16.pack t y))).add .nearest
      ((read .bfloat16 (Format.bfloat16.pack u c)).scale 133) =
      .finite (sint s (value 128 x) * sint t (value 128 y) +
        sint u (value 128 c) * ↑(2^133 : Nat)) z := by
    rw [h,g,f]; exact ⟨_, rfl⟩
  obtain ⟨_, eq⟩ := fin
  rw [wrong_mag eq, orient]
  exact oriented w _ hp

theorem mismatch (s t u : Bool) {x y c : Nat}
    (hx : x < 0x7f80) (hy : y < 0x7f80) (hc : c < 0x7f80) :
    wrong (Format.bfloat16.pack s x) (Format.bfloat16.pack t y) (Format.bfloat16.pack u c) ↔
      ∃ i, i < 0x7f80 ∧ value 128 x * value 128 y = mid i ∧ 0 < c ∧
        2 * (value 128 c * 2^133) ≤ ulp i ∧ ((s ^^ t) ^^ u) = decide (i%2 = 1) := by
  simpa only [Nat.pow_zero, Nat.mul_one] using
    mismatchAt (h := Odd.bfloat) (d := 0) ⟨rfl, Nat.le_refl _⟩ s t u hx hy hc

end AsIf.BFOne
