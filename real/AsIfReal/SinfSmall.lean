import AsIfReal.TrigSep
import AsIfReal.Expm1
import AsIfReal.Sinh
import AsIf.MathCore.SinfHard
import AsIf.MathCore.SinpiMain
import AsIf.MathCore.TrigP295
import AsIf.MathCore.TrigP296
import AsIf.MathCore.TrigP297
import AsIf.MathCore.TrigP298
import AsIf.MathCore.TrigP299
import AsIf.MathCore.TrigP300
import AsIf.MathCore.TrigP301
import AsIf.MathCore.TrigP302
import AsIf.MathCore.TrigP303
import AsIf.MathCore.TrigP304
import AsIf.MathCore.TrigP305
import AsIf.MathCore.TrigP306

/-!
`as_if_sinf_cr` and `as_if_cosf_cr` for `|x| < π/4` (`|x|` below the word `0x3f490fdb`): zeros, the
range `|x| < 2^-12`, the tables, and the twelve checked binades of `2^-12 ≤ |x| < π/4`.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.Sinf AsIf.MathCore AsIf.EFT.Lane AsIfReal Real

set_option maxRecDepth 10000

/-! ### The binades -/

theorem four {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ c < 4, P c := by
  intro c hc
  match c, hc with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem chunk_ok {e c Δ E : ℕ} {L : Layout} {p : Piece} (s : trShape e c L p = true)
    (l : layoutOk L p Δ E = true) (r : pieceRun (goodClass Δ E errD) p = true) :
    trShape e c L p = true ∧ layoutOk L p Δ E = true ∧ pieceOk (goodClass Δ E errD) p = true :=
  ⟨s, l, pieceRun_eq _ _ ▸ r⟩

/-- What one binade gives. -/
def BinOk (ex : ℕ) : Prop := ∀ {a : W}, a.toNat / 2^23 = ex → 0x39800000 ≤ a.toNat → a.toNat < 0x3f490fdb →
  (a ∉ sinHard → Nearest (Real.sin (real a)) (sinMag a)) ∧ (a ∉ cosHard → Nearest (Real.cos (real a)) (cosMag a))

theorem bin295 : BinOk 115 := fun hx lo hi => small_bin (ex := 115) (Δ := TrigB295.Δ) (E := TrigB295.E)
  (ch := TrigB295.ch)
  (four (chunk_ok TrigB295.shape0 TrigB295.lay0 TrigB295.run0) (chunk_ok TrigB295.shape1 TrigB295.lay1 TrigB295.run1)
    (chunk_ok TrigB295.shape2 TrigB295.lay2 TrigB295.run2) (chunk_ok TrigB295.shape3 TrigB295.lay3 TrigB295.run3))
  (four TrigB295.cov0 TrigB295.cov1 TrigB295.cov2 TrigB295.cov3)
  (List.all_eq_true.mp TrigB295.sinAll) (List.all_eq_true.mp TrigB295.cosAll) hx lo hi

theorem bin296 : BinOk 116 := fun hx lo hi => small_bin (ex := 116) (Δ := TrigB296.Δ) (E := TrigB296.E)
  (ch := TrigB296.ch)
  (four (chunk_ok TrigB296.shape0 TrigB296.lay0 TrigB296.run0) (chunk_ok TrigB296.shape1 TrigB296.lay1 TrigB296.run1)
    (chunk_ok TrigB296.shape2 TrigB296.lay2 TrigB296.run2) (chunk_ok TrigB296.shape3 TrigB296.lay3 TrigB296.run3))
  (four TrigB296.cov0 TrigB296.cov1 TrigB296.cov2 TrigB296.cov3)
  (List.all_eq_true.mp TrigB296.sinAll) (List.all_eq_true.mp TrigB296.cosAll) hx lo hi

theorem bin297 : BinOk 117 := fun hx lo hi => small_bin (ex := 117) (Δ := TrigB297.Δ) (E := TrigB297.E)
  (ch := TrigB297.ch)
  (four (chunk_ok TrigB297.shape0 TrigB297.lay0 TrigB297.run0) (chunk_ok TrigB297.shape1 TrigB297.lay1 TrigB297.run1)
    (chunk_ok TrigB297.shape2 TrigB297.lay2 TrigB297.run2) (chunk_ok TrigB297.shape3 TrigB297.lay3 TrigB297.run3))
  (four TrigB297.cov0 TrigB297.cov1 TrigB297.cov2 TrigB297.cov3)
  (List.all_eq_true.mp TrigB297.sinAll) (List.all_eq_true.mp TrigB297.cosAll) hx lo hi

theorem bin298 : BinOk 118 := fun hx lo hi => small_bin (ex := 118) (Δ := TrigB298.Δ) (E := TrigB298.E)
  (ch := TrigB298.ch)
  (four (chunk_ok TrigB298.shape0 TrigB298.lay0 TrigB298.run0) (chunk_ok TrigB298.shape1 TrigB298.lay1 TrigB298.run1)
    (chunk_ok TrigB298.shape2 TrigB298.lay2 TrigB298.run2) (chunk_ok TrigB298.shape3 TrigB298.lay3 TrigB298.run3))
  (four TrigB298.cov0 TrigB298.cov1 TrigB298.cov2 TrigB298.cov3)
  (List.all_eq_true.mp TrigB298.sinAll) (List.all_eq_true.mp TrigB298.cosAll) hx lo hi

theorem bin299 : BinOk 119 := fun hx lo hi => small_bin (ex := 119) (Δ := TrigB299.Δ) (E := TrigB299.E)
  (ch := TrigB299.ch)
  (four (chunk_ok TrigB299.shape0 TrigB299.lay0 TrigB299.run0) (chunk_ok TrigB299.shape1 TrigB299.lay1 TrigB299.run1)
    (chunk_ok TrigB299.shape2 TrigB299.lay2 TrigB299.run2) (chunk_ok TrigB299.shape3 TrigB299.lay3 TrigB299.run3))
  (four TrigB299.cov0 TrigB299.cov1 TrigB299.cov2 TrigB299.cov3)
  (List.all_eq_true.mp TrigB299.sinAll) (List.all_eq_true.mp TrigB299.cosAll) hx lo hi

theorem bin300 : BinOk 120 := fun hx lo hi => small_bin (ex := 120) (Δ := TrigB300.Δ) (E := TrigB300.E)
  (ch := TrigB300.ch)
  (four (chunk_ok TrigB300.shape0 TrigB300.lay0 TrigB300.run0) (chunk_ok TrigB300.shape1 TrigB300.lay1 TrigB300.run1)
    (chunk_ok TrigB300.shape2 TrigB300.lay2 TrigB300.run2) (chunk_ok TrigB300.shape3 TrigB300.lay3 TrigB300.run3))
  (four TrigB300.cov0 TrigB300.cov1 TrigB300.cov2 TrigB300.cov3)
  (List.all_eq_true.mp TrigB300.sinAll) (List.all_eq_true.mp TrigB300.cosAll) hx lo hi

theorem bin301 : BinOk 121 := fun hx lo hi => small_bin (ex := 121) (Δ := TrigB301.Δ) (E := TrigB301.E)
  (ch := TrigB301.ch)
  (four (chunk_ok TrigB301.shape0 TrigB301.lay0 TrigB301.run0) (chunk_ok TrigB301.shape1 TrigB301.lay1 TrigB301.run1)
    (chunk_ok TrigB301.shape2 TrigB301.lay2 TrigB301.run2) (chunk_ok TrigB301.shape3 TrigB301.lay3 TrigB301.run3))
  (four TrigB301.cov0 TrigB301.cov1 TrigB301.cov2 TrigB301.cov3)
  (List.all_eq_true.mp TrigB301.sinAll) (List.all_eq_true.mp TrigB301.cosAll) hx lo hi

theorem bin302 : BinOk 122 := fun hx lo hi => small_bin (ex := 122) (Δ := TrigB302.Δ) (E := TrigB302.E)
  (ch := TrigB302.ch)
  (four (chunk_ok TrigB302.shape0 TrigB302.lay0 TrigB302.run0) (chunk_ok TrigB302.shape1 TrigB302.lay1 TrigB302.run1)
    (chunk_ok TrigB302.shape2 TrigB302.lay2 TrigB302.run2) (chunk_ok TrigB302.shape3 TrigB302.lay3 TrigB302.run3))
  (four TrigB302.cov0 TrigB302.cov1 TrigB302.cov2 TrigB302.cov3)
  (List.all_eq_true.mp TrigB302.sinAll) (List.all_eq_true.mp TrigB302.cosAll) hx lo hi

theorem bin303 : BinOk 123 := fun hx lo hi => small_bin (ex := 123) (Δ := TrigB303.Δ) (E := TrigB303.E)
  (ch := TrigB303.ch)
  (four (chunk_ok TrigB303.shape0 TrigB303.lay0 TrigB303.run0) (chunk_ok TrigB303.shape1 TrigB303.lay1 TrigB303.run1)
    (chunk_ok TrigB303.shape2 TrigB303.lay2 TrigB303.run2) (chunk_ok TrigB303.shape3 TrigB303.lay3 TrigB303.run3))
  (four TrigB303.cov0 TrigB303.cov1 TrigB303.cov2 TrigB303.cov3)
  (List.all_eq_true.mp TrigB303.sinAll) (List.all_eq_true.mp TrigB303.cosAll) hx lo hi

theorem bin304 : BinOk 124 := fun hx lo hi => small_bin (ex := 124) (Δ := TrigB304.Δ) (E := TrigB304.E)
  (ch := TrigB304.ch)
  (four (chunk_ok TrigB304.shape0 TrigB304.lay0 TrigB304.run0) (chunk_ok TrigB304.shape1 TrigB304.lay1 TrigB304.run1)
    (chunk_ok TrigB304.shape2 TrigB304.lay2 TrigB304.run2) (chunk_ok TrigB304.shape3 TrigB304.lay3 TrigB304.run3))
  (four TrigB304.cov0 TrigB304.cov1 TrigB304.cov2 TrigB304.cov3)
  (List.all_eq_true.mp TrigB304.sinAll) (List.all_eq_true.mp TrigB304.cosAll) hx lo hi

theorem bin305 : BinOk 125 := fun hx lo hi => small_bin (ex := 125) (Δ := TrigB305.Δ) (E := TrigB305.E)
  (ch := TrigB305.ch)
  (four (chunk_ok TrigB305.shape0 TrigB305.lay0 TrigB305.run0) (chunk_ok TrigB305.shape1 TrigB305.lay1 TrigB305.run1)
    (chunk_ok TrigB305.shape2 TrigB305.lay2 TrigB305.run2) (chunk_ok TrigB305.shape3 TrigB305.lay3 TrigB305.run3))
  (four TrigB305.cov0 TrigB305.cov1 TrigB305.cov2 TrigB305.cov3)
  (List.all_eq_true.mp TrigB305.sinAll) (List.all_eq_true.mp TrigB305.cosAll) hx lo hi

theorem bin306 : BinOk 126 := fun hx lo hi => small_bin (ex := 126) (Δ := TrigB306.Δ) (E := TrigB306.E)
  (ch := TrigB306.ch)
  (four (chunk_ok TrigB306.shape0 TrigB306.lay0 TrigB306.run0) (chunk_ok TrigB306.shape1 TrigB306.lay1 TrigB306.run1)
    (chunk_ok TrigB306.shape2 TrigB306.lay2 TrigB306.run2) (chunk_ok TrigB306.shape3 TrigB306.lay3 TrigB306.run3))
  (four TrigB306.cov0 TrigB306.cov1 TrigB306.cov2 TrigB306.cov3)
  (List.all_eq_true.mp TrigB306.sinAll) (List.all_eq_true.mp TrigB306.cosAll) hx lo hi

/-- **Every input of `2^-12 ≤ a < π/4`**, the words of the tables excepted. -/
theorem small_all {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb) :
    (a ∉ sinHard → Nearest (Real.sin (real a)) (sinMag a)) ∧
    (a ∉ cosHard → Nearest (Real.cos (real a)) (cosMag a)) := by
  obtain ⟨ex, hx⟩ : ∃ ex, a.toNat / 2^23 = ex := ⟨_, rfl⟩
  have : ex = 115 ∨ ex = 116 ∨ ex = 117 ∨ ex = 118 ∨ ex = 119 ∨ ex = 120 ∨ ex = 121 ∨ ex = 122 ∨
      ex = 123 ∨ ex = 124 ∨ ex = 125 ∨ ex = 126 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bin295 hx lo hi
  · exact bin296 hx lo hi
  · exact bin297 hx lo hi
  · exact bin298 hx lo hi
  · exact bin299 hx lo hi
  · exact bin300 hx lo hi
  · exact bin301 hx lo hi
  · exact bin302 hx lo hi
  · exact bin303 hx lo hi
  · exact bin304 hx lo hi
  · exact bin305 hx lo hi
  · exact bin306 hx lo hi

/-! ### The tables -/

theorem hard_entry {cos : Bool} {e : List W} (h : hardOk cos e = true) :
    Rounds (trig cos (real (at1 e 0#32))) (at1 e 1#32) := by
  unfold hardOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨lo, hi⟩, r⟩ := h
  rw [real_angle lo (by omega)]
  exact round_signed r

/-- A word of the sine table: the table value rounds `sin a`, and `-a` gives its negation. -/
theorem sin_hard {a : W} (m : a ∈ sinHard) : Rounds (Real.sin (real a)) (as_if_sinf_cr a) ∧
    as_if_sinf_cr (a ||| 0x80000000#32) = as_if_sinf_cr a ^^^ 0x80000000#32 := by
  unfold sinHard at m
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
  have ok := List.all_eq_true.mp sin_table e he
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨h, e1⟩, e2⟩ := ok
  have R := hard_entry h
  simp only [trig, Bool.false_eq_true, ↓reduceIte] at R
  rw [e1, e2]
  exact ⟨R, rfl⟩

theorem cos_hard {a : W} (m : a ∈ cosHard) : Rounds (Real.cos (real a)) (as_if_cosf_cr a) ∧
    as_if_cosf_cr (a ||| 0x80000000#32) = as_if_cosf_cr a := by
  unfold cosHard at m
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
  have ok := List.all_eq_true.mp cos_table e he
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨h, e1⟩, e2⟩ := ok
  have R := hard_entry h
  simp only [trig, ↓reduceIte] at R
  rw [e1, e2]
  exact ⟨R, rfl⟩

/-! ### Signs and tiny inputs -/

theorem rounds_flip {v : ℝ} {y : W} (R : Rounds v y) : Rounds (-v) (y ^^^ 0x80000000#32) := by
  have f := Sincos.flip_toNat y true
  rw [show Sincos.signWord true = 0x80000000#32 from rfl] at f
  have lt := y.isLt
  rcases R with ⟨p, N⟩ | ⟨n, s, N⟩
  · have top := N.1
    rw [decide_eq_false (by omega : ¬ 2^31 ≤ y.toNat)] at f
    simp only [Bool.xor_true, Bool.not_false, ↓reduceIte] at f
    right
    refine ⟨by linarith, by omega, ?_⟩
    rw [neg_neg, show (y ^^^ 0x80000000#32) &&& 0x7fffffff#32 = y from
      BitVec.eq_of_toNat_eq (by rw [mag_eq, f]; omega)]
    exact N
  · rw [decide_eq_true s] at f
    simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at f
    left
    refine ⟨by linarith, ?_⟩
    rwa [show y ^^^ 0x80000000#32 = y &&& 0x7fffffff#32 from
      BitVec.eq_of_toNat_eq (by rw [mag_eq, f]; omega)]

theorem xor_or {m : W} (hm : m.toNat < 2^31) (x : W) :
    m ^^^ (x &&& 0x80000000#32) = (x &&& 0x80000000#32) ||| m := by
  have s : x &&& 0x80000000#32 = Sincos.signWord (decide (2^31 ≤ x.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq]
    have := x.isLt
    by_cases h : 2^31 ≤ x.toNat
    · rw [decide_eq_true h]; show _ = 2^31; omega
    · rw [decide_eq_false h]; show _ = 0; omega
  rw [s, Sincos.or_sign hm]

theorem mag_or {x : W} (h : 2^31 ≤ x.toNat) : (x &&& 0x7fffffff#32) ||| 0x80000000#32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, BitVec.toNat_or, mag_eq, show (0x80000000#32).toNat = 2^31*1 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have := x.isLt
  omega

theorem real_zero' {x : W} (z : x.toNat % 2^31 = 0) : real x = 0 := by
  have c := (val_code x).1
  rw [z, show Grid.value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
  unfold real; rw [c]; simp

theorem tiny_abs {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    0 < |real x| ∧ |real x| < 1/2^12 := by
  have c := (val_code x).1
  have T : (0:ℝ) < 2^149 := by positivity
  have code : |real x| = ((val x).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
  have up : (val x).natAbs < 2^137 := by
    rw [c, show 2^137 = Grid.value F.n 0x39800000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have dn : 0 < (val x).natAbs := by
    rw [c]
    by_contra m
    have : x.toNat % 2^31 ≤ 0 := value_le.mp (by rw [show Grid.value F.n 0 = 0 by decide +kernel]; omega)
    omega
  refine ⟨?_, ?_⟩
  · rw [code]; have : (0:ℝ) < (val x).natAbs := by exact_mod_cast dn
    positivity
  · rw [code, div_lt_iff₀ T]
    have : ((val x).natAbs : ℝ) < ((2^137 : ℕ) : ℝ) := by exact_mod_cast up
    refine this.trans_le ?_
    norm_num

/-- `0 < |x| < 2^-12`: `sin x` rounds to `x`. -/
theorem sin_tiny {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    Rounds (Real.sin (real x)) x := by
  obtain ⟨x0, x1⟩ := tiny_abs n0 h
  refine Expm1.rounds_self (by omega) (by omega) ?_
  generalize real x = X at *
  have s := Real.sin_bound (x := X) (by linarith)
  have t : |Real.sin X - X| ≤ |Real.sin X - (X - X^3/6)| + |X^3/6| := by
    have := abs_sub_le (Real.sin X) (X - X^3/6) X
    rwa [show X - X^3/6 - X = -(X^3/6) by ring, abs_neg] at this
  have c : |X^3/6| = |X|^3/6 := by rw [abs_div, abs_pow]; norm_num
  have u2 : |X|^2 < 1/2^24 := by nlinarith
  have u4 : |X|^4 ≤ |X|^2 := by nlinarith
  have key : |X|^2/6 + |X|^4/100 < 1/2^25 := by linarith
  have e : |X|^5/100 + |X|^3/6 = |X| * (|X|^2/6 + |X|^4/100) := by ring
  calc |Real.sin X - X| ≤ |X|^5/100 + |X|^3/6 := by rw [← c]; linarith
    _ = |X| * (|X|^2/6 + |X|^4/100) := e
    _ < |X| * (1/2^25) := mul_lt_mul_of_pos_left key x0
    _ = |X|/2^25 := by ring

/-- `|x| < 2^-12`: `cos x` rounds to `1`. -/
theorem cos_tiny {x : W} (h : x.toNat % 2^31 < 0x39800000) : Rounds (Real.cos (real x)) 0x3f800000#32 := by
  have a : |real x| < 1/2^12 := by
    by_cases z : x.toNat % 2^31 = 0
    · rw [real_zero' z, abs_zero]; norm_num
    · exact (tiny_abs z h).2
  have one : real 0x3f800000#32 = 1 := by
    unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; norm_num
  refine Expm1.rounds_self (by decide) (by decide) ?_
  rw [one, abs_one]
  have c1 := Real.cos_le_one (real x)
  have c2 := one_sub_sq_div_two_le_cos (x := real x)
  have : real x ^ 2 < 1/2^24 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (real x)]
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-! ### The theorems -/

/-- **`as_if_sinf_cr` for `|x| < π/4`.** For every input whose magnitude is below the word `0x3f490fdb`
(the binary32 number above `π/4`), subnormals included, the result is the binary32 number nearest to
`sin x`, ties to even, with the sign of `sin x`. A zero gives itself, with its sign. -/
theorem sinf_small {x : W} (hx : x.toNat % 2^31 < 0x3f490fdb) :
    (real x = 0 ∧ as_if_sinf_cr x = x) ∨ Rounds (Real.sin (real x)) (as_if_sinf_cr x) := by
  by_cases z : x.toNat % 2^31 = 0
  · exact .inl ⟨real_zero' z, sin_of_tiny (by omega)⟩
  right
  by_cases tiny : x.toNat % 2^31 < 0x39800000
  · rw [sin_of_tiny tiny]; exact sin_tiny z tiny
  have ma := mag_eq x
  have lt := x.isLt
  by_cases hard : (x &&& 0x7fffffff#32) ∈ sinHard
  · obtain ⟨R, S⟩ := sin_hard hard
    by_cases s : x.toNat < 2^31
    · rw [← mag_self s]; exact R
    · have e : as_if_sinf_cr x = as_if_sinf_cr ((x &&& 0x7fffffff#32) ||| 0x80000000#32) := by
        rw [mag_or (by omega)]
      rw [e, S, real_flip (by omega), Real.sin_neg]
      exact rounds_flip R
  · rw [sin_main (by omega) (by omega) hard]
    have lo : 0x39800000 ≤ (x &&& 0x7fffffff#32).toNat := by omega
    have hi : (x &&& 0x7fffffff#32).toNat < 0x3f490fdb := by omega
    have N := (small_all lo hi).1 hard
    have pos := (small_pos lo hi).1
    rw [Hyp.mag_real] at N pos
    rw [xor_or (by have := N.1; omega)]
    exact Hyp.signed_rounds Real.sin_neg pos N

/-- **`as_if_cosf_cr` for `|x| < π/4`.** For every input whose magnitude is below the word `0x3f490fdb`,
zeros and subnormals included, the result is the binary32 number nearest to `cos x`, ties to even. -/
theorem cosf_small {x : W} (hx : x.toNat % 2^31 < 0x3f490fdb) :
    Rounds (Real.cos (real x)) (as_if_cosf_cr x) := by
  by_cases tiny : x.toNat % 2^31 < 0x39800000
  · rw [cos_of_tiny tiny]; exact cos_tiny tiny
  have ma := mag_eq x
  have lt := x.isLt
  have ca : Real.cos (real x) = Real.cos (real (x &&& 0x7fffffff#32)) := by
    rw [Hyp.mag_real, Real.cos_abs]
  rw [ca]
  by_cases hard : (x &&& 0x7fffffff#32) ∈ cosHard
  · obtain ⟨R, S⟩ := cos_hard hard
    by_cases s : x.toNat < 2^31
    · have e : as_if_cosf_cr x = as_if_cosf_cr (x &&& 0x7fffffff#32) := by rw [mag_self s]
      rw [e]; exact R
    · have e : as_if_cosf_cr x = as_if_cosf_cr ((x &&& 0x7fffffff#32) ||| 0x80000000#32) := by
        rw [mag_or (by omega)]
      rw [e, S]; exact R
  · rw [cos_main (by omega) (by omega) hard]
    have lo : 0x39800000 ≤ (x &&& 0x7fffffff#32).toNat := by omega
    have hi : (x &&& 0x7fffffff#32).toNat < 0x3f490fdb := by omega
    exact .inl ⟨(small_pos lo hi).2, (small_all lo hi).2 hard⟩

end AsIfReal.Trig
