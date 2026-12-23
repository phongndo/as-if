import AsIf.MathCore.TanfHard
import AsIfReal.TanfMain

/-!
The inputs that a sweep leaves, and the table.
-/

namespace AsIfReal.Tanf
open Real AsIf AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Tanf AsIf.Trig AsIf.BesselJ.Run Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- The tangent next to the angle `φ`. -/
theorem tan_exact {t X : ℕ} {x : ℝ} (hx : x = (X:ℝ)*(2^t/2^35)) (neg : Bool) {φ : ℕ} {K : ℤ} (hK : |(K:ℝ)| ≤ 2^129)
    (hφ : (φ:ℤ) = cond neg (-(X:ℤ)) X*2^(296+t) - K*(2*P)) {fl : Bool} {f : ℕ → Bool} (ok : tanG ⟨fl, 0, 0, 0, 0, 145⟩ φ f = true) :
    ∃ T : ℕ, f T = true ∧ 0 < cond neg (-tan x) (tan x) ∧ |(T:ℝ)/2^110 - cond neg (-tan x) (tan x)| ≤ cond neg (-tan x) (tan x)/2^59 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ((cond neg (-(X:ℤ)) X : ℤ):ℝ)*(2^t/2^35) - K*π := ⟨_, rfl⟩
  have ty : cond neg (-tan x) (tan x) = tan y := by
    rw [hy, tan_sub_int_mul_pi, hx]
    cases neg
    · simp only [Bool.cond_false]; push_cast; rfl
    · simp only [Bool.cond_true]; push_cast; rw [neg_mul, tan_neg]
  have an : ∀ f, |ang f φ - y| ≤ 1/2^190 := fun f => by rw [hφ, hy]; exact ang_near f hK
  have side : 2^300 ≤ φ ∧ φ + 2^300 ≤ P := by
    unfold tanG at ok
    rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
    obtain ⟨⟨lo, hi⟩, -⟩ := ok
    have big : 2^333/5 + 2^300 < P := by decide +kernel
    cases fl
    · change 2^300 ≤ φ at lo; change φ ≤ 2^333/5 at hi; omega
    · change 2^300 ≤ P - φ at lo; change P - φ ≤ 2^333/5 at hi; omega
  have a := abs_le.mp (an false)
  have af : ang false φ = (φ:ℝ)/2^331 := by unfold ang; rw [Bool.cond_false]; push_cast; rfl
  rw [af] at a
  have hp := abs_le.mp half_pi
  have s0 : (2:ℝ)^300 ≤ φ := by exact_mod_cast side.1
  have s1 : (φ:ℝ) + 2^300 ≤ P := by exact_mod_cast side.2
  have s0' : (1:ℝ)/2^31 ≤ φ/2^331 := by rw [le_div_iff₀ (by positivity)]; linarith
  have s1' : (φ:ℝ)/2^331 ≤ P/2^331 - 1/2^31 := by
    have : ((φ:ℝ) + 2^300)/2^331 ≤ P/2^331 := by gcongr
    linarith
  have y0 : 1/2^32 ≤ y := by linarith
  have y1 : y ≤ π/2 - 1/2^32 := by linarith
  have ok' : tanG ⟨fl, 0, 0, 0, 0, 145⟩ (φ:ℤ).toNat f = true := ok
  obtain ⟨T, hT, -, -, p0, near⟩ := tanG_spec ok'
  change |(T:ℝ)/2^110 - tan (ang fl φ)| ≤ tan (ang fl φ)/2^60 at near
  have sh := abs_le.mp (tan_shift (by linarith) y1 (an fl))
  have near := abs_le.mp near
  have big : 1/2^32 ≤ tan y := y0.trans (le_tan (by linarith) (by linarith))
  refine ⟨T, hT, ?_, ?_⟩
  · rw [ty]; linarith
  · rw [ty, abs_le]; constructor <;> linarith

theorem pick {φ : ℕ} {f : ℕ → Bool} (ok : cond (Nat.blt P (Nat.mul 2 φ)) (tanG ⟨true, 0, 0, 0, 0, 145⟩ φ f) (tanG ⟨false, 0, 0, 0, 0, 145⟩ φ f) = true) :
    ∃ fl, tanG ⟨fl, 0, 0, 0, 0, 145⟩ φ f = true := by
  cases h : Nat.blt P (Nat.mul 2 φ) with
  | false => rw [h] at ok; exact ⟨false, ok⟩
  | true => rw [h] at ok; exact ⟨true, ok⟩

theorem exact_cases {t X : ℕ} {k : Bool → ℕ → Bool} (ok : exactR t X k = true) :
    (P < X*2^(296+t) % (2*P) ∧ ∃ fl, tanG ⟨fl, 0, 0, 0, 0, 145⟩ (2*P - X*2^(296+t) % (2*P)) (k true) = true) ∨
    (¬ P < X*2^(296+t) % (2*P) ∧ ∃ fl, tanG ⟨fl, 0, 0, 0, 0, 145⟩ (X*2^(296+t) % (2*P)) (k false) = true) := by
  unfold exactR at ok
  rw [forceNat_eq] at ok
  cases h : Nat.blt P (Nat.mod (Nat.mul X (Nat.pow 2 (Nat.add 296 t))) (Nat.mul 2 P)) with
  | true => rw [h, Bool.cond_true, forceNat_eq] at ok; exact .inl ⟨Nat.blt_eq.mp h, pick ok⟩
  | false => rw [h, Bool.cond_false] at ok; exact .inr ⟨fun c => Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr c)), pick ok⟩

theorem exact_spec {t X : ℕ} {x : ℝ} (hx : x = (X:ℝ)*(2^t/2^35)) (ht : t < 140) (hX : X < 2^24) {k : Bool → ℕ → Bool} (ok : exactR t X k = true) :
    ∃ (neg : Bool) (T : ℕ), k neg T = true ∧ 0 < cond neg (-tan x) (tan x) ∧ |(T:ℝ)/2^110 - cond neg (-tan x) (tan x)| ≤ cond neg (-tan x) (tan x)/2^59 := by
  have ok := exact_cases ok
  have P0 : 0 < 2*P := by decide +kernel
  obtain ⟨A, hA⟩ : ∃ A, A = X*2^(296+t) := ⟨_, rfl⟩
  rw [← hA] at ok
  have dm := Nat.div_add_mod A (2*P)
  have lt := Nat.mod_lt A P0
  have Kb : A/(2*P) + 1 ≤ 2^129 := by
    have a1 : A ≤ 2^24*2^435 := by
      rw [hA]; exact Nat.mul_le_mul hX.le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.succ_le_succ (Nat.div_le_div_right a1)).trans (by decide +kernel)
  generalize A/(2*P) = K at *
  generalize A%(2*P) = F at *
  have Kr : (K:ℝ) + 1 ≤ 2^129 := by exact_mod_cast Kb
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have dmZ : (2*(P:ℤ))*K + F = X*2^(296+t) := by rw [hA] at dm; exact_mod_cast dm
  rcases ok with ⟨-, fl, ok⟩ | ⟨-, fl, ok⟩
  · have hφ : ((2*P - F : ℕ):ℤ) = cond true (-(X:ℤ)) X*2^(296+t) - ((-((K:ℤ)+1) : ℤ))*(2*P) := by
      rw [Bool.cond_true, Nat.cast_sub lt.le, neg_mul, ← dmZ]; push_cast; ring
    have hK : |((-((K:ℤ)+1) : ℤ):ℝ)| ≤ 2^129 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by linarith)]; exact Kr
    obtain ⟨T, h⟩ := tan_exact hx true hK hφ ok
    exact ⟨true, T, h⟩
  · have hφ : (F:ℤ) = cond false (-(X:ℤ)) X*2^(296+t) - (K:ℤ)*(2*P) := by
      rw [Bool.cond_false, ← dmZ]; ring
    have hK : |((K:ℤ):ℝ)| ≤ 2^129 := by push_cast; rw [abs_of_nonneg K0]; linarith
    obtain ⟨T, h⟩ := tan_exact hx false hK hφ ok
    exact ⟨false, T, h⟩

/-- The word with the value `p` is the rounded value of all numbers near `T`. -/
theorem cell_rounds {neg : Bool} {T : ℕ} {p : ℤ} {y : W} {v : ℝ} (ok : cellR neg T p = true) (hy : val y = p) (v0 : 0 < cond neg (-v) v)
    (near : |(T:ℝ)/2^110 - cond neg (-v) v| ≤ cond neg (-v) v/2^59) : Rounds v y := by
  obtain ⟨sign, c, c0, c1, hc, l, u⟩ := cellR_spec ok
  have vc := val_code y
  rw [hy, ← hc] at vc
  have code : c = y.toNat % 2^31 := value_inj vc.1
  obtain ⟨V, hV⟩ : ∃ V, V = cond neg (-v) v := ⟨_, rfl⟩
  rw [← hV] at near v0
  have near := abs_le.mp near
  have r := (floor_two (T*2^40) 58).2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at r
  generalize T*2^40/2^58 = R at l u r
  have l' : (mid (c-1):ℝ) + ((R:ℝ) + 1) < T*2^40 := by exact_mod_cast l
  have u' : (T:ℝ)*2^40 + ((R:ℝ) + 1) < mid c := by exact_mod_cast u
  have lo : cut (c-1) < V := by
    unfold cut; rw [div_lt_iff₀ (by positivity)]; linarith
  have hi : V < cut c := by
    unfold cut; rw [lt_div_iff₀ (by positivity)]; linarith
  have N : ∀ z : W, z.toNat = c → Nearest V z := by
    intro z hz
    refine ⟨by omega, fun i _ => ?_⟩
    have mono : ∀ {i j : ℕ}, i ≤ j → cut i ≤ cut j := by
      intro i j h; unfold cut
      have : (mid i:ℝ) ≤ mid j := by exact_mod_cast mid_mono h
      gcongr
    rw [hz]
    constructor
    · intro h; exact .inl (lt_of_le_of_lt (mono (by omega)) lo)
    · intro h
      by_contra n
      have := mono (show c ≤ i by omega)
      rcases h with h | h <;> linarith [h]
  have b := y.isLt
  cases neg with
  | false =>
    rw [Bool.cond_false] at sign hV
    have : y.toNat < 2^31 := by by_contra h; have := vc.2.2 (by omega); omega
    left; rw [← hV]
    exact ⟨v0, N y (by omega)⟩
  | true =>
    rw [Bool.cond_true] at sign hV
    have top : 2^31 ≤ y.toNat := by by_contra h; have := vc.2.1 (by omega); omega
    right; rw [← hV]
    refine ⟨by linarith, top, N _ ?_⟩
    rw [code]; exact mag_eq y

theorem codeOf_eq (t X : ℕ) : codeOf t X = (115+t)*2^23 + X - 2^23 := rfl

theorem hardOk_eq (a y : ℕ) : hardOk a y = exactR (a/2^23 - 115) (a%2^23 + 2^23) (fun neg T => wordK (BitVec.ofNat 32 y) fun p _ => cellR neg T p) := rfl

/-- An input on which the code runs. -/
theorem run_rounds {x : W} {t : ℕ} (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t) (ok : runOk t (2^23 + x.toNat%2^23) = true) :
    Rounds (tan (real x)) (tanBody x) := by
  unfold runOk at ok
  have e : BitVec.ofNat 32 (codeOf t (2^23 + x.toNat%2^23)) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, codeOf_eq]
    omega
  rw [e] at ok
  obtain ⟨neg, T, h, v0, near⟩ := exact_spec (input_real ht hi) (by omega) (by omega) ok
  obtain ⟨p, hp, c⟩ := runR_sound h
  exact cell_rounds c hp.eq v0 near

/-- An entry of the table. -/
theorem hard_rounds {x y : W} (lo : 0x39800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (ok : hardOk x.toNat y.toNat = true) : Rounds (tan (real x)) y := by
  rw [hardOk_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok
  obtain ⟨t, ht⟩ : ∃ t, t = x.toNat/2^23 - 115 := ⟨_, rfl⟩
  rw [← ht, add_comm (x.toNat%2^23)] at ok
  obtain ⟨neg, T, h, v0, near⟩ := exact_spec (input_real (t := t) (by omega) hi) (by omega) (by omega) ok
  obtain ⟨_, hy, c⟩ := wordK_sound h
  exact cell_rounds c hy.eq v0 near

/-- **All inputs of a binade.** -/
theorem binade_rounds {t : ℕ} {skip : List ℕ} (S : Swept t skip) (run : skipOk keys t skip = true) {x : W} (lo : 0x39800000 ≤ x.toNat)
    (hi : x.toNat < 0x7f800000) (ht : x.toNat/2^23 = 115+t) : Rounds (tan (real x)) (tanMag x) := by
  by_cases h : ∃ i < 30, x = keyOf i
  · obtain ⟨i, i30, rfl⟩ := h
    have a := List.all_eq_true.mp hits i (List.mem_range.mpr i30)
    rw [Bool.and_eq_true, beq_iff_eq] at a
    unfold tanMag
    rw [a.2]
    exact hard_rounds lo hi (List.all_eq_true.mp hards i (List.mem_range.mpr i30))
  · have h' : ∀ i < 30, x ≠ keyOf i := fun i hi e => h ⟨i, hi, e⟩
    rw [miss h']
    by_cases m : 2^23 + x.toNat%2^23 ∈ skip
    · have r := List.all_eq_true.mp run _ m
      rw [Bool.or_eq_true] at r
      rcases r with r | r
      · exfalso
        rw [← keys_words] at r
        obtain ⟨n, hn, e⟩ := List.any_eq_true.mp r
        obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hn
        refine h' i (List.mem_range.mp hi') (BitVec.eq_of_toNat_eq ?_)
        rw [Nat.beq_eq] at e
        rw [e, codeOf_eq]
        omega
      · exact run_rounds hi ht r
    · exact swept_rounds S lo hi ht m

end AsIfReal.Tanf
