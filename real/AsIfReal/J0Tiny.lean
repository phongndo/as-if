import AsIfReal.BesselJDeep
import AsIf.MathCore.J0Tiny

/-!
The check `hardT` of `AsIf/MathCore/J0Tiny.lean` is sound: it is `hardR` with `64 ≤ n` in place of `90 ≤ n`. The proofs are those of
`cell_same`, `cell_pos`, `sameR_sound` (`BesselJSame.lean`) and `hard_rounds` (`BesselJDeep.lean`); only the lower bound changes. In the case
of a tiny midpoint, `cut i*2^(149+k) ≤ 2^86 < 2^88 ≤ 2^(n+24)` still holds.
-/

namespace AsIfReal.J0
open Real AsIf AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselJ.Run Softsign AsIfReal.Erf AsIfReal.BesselI
open AsIfReal.BesselJ (same_cuts exactF_near exact_lift ExactOk sgn lin amps arg inp)
open AsIf.J0 (sameT hardT)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- `cell_same` with `64 ≤ n`. -/
theorem cellT_same {S Y : ℝ} {k n q : ℕ} (hn : 64 ≤ n) (hk : k ≤ 63) (s0 : 2^(n+24) ≤ S) (s1 : S ≤ 2^(n+25)) (y0 : 2^(n+24) ≤ Y)
    (y1 : Y ≤ 2^(n+25)) (sl : (2*q-1)*2^n < S) (su : S < (2*q+1)*2^n) (yl : (2*q-1)*2^n < Y) (yu : Y < (2*q+1)*2^n) {w : BitVec 32}
    (N : Nearest (S/2^149/2^k) w) : Nearest (Y/2^149/2^k) w := by
  have P : (0:ℝ) < 2^(149+k) := by positivity
  rw [div_div, ← pow_add] at N ⊢
  refine same_cuts N fun i => ?_
  rw [lt_div_iff₀ P, lt_div_iff₀ P, div_lt_iff₀ P, div_lt_iff₀ P]
  have G : (0:ℝ) < 2^n := by positivity
  rw [pow_add] at s0 s1 y0 y1
  rcases Stirling.cut_form i with ⟨z, j, z0, z1, o, e⟩ | h
  · have c : cut i*2^(149+k) = z*2^(j+(149+k:ℕ)) := by rw [e, zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
    rw [c]
    have z0' : (2:ℝ)^24 + 1 ≤ z := by exact_mod_cast z0
    have z1' : (z:ℝ) + 1 ≤ 2^25 := by exact_mod_cast z1
    generalize j+((149+k:ℕ):ℤ) = J at *
    have g0 : (0:ℝ) < 2^J := by positivity
    rcases lt_trichotomy J n with c | c | c
    · left
      have g : 2*(2:ℝ)^J ≤ 2^n := by
        have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show J + 1 ≤ (n:ℤ) by omega)
        rw [zpow_add_one₀ two_ne_zero, zpow_natCast] at this; linarith
      have m : (z:ℝ)*2^J ≤ (2^25-1)*(2^n/2) := mul_le_mul (by linarith) (by linarith) g0.le (by norm_num)
      constructor <;> linarith
    · rw [c, zpow_natCast]
      rcases Nat.lt_or_ge z (2*q) with h | h
      · left
        have : (z:ℝ) ≤ 2*q-1 := by have : (z:ℝ) + 1 ≤ 2*q := by exact_mod_cast h
                                   linarith
        have := mul_le_mul_of_nonneg_right this G.le
        constructor <;> linarith
      · right
        have : (2*q+1:ℝ) ≤ z := by exact_mod_cast (show 2*q+1 ≤ z by omega)
        have := mul_le_mul_of_nonneg_right this G.le
        constructor <;> linarith
    · right
      have g : 2*(2:ℝ)^n ≤ 2^J := by
        have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (n:ℤ) + 1 ≤ J by omega)
        rw [zpow_add_one₀ two_ne_zero, zpow_natCast] at this; linarith
      have m : (2^24+1)*(2*(2:ℝ)^n) ≤ z*2^J := mul_le_mul z0' g (by positivity) (by positivity)
      constructor <;> linarith
  · left
    have t : cut i*2^(149+k) ≤ 2^86 := by
      calc cut i*2^(149+k) ≤ (1/2^126)*2^212 := by
            refine mul_le_mul (h.trans ?_) (pow_le_pow_right₀ (by norm_num) (by omega)) P.le (by positivity)
            gcongr; norm_num
        _ = _ := by norm_num
    have g : (2:ℝ)^64 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
    constructor <;> norm_num at * <;> linarith

/-- `cell_pos` with `64 ≤ n`. -/
theorem cellT_pos {v b n q k : ℕ} (n1 : 64 ≤ n) (hk : k ≤ 63) (c1 : (2*q-1)*2^n < v) (c2 : v < (2*q+1)*2^n) (c3 : (2*q-1)*2^n < (b-2^34)*2^49)
    (c4 : (b+2^34)*2^49 < (2*q+1)*2^n) (c5 : 2^(n+24) ≤ v) (c6 : 2^(n+24) ≤ (b-2^34)*2^49) (c7 : v ≤ 2^(n+25)) (c8 : (b+2^34)*2^49 ≤ 2^(n+25))
    {y : ℝ} (hy : |y - b/2^100| ≤ 1/2^66) : 0 < y ∧ ∀ {w : BitVec 32}, Nearest ((v:ℝ)/2^149/2^k) w → Nearest (y/2^k) w := by
  have G : 0 < 2^n := Nat.two_pow_pos n
  have q1 : 1 ≤ q := by
    by_contra h
    have q0 : q = 0 := by omega
    subst q0
    rw [pow_add] at c5
    omega
  have b1 : 2^34 ≤ b := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul] at c6
    exact absurd c6 (by have := Nat.two_pow_pos (n+24); omega)
  have cq : ((2*q-1 : ℕ) : ℝ) = 2*q-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cb : ((b-2^34 : ℕ) : ℝ) = b-2^34 := by rw [Nat.cast_sub b1]; push_cast; ring
  have c1 := (Nat.cast_lt (α := ℝ)).mpr c1
  have c2 := (Nat.cast_lt (α := ℝ)).mpr c2
  have c3 := (Nat.cast_lt (α := ℝ)).mpr c3
  have c4 := (Nat.cast_lt (α := ℝ)).mpr c4
  have c5 := (Nat.cast_le (α := ℝ)).mpr c5
  have c6 := (Nat.cast_le (α := ℝ)).mpr c6
  have c7 := (Nat.cast_le (α := ℝ)).mpr c7
  have c8 := (Nat.cast_le (α := ℝ)).mpr c8
  rw [Nat.cast_mul, cq] at c1 c3
  rw [Nat.cast_mul, cb] at c3 c6
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at c1 c2 c3 c4 c5 c6 c7 c8
  have Y : |y*2^149 - b*2^49| ≤ 2^34*2^49 := by
    rw [show y*2^149 - b*2^49 = (y - b/2^100)*2^149 by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^149)]
    calc _ ≤ (1:ℝ)/2^66*2^149 := by gcongr
      _ = _ := by norm_num
  obtain ⟨y1, y2⟩ := abs_le.mp Y
  have y1 : ((b:ℝ)-2^34)*2^49 ≤ y*2^149 := by linarith
  have y2 : y*2^149 ≤ ((b:ℝ)+2^34)*2^49 := by linarith
  have pos : 0 < y*2^149 := lt_of_lt_of_le (by positivity) (c6.trans y1)
  refine ⟨pos_of_mul_pos_left pos (by positivity), fun N => ?_⟩
  have r := cellT_same (Y := y*2^149) n1 hk c5 c7 (c6.trans y1) (y2.trans c8) c1 c2 (c3.trans_le y1) (y2.trans_lt c4) N
  rwa [mul_div_cancel_right₀ _ (by positivity)] at r

/-- `sameR_sound` for `sameT`. -/
theorem sameT_sound {z a : ℤ} (h : sameT z a = true) : 2^88 ≤ z.natAbs ∧ z.natAbs ≤ 2^175 ∧
    ∀ {y : ℝ} {k : ℕ} {w : BitVec 32}, k ≤ 63 → |y - a/2^100| ≤ 1/2^66 → Rounds ((z:ℝ)/2^149/2^k) w → Rounds (y/2^k) w := by
  unfold sameT at h
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨sg, ⟨n1, n2⟩, ⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := h
  generalize Nat.sub (length z.natAbs) 24 = n at *
  generalize Nat.div (Nat.add (Nat.div z.natAbs (Nat.pow 2 n)) 1) 2 = q at *
  have lo : 2^88 ≤ z.natAbs := (Nat.pow_le_pow_right (by norm_num) (by omega : 88 ≤ n+24)).trans c5
  refine ⟨lo, c7.trans (Nat.pow_le_pow_right (by norm_num) (by omega : n+25 ≤ 175)), fun {y k w} hk hy N => ?_⟩
  have P : (0:ℝ) < 2^149 := by positivity
  have K : (0:ℝ) < 2^k := by positivity
  have z0 : z ≠ 0 := by rintro rfl; simp at lo
  have ca (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x:ℝ)| := (abs_int x).symm
  rcases lt_or_gt_of_ne z0 with s | s
  · have a0 : a ≤ 0 := by
      by_contra c
      have := mul_neg_of_neg_of_pos s (not_le.mp c)
      omega
    have zr : (z:ℝ) < 0 := by exact_mod_cast s
    have ar : (a:ℝ) ≤ 0 := by exact_mod_cast a0
    obtain ⟨p, f⟩ := cellT_pos n1 hk c1 c2 c3 c4 c5 c6 c7 c8 (y := -y) (by
      rw [ca, abs_of_nonpos ar, neg_div, neg_sub_neg, abs_sub_comm]; exact hy)
    rcases N with N | N
    · exact absurd N.1 (not_lt.mpr (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos zr P) K).le)
    · refine .inr ⟨div_neg_of_neg_of_pos (by linarith) K, N.2.1, ?_⟩
      rw [← neg_div]
      refine f ?_
      rw [ca, abs_of_neg zr, neg_div, neg_div]
      exact N.2.2
  · have a0 : 0 ≤ a := by
      by_contra c
      have := mul_neg_of_pos_of_neg s (not_le.mp c)
      omega
    have zr : (0:ℝ) < z := by exact_mod_cast s
    have ar : (0:ℝ) ≤ a := by exact_mod_cast a0
    obtain ⟨p, f⟩ := cellT_pos n1 hk c1 c2 c3 c4 c5 c6 c7 c8 (y := y) (by rw [ca, abs_of_nonneg ar]; exact hy)
    rcases N with N | N
    · refine .inl ⟨by positivity, f ?_⟩
      rw [ca, abs_of_pos zr]
      exact N.2
    · exact absurd N.1 (not_lt.mpr (by positivity))

/-- `hard_rounds` for `hardT`: an input from 8 on with its result `w`. -/
theorem hardT_rounds {second shift : Bool} {X : Exact} {pA qA pB qB : List ℤ} (ok : ExactOk X pA qA pB qB) {f : ℝ → ℝ}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {e M : ℕ} {w : BitVec 32} (he : e ≤ 124) (h0 : 2^23 ≤ M) (h1 : M < 2^24) (h : hardT second shift X e M w = true) : Rounds (f (arg e M)) w := by
  simp only [hardT, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, forceInt_eq] at h
  obtain ⟨fw, h⟩ := h
  obtain ⟨A, hA, h⟩ := exactF_near ok he h0 h1 h
  obtain ⟨z0, -, same⟩ := sameT_sound h
  obtain ⟨k, k63, hk, key⟩ := exact_lift hf he h0 h1 hA
  have kk : (halfExpo (BitVec.ofNat 32 ((e+129)*2^23 + M))).toNat = k := by
    change (halfExpo (inp e M)).toNat = k
    rw [hk, BitVec.toNat_ofNat]; omega
  rw [kk] at same z0
  have w0 : val w ≠ 0 := by rintro c; rw [c] at z0; simp at z0
  have r := same k63 key (w := w) (by
    push_cast
    rw [show (val w:ℝ)*2^k/2^149/2^k = real w by unfold real; field_simp]
    exact AsIfReal.Log.rounds_exact fw w0)
  rwa [mul_div_cancel_right₀ _ (by positivity)] at r

end AsIfReal.J0
