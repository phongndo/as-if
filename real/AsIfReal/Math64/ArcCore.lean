import AsIf.Math64.Source.ArcCore
import AsIfReal.Math64.DdOps
import AsIfReal.Math64.DdRound
import AsIfReal.Math64.HyperSide
import AsIfReal.Math64.LogRound
import AsIfReal.Math64.SineSign

/-!
The parts that `asinh`, `acosh` and `atanh` share: `ln_twice_spec` for large numbers, `guess` for
the test of the approximation, `finish` for the test and the exact step together, and the results of
an odd function from those for positive numbers.
-/

namespace AsIfReal.Math64.ArcCore
open AsIf AsIf.Math64 AsIf.Float64 Real LogCore SineSign DdRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## Large numbers -/

theorem finite_top {u : W64} (u1 : u.toNat < 0x7ff0000000000000) : real64 u ≤ 2^1024 := by
  have l : u.toNat ≤ Format.binary64.last := by
    have : Format.binary64.last + 1 = 0x7ff0000000000000 := by decide +kernel
    omega
  have a := (point_le (f := .binary64) l).trans_lt (point_lt_cut _)
  rw [last_cut, ← real64_pos (by omega)] at a
  exact a.le.trans (sub_le_self _ (by positivity))

/-- **`asif_m64_ln_twice` is `ln (2x)`** for `x` from `2^40` on. -/
theorem ln_twice_spec {u : W64} (u1 : u.toNat < 0x7ff0000000000000) (big : 2^40 ≤ real64 u) :
    Approx (1/2^53) (1/2^75) (asif_m64_ln_twice u) (log (2*real64 u)) := by
  have u0 : 0 < u.toNat := by
    by_contra z
    rw [real64_pos (by omega), Nat.eq_zero_of_not_pos z, point_zero] at big
    norm_num at big
  have X0 : 0 < real64 u := lt_of_lt_of_le (by norm_num) big
  obtain ⟨t1, t2⟩ := log_two_bounds
  have pow (n : ℕ) : log (2^n) = n * log 2 := Real.log_pow 2 n
  have L1 : 27 ≤ log (real64 u) := by
    have := log_le_log (by norm_num) big
    rw [pow] at this
    push_cast at this
    linarith
  have L2 : log (real64 u) ≤ 2^10 := by
    have := log_le_log X0 (finite_top u1)
    rw [pow] at this
    push_cast at this
    linarith
  obtain ⟨fy, hlo, a, -⟩ := ln_correct u0 u1 (fun e => by rw [e] at big; norm_num at big)
  unfold asif_m64_ln_twice
  dsimp only
  generalize asif_m64_ln (asif_m64_normalize u) = y at *
  have hx : Approx (1/2^43) (1/2^76) y (log (real64 u)) := by
    constructor
    · refine ⟨fy, ?_⟩
      have := abs_add_le (real64 y.hi) (real64 y.lo)
      unfold realDD at hlo
      norm_num at *
      linarith [abs_nonneg (real64 y.hi)]
    · rw [abs_of_pos (by linarith : 0 < log (real64 u))]
      norm_num at *
      linarith
  obtain ⟨fh, vh⟩ := two_hi
  obtain ⟨fl, sum, small⟩ := two_lo
  have hy : Approx (1/2^43) (1/2^76) ⟨twoHi, twoLo⟩ (log 2) := by
    constructor
    · refine ⟨⟨fh, fl⟩, small.trans ?_⟩
      dsimp only
      rw [vh, abs_of_pos (by norm_num)]
      norm_num
    · rw [abs_of_pos (by linarith : 0 < log 2)]
      refine sum.trans ?_
      norm_num at *
      linarith
  have p : (0:ℝ) < 2^900 := by positivity
  have r : (2:ℝ)^10 ≤ 2^900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s := (hx.add hy (C := 1) (μ := 1/2^42) (E := 1/2^75)
    (by rw [abs_of_pos (by linarith)]; exact L2.trans r)
    (by rw [abs_of_pos (by linarith)]; exact le_trans (by linarith) r) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (far_same_sign (mul_nonneg (by linarith) (by linarith))) (by norm_num) (by norm_num)).norm
    (by norm_num) (by norm_num) (by
      rw [abs_of_pos (by linarith)]
      exact le_trans (by linarith : _ ≤ (2:ℝ)^10*2^1)
        (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rwa [add_comm (log (real64 u)), ← log_mul (by norm_num) X0.ne'] at s

/-! ## The test and the exact step -/

/-- The test with 64 bits holds for a relative error, and the one with 70 bits only for a smaller
one. -/
theorem guess {p : Sdd} {V : ℝ} {b : Bool} (h : Low (1/2^52) p)
    (r : |realDD p - V| ≤ 9/10/2^64 * V) (a : b = false → |realDD p - V| ≤ 9/10/2^70 * V)
    (lo : 1/2^899 ≤ V) (hi : V ≤ 1000) : Right V (asif_m64_dd_near p (cond b 64#32 70#32)) := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  have top : V ≤ 2^1000 := hi.trans (by
    calc (1000:ℝ) ≤ 2^10 := by norm_num
      _ ≤ 2^1000 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  cases b
  · refine DdRound.near_right (bits := 70#32) (κ := 1/2^52) ⟨h, ?_⟩ (by norm_num) ?_ (by decide)
      (by decide) lo top <;> rw [show (70#32).toNat = 70 from rfl]
    · rw [abs_of_pos V0]; exact a rfl
    · norm_num
  · refine DdRound.near_right (bits := 64#32) (κ := 1/2^52) ⟨h, ?_⟩ (by norm_num) ?_ (by decide)
      (by decide) lo top <;> rw [show (64#32).toNat = 64 from rfl]
    · rw [abs_of_pos V0]; exact r
    · norm_num

/-- `V` is the number where the function `kind` has the value `real64 u`, and that function grows.
Then `asif_m64_arc_near` ends with the rounding of `V`. -/
theorem arc_near_ends {kind : W} {u : W64} {r : Sguess} {V : ℝ} (u0 : 0 < u.toNat)
    (u1 : u.toNat < 0x7ff0000000000000) (h : Right V r) (s : r.sure = 0#32) (V1 : V ≤ 1000)
    (value : hyper kind V = real64 u) (mono : ∀ t, 0 < t → (real64 u < hyper kind t ↔ V < t)) :
    ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, asif_m64_arc_near fuel kind u r.c = some y := by
  obtain ⟨hc, lo, -⟩ := h.2 s
  obtain ⟨m1, e1, -, mid⟩ := DdRound.cut_point hc
  -- The midpoint is below 1024.
  have top : cut .binary64 r.c.toNat < 1024 := by
    have b := (real64_power (w := 0x4090000000000000#64) (b := 1033) rfl (by norm_num)
      (by norm_num)).2
    rw [real64_pos (by decide),
      show (2:ℝ)^(((1033:ℕ):ℤ) - 1023) = 1024 by norm_num] at b
    rw [← b]
    refine cut_lt_point ?_
    by_contra n
    have := point_le (f := .binary64) (not_lt.mp n)
    rw [b] at this
    linarith
  have below : 0 < cut .binary64 r.c.toNat := cut_pos _
  obtain ⟨n1, n2, e2, -⟩ := normalize_eq u0 u1
  have xv := normalize_real u0 u1
  unfold asif_m64_arc_near
  dsimp only
  have side := h.side (side := if cut .binary64 r.c.toNat < V then 1#32 else 0#32) s
  generalize asif_m64_mid r.c = y at *
  generalize asif_m64_normalize u = x at *
  generalize cut .binary64 r.c.toNat = C at *
  have e0 : y.e.toInt ≤ 0 := by
    by_contra n
    have a : (2:ℝ)^63 ≤ y.m.toNat := by exact_mod_cast m1
    have b : (1:ℝ) ≤ 2^y.e.toInt := one_le_zpow₀ (by norm_num) (by omega)
    have := mul_le_mul a b (by norm_num) (by positivity)
    rw [mid] at this
    norm_num at this
    linarith
  have shift : ((0#32 - y.e) &&& 0x7ff#32).toNat = (0#32 - y.e).toNat := by
    rw [BitVec.toNat_and, show (0x7ff#32).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    refine Nat.mod_eq_of_lt ?_
    rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
    rw [BitVec.toInt_eq_toNat_cond] at e0 e1
    have := y.e.isLt
    split_ifs at e0 e1 <;> omega
  have arg : (y.m.toNat:ℝ)/2^((0#32 - y.e) &&& 0x7ff#32).toNat = C := by
    rw [shift, dyadic_neg e0, mid]
  have zm : (x.m <<< 11).toNat = x.m.toNat * 2^11 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have ze : (BitVec.setWidth 32 x.e - 0x471#32).toInt = (x.e.toNat:ℤ) - 1137 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_setWidth,
      show (0x471#32).toNat = 1137 from rfl]
    split_ifs <;> omega
  have arg' : ((x.m <<< 11).toNat:ℝ) * 2^(BitVec.setWidth 32 x.e - 0x471#32).toInt = real64 u := by
    rw [xv, zm, ze, Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
      ← zpow_add₀ (by norm_num)]
    congr 2
    push_cast
    ring
  obtain ⟨n, hn⟩ := hyper_above_ends kind (m := y.m) (s := (0#32 - y.e) &&& 0x7ff#32)
    (zm := x.m <<< 11) (ze := BitVec.setWidth 32 x.e - 0x471#32) (by omega) (by rw [arg]; exact top)
    (by omega)
  have ne := hyper_ne kind (m := y.m) (s := (0#32 - y.e) &&& 0x7ff#32) (by omega) (x.m <<< 11)
    (BitVec.setWidth 32 x.e - 0x471#32)
  rw [arg, arg'] at ne hn
  have VC : V ≠ C := fun e => ne (by rw [← e, value])
  refine ⟨n, _, side VC rfl, fun fuel hf => ?_⟩
  rw [hn fuel hf]
  dsimp only
  by_cases c : V < C
  · rw [ite_eq_left ((mono C below).mpr c), ite_eq_right (not_lt.mpr c.le)]; rfl
  · rw [ite_eq_right (mt (mono C below).mp c),
      ite_eq_left (lt_of_le_of_ne (not_lt.mp c) VC.symm)]
    rfl

/-- **The test and the exact step** give the rounding of `V`. `g` puts the sign on the result. -/
theorem finish {kind : W} {u : W64} {r : Sguess} {V : ℝ} (g : W64 → W64) (u0 : 0 < u.toNat)
    (u1 : u.toNat < 0x7ff0000000000000) (h : Right V r) (V1 : V ≤ 1000)
    (value : hyper kind V = real64 u) (mono : ∀ t, 0 < t → (real64 u < hyper kind t ↔ V < t)) :
    ∃ n y, Nearest64 V y ∧ ∀ fuel ≥ n, (cond (r.sure != 0#32) (some (g r.c))
      (match asif_m64_arc_near fuel kind u r.c with
        | none => none
        | some c => some (g c))) = some (g y) := by
  cases s : r.sure != 0#32
  · obtain ⟨n, y, near, e⟩ := arc_near_ends u0 u1 h (by simpa using s) V1 value mono
    exact ⟨n, y, near, fun fuel hf => by rw [e fuel hf]; rfl⟩
  · exact ⟨0, r.c, h.1 (by simpa using s), fun _ _ => rfl⟩

/-! ## Odd functions -/

theorem sign_part (x : W64) : x ^^^ dabs x = cond (isNeg x) 0x8000000000000000#64 0#64 := by
  rw [← sign_word]
  unfold dabs
  have (m : W64) : x ^^^ (x &&& m) = x &&& ~~~m := by
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases x[i] <;> cases m[i] <;> rfl
  exact this _

theorem whole (x : W64) : (x ^^^ dabs x) ||| dabs x = x := by
  unfold dabs
  generalize 0x7fffffffffffffff#64 = m
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases m[i] <;> rfl

variable {F : ℝ → ℝ} {x y : W64}

/-- The rounding for the magnitude and the sign of the argument give the rounding. -/
theorem odd_rounds (odd : ∀ t, F (-t) = -F t) (pos : 0 < F |real64 x|)
    (h : Nearest64 (F |real64 x|) y) : Rounds64 (F (real64 x)) ((x ^^^ dabs x) ||| y) := by
  have s := signed pos h (isNeg x)
  rw [sign_part]
  convert s using 1
  conv_lhs => rw [real_sign x]
  cases isNeg x
  · rfl
  · exact odd _

/-- A function that changes the number by less than half a unit in the last place. The gap before a
number may be half of the gap after it. -/
theorem keep (odd : ∀ t, F (-t) = -F t) (fx : finite x) (nz : real64 x ≠ 0)
    (h : |real64 x| * (1 - 9/10/2^54) ≤ F |real64 x| ∧
      F |real64 x| ≤ |real64 x| * (1 + 9/10/2^54)) :
    Rounds64 (F (real64 x)) x := by
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  obtain ⟨m0, m1⟩ := magnitude_range fx nz
  obtain ⟨c, -, -⟩ := real64_code x
  have pos : 0 < F |real64 x| := lt_of_lt_of_le (mul_pos X0 (by norm_num)) h.1
  have near : Nearest64 (F |real64 x|) (dabs x) := by
    unfold Nearest64
    rw [dabs_toNat]
    obtain ⟨i, hi⟩ : ∃ i, x.toNat % 2^63 = i + 1 := ⟨x.toNat % 2^63 - 1, by omega⟩
    rw [hi] at c m1 ⊢
    have fin : i + 1 < Format.binary64.inf := m1.trans_eq (by decide +kernel)
    have g := half_gap (f := .binary64) (2*i+1)
    have g' := half_gap (f := .binary64) (2*(i+1))
    rw [half_odd, show 2*i+1+1 = 2*(i+1) by ring, half_even,
      show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow, Nat.cast_ofNat] at g
    rw [half_even, half_odd, show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow,
      Nat.cast_ofNat] at g'
    have l := point_lt_cut (f := .binary64) i
    have l' := cut_lt_point (f := .binary64) (Nat.lt_succ_self (i+1))
    rw [c] at h X0 ⊢
    rcases le_total (F (point .binary64 (i+1))) (point .binary64 (i+1)) with le | le
    · have below : cut .binary64 i < F (point .binary64 (i+1)) := by
        generalize F (point .binary64 (i+1)) = V at *
        generalize cut .binary64 i = C at *
        generalize point .binary64 (i+1) = P at *
        norm_num at g h ⊢
        linarith
      exact (nearest_of_side (by omega) (l.trans below).le le).1 below
    · have above : F (point .binary64 (i+1)) < cut .binary64 (i+1) := by
        generalize F (point .binary64 (i+1)) = V at *
        generalize cut .binary64 (i+1) = C at *
        generalize point .binary64 (i+1) = P at *
        norm_num at g' h ⊢
        linarith
      exact (nearest_of_side fin le (above.trans l').le).2.1 above
  have r := odd_rounds odd pos near
  rwa [whole] at r

/-- A zero is one of the two words without any other bit. -/
theorem zero_code (h : real64 x = 0) : x.toNat % 2^63 = 0 := by
  by_contra n
  have s := real64_sign (Nat.pos_of_ne_zero n)
  rcases Nat.lt_or_ge x.toNat (2^63) with l | l
  · exact (s.1 l).ne' h
  · exact (s.2 l).ne h

/-- A comparison of words without a sign is one of numbers. -/
theorem test_word {v w : W64} (hv : v.toNat < 2^63) (hw : w.toNat < 2^63) :
    BitVec.ult v w = true ↔ real64 v < real64 w := by
  rw [real64_pos hv, real64_pos hw, BitVec.ult_iff_lt, BitVec.lt_def]
  constructor
  · exact fun h => point_lt h
  · intro h
    by_contra n
    exact absurd (point_le (f := .binary64) (not_lt.mp n)) (not_le.mpr h)

theorem test_power {b : ℕ} {w : W64} (t : w.toNat = b*2^52) (h1 : 1 ≤ b) (h2 : b ≤ 2046) {v : W64}
    (hv : v.toNat < 2^63) : BitVec.ult v w = true ↔ real64 v < 2^((b:ℤ) - 1023) := by
  rw [← (real64_power t h1 h2).2]
  exact test_word hv (by omega)

end AsIfReal.Math64.ArcCore
