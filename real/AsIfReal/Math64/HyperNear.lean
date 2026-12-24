import AsIf.Math64.Source.HyperNear
import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Math64.DdRound
import AsIfReal.Math64.Expm1Core
import AsIfReal.Math64.HyperSide
import AsIfReal.Math64.IrrationalHyper
import AsIfReal.Math64.SineSign

/-!
**The last step of `expm1`, `sinh`, `cosh` and `tanh`**: `asif_m64_hyper_near` picks the nearest of
two neighbors (`near_ends`, `finish`), and `asif_m64_exp_far` rounds a large result that is close to
`e^x` or `e^x/2` (`far_right`).
-/

namespace AsIfReal.Math64.HyperNear
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound Expm1Core

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- A normal number below 1024 as an integer over a power of two. -/
theorem split {u : W64} (lo : 2^52 ≤ u.toNat) (hi : u.toNat < 1033*2^52) :
    2^52 ≤ ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat ∧
      (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat : ℝ) /
        (2:ℝ)^(0x433#32 - BitVec.setWidth 32 (u >>> 52)).toNat = real64 u := by
  have m : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      2^52 + u.toNat % 2^52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)), Nat.mul_one]
  have s : (0x433#32 - BitVec.setWidth 32 (u >>> 52)).toNat = 1075 - u.toNat/2^52 := by
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (0x433#32).toNat = 1075 from rfl]
    omega
  refine ⟨by rw [m]; exact Nat.le_add_right _ _, ?_⟩
  rw [m, s, real64_pos (by omega), PowerRound.point_normal (by omega) (by omega),
    show (((u.toNat/2^52 : ℕ) : ℤ) - 1075) = -((1075 - u.toNat/2^52 : ℕ) : ℤ) by omega, zpow_neg,
    zpow_natCast, div_eq_mul_inv]

/-- The code of a number below 1024. -/
theorem code_lt {u : W64} (p : u.toNat < 2^63) (h : real64 u < 1024) : u.toNat < 1033*2^52 := by
  by_contra n
  obtain ⟨-, b⟩ := real64_power (w := BitVec.ofNat 64 (1033*2^52)) (b := 1033) (by decide)
    (by norm_num) (by norm_num)
  have := point_le (f := .binary64) (not_lt.mp n)
  rw [← real64_pos p, ← show (BitVec.ofNat 64 (1033*2^52)).toNat = 1033*2^52 by decide,
    ← real64_pos (by decide), b] at this
  norm_num at this
  linarith

variable {kind : W} {u c : W64} {V : ℝ} {r : Sguess}

/-- The exact comparison ends, and adds one if the function is above the midpoint. -/
theorem near_ends (lo : 2^52 ≤ u.toNat) (p : u.toNat < 2^63) (hi : real64 u < 1024)
    (hc : c.toNat < 0x7ff0000000000000) : ∃ N, ∀ fuel ≥ N, asif_m64_hyper_near fuel kind u c =
      some (c + BitVec.setWidth 64
        (if cut .binary64 c.toNat < hyper kind (real64 u) then 1#32 else 0#32)) := by
  obtain ⟨m0, hu⟩ := split lo (code_lt p hi)
  obtain ⟨z0, -, -, hz⟩ := cut_point hc
  obtain ⟨N, all⟩ := hyper_above_ends (ze := (asif_m64_mid c).e)
    (s := 0x433#32 - BitVec.setWidth 32 (u >>> 52)) kind (lt_of_lt_of_le (by positivity) m0) (by rw [hu]; exact hi) z0
  refine ⟨N, fun fuel h => ?_⟩
  have := all fuel h
  rw [hu, hz] at this
  unfold asif_m64_hyper_near
  extract_lets z
  rw [show asif_m64_hyper_above _ _ _ _ z.m z.e = _ from this]

/-- **The end of the four functions**: from two neighbors to the nearest number. -/
theorem finish (lo : 2^52 ≤ u.toNat) (p : u.toNat < 2^63) (hi : real64 u < 1024)
    (hV : V = hyper kind (real64 u)) (ne : ∀ j, V ≠ cut .binary64 j) (h : Right V r) :
    ∃ n y, Nearest64 V y ∧ (((r.sure != 0#32) = true ∧ y = r.c) ∨
      ((r.sure != 0#32) = false ∧ ∀ fuel ≥ n, asif_m64_hyper_near fuel kind u r.c = some y)) := by
  by_cases s : r.sure = 0#32
  · obtain ⟨N, all⟩ := near_ends (kind := kind) lo p hi (h.2 s).1
    rw [← hV] at all
    exact ⟨N, _, h.side s (ne _) rfl, .inr ⟨by rw [s]; rfl, all⟩⟩
  · exact ⟨0, r.c, h.1 s, .inl ⟨bne_iff_ne.mpr s, rfl⟩⟩

/-- The function `kind` takes no midpoint as its value. -/
theorem ne_cut {F : ℝ → ℝ} {x : W64} (fx : finite x) (nz : real64 x ≠ 0)
    (h : ∀ (m e n k : ℤ), m ≠ 0 → F (m * 2^e) ≠ n * 2^k) (j : ℕ) :
    F (real64 x) ≠ cut .binary64 j := by
  obtain ⟨m, e, hx, -, -, -, -⟩ := mantissa fx
  obtain ⟨c, hc⟩ := ExpStep.cut_dyadic j
  rw [hc, hx]
  exact h _ _ _ _ fun z => nz (by rw [hx, z, Int.cast_zero, zero_mul])

theorem one_ne : (1#32 : W) ≠ 0#32 := by decide

/-- **A large result** `R` with `R * 2^d` close to `e^x`. -/
theorem far_right {x : W64} {d : W} {R : ℝ} (fx : finite x) (lo : 40 ≤ real64 x)
    (hi : real64 x ≤ 711) (hd : d.toInt = 0 ∨ d.toInt = 1)
    (near : |R * 2^d.toInt - exp (real64 x)| ≤ exp (real64 x)/2^80)
    (top : R * (1 + 1/2^54) ≤ 2^1024) : Right R (asif_m64_exp_far x d) := by
  have a := exp_parts_spec fx (by rw [abs_of_nonneg (by linarith)]; linarith)
  unfold asif_m64_exp_far
  generalize asif_m64_exp_parts x = y at *
  have L := ExpTable.ln2_bounds
  have k1 := a.low
  have k2 := a.high
  have k3 : 0 ≤ y.k.toInt := by
    have : (-1:ℝ) < y.k.toInt := by
      by_contra n; have n := not_lt.mp n; norm_num at L k2; nlinarith [L.1, L.2]
    have : -1 < y.k.toInt := by exact_mod_cast this
    omega
  have k4 : y.k.toInt ≤ 1030 := by
    have : (y.k.toInt : ℝ) < 1031 := by
      by_contra n; have n := not_lt.mp n; norm_num at L k1; nlinarith [L.1, L.2]
    have : y.k.toInt < 1031 := by exact_mod_cast this
    omega
  have hk : (y.k - d).toInt = y.k.toInt - d.toInt := by
    rw [BitVec.toInt_sub]
    simp only [Int.bmod_def]
    omega
  have two : (2:ℝ) ≠ 0 := by norm_num
  have q0 : (0:ℝ) < 2^y.k.toInt := by positivity
  -- The number that the pair stands for.
  obtain ⟨V, hV⟩ : ∃ V, V = R/2^(y.k - d).toInt := ⟨_, rfl⟩
  have hR : R = 2^(y.k - d).toInt * V := by rw [hV]; field_simp
  have move : V = R * 2^d.toInt/2^y.k.toInt := by
    rw [hV, hk, zpow_sub₀ two]; field_simp
  have n1 : |V - exp (real64 x)/2^y.k.toInt| ≤ exp (real64 x)/2^y.k.toInt * (1/2^80) := by
    rw [move, ← sub_div, abs_div, abs_of_pos q0]
    calc _ ≤ exp (real64 x)/2^80/2^y.k.toInt := by gcongr
      _ = _ := by ring
  obtain ⟨fp, h1, h2, h3, n2, n3, -, -⟩ := a
  have h4 := abs_le.mp h3
  have e := abs_le.mp n3
  unfold realDD at e n2 n3
  generalize exp (real64 x)/2^y.k.toInt = E at *
  have E1 : E ≤ 2.02 := by norm_num at e h4 h2 ⊢; linarith [e.1, e.2, h4.1, h4.2]
  have E2 : 0.98 ≤ E := by norm_num at e h4 h1 ⊢; linarith [e.1, e.2, h4.1, h4.2]
  have n1 := abs_le.mp n1
  have n2 := abs_le.mp n2
  have V1 : 0.97 ≤ V := by norm_num at n1 E2 ⊢; linarith [n1.1]
  have V2 : V ≤ 2.03 := by norm_num at n1 E1 ⊢; linarith [n1.2]
  dsimp only
  have k0 := hk
  generalize y.k - d = k at *
  have c : PowerRound.Close y.p k R := by
    refine ⟨fp.1, fp.2, h1, h2, h3, ?_⟩
    rw [← hV, abs_le]
    norm_num at e n1 E1 ⊢
    constructor <;> linarith [e.1, e.2, n1.1, n1.2]
  cases t : (deq (dadd y.p.hi (dadd y.p.lo 0x3ba5000000000000#64))
      (dadd y.p.hi (dsub y.p.lo 0x3ba5000000000000#64)) && BitVec.sle k 1022#32) with
  | true =>
    rw [Bool.and_eq_true, BitVec.sle_iff_toInt_le] at t
    rw [Bool.cond_true]
    exact ⟨fun _ => PowerRound.fast_spec c (by omega) t.2 t.1, fun s => absurd s (one_ne)⟩
  | false =>
    have ap : Approx (1/2^15) (9/10/2^(69#32 : W).toNat) y.p V := by
      refine ⟨⟨fp, ?_⟩, ?_⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ real64 y.p.hi)]
        refine h3.trans ?_
        norm_num at h1 ⊢; linarith
      · unfold realDD
        rw [abs_of_nonneg (by linarith : 0 ≤ V), show (69#32 : W).toNat = 69 from rfl, abs_le]
        norm_num at n2 n1 E2 ⊢
        constructor <;> linarith [n2.1, n2.2, n1.1, n1.2]
    rw [Bool.cond_false, hR]
    refine code_right ap le_rfl (by decide) (by decide) (le_trans ?_ V1) (V2.trans ?_)
      (by rw [k0]; omega) (by rw [k0]; omega) (by rw [← hR]; exact top)
    · calc (1:ℝ)/2^899 ≤ 1/2^1 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        _ ≤ _ := by norm_num
    · calc (2.03:ℝ) ≤ 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-! Small arguments, overflow and signs -/

theorem real_le {a b : W64} (hb : b.toNat < 2^63) (h : a.toNat ≤ b.toNat) :
    real64 a ≤ real64 b := by
  rw [real64_pos hb, real64_pos (by omega)]; exact point_le h

/-- A number that differs from a word by less than `2^-54` of it is rounded to the word. -/
theorem small {x : W64} (fx : finite x) (nz : real64 x ≠ 0)
    (h1 : (1 - 0.9/2^54) * |real64 x| ≤ V) (h2 : V ≤ (1 + 0.9/2^54) * |real64 x|) :
    Nearest64 V (dabs x) := by
  obtain ⟨c, -, -⟩ := real64_code x
  have X0 : 0 < |real64 x| := abs_pos.mpr nz
  have fx : x.toNat % 2^63 < Format.binary64.inf := fx
  rw [Nearest64, SineSign.dabs_toNat]
  obtain ⟨i, hi⟩ : ∃ i, x.toNat % 2^63 = i + 1 := by
    refine ⟨x.toNat % 2^63 - 1, ?_⟩
    have : x.toNat % 2^63 ≠ 0 := fun z => by
      rw [z, point_zero] at c; exact X0.ne' c
    omega
  rw [hi] at c fx ⊢
  rw [c] at h1 h2 X0
  have g := half_gap (f := .binary64) (2*i+1)
  rw [half_odd, show 2*i+1+1 = 2*(i+1) by ring, half_even,
    show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow, Nat.cast_ofNat] at g
  have g' := half_gap (f := .binary64) (2*(i+1))
  rw [half_odd, half_even,
    show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow, Nat.cast_ofNat] at g'
  have p := cut_pos (f := .binary64) i
  have l := point_lt_cut (f := .binary64) i
  have l' := point_lt_cut (f := .binary64) (i+1)
  have l'' := cut_lt_point (f := .binary64) (Nat.lt_succ_self (i+1))
  have below : cut .binary64 i < V := by
    generalize cut .binary64 i = C at *
    generalize point .binary64 (i+1) = P at *
    norm_num at g h1 ⊢
    linarith
  have above : V < cut .binary64 (i+1) := by
    generalize cut .binary64 (i+1) = C at *
    generalize point .binary64 (i+1) = P at *
    norm_num at g' h2 ⊢
    linarith
  rcases le_total V (point .binary64 (i+1)) with s | s
  · exact (nearest_of_side (by omega) (l.trans below).le s).1 below
  · exact (nearest_of_side fx s (above.trans l'').le).2.1 above

/-- Results next to the overflow threshold, from half a unit above it. -/
theorem nearest_inf (h : 2^1024 - 1 ≤ V) : Nearest64 V 0x7ff0000000000000#64 := by
  refine ⟨le_of_eq rfl, fun i hi => ⟨fun _ => .inl ?_, fun _ => hi⟩⟩
  have := cut_le (f := .binary64) (show i ≤ Format.binary64.last by
    have := Format.binary64.endpoint; omega)
  rw [last_cut] at this
  have : (1:ℝ) < 2^970 := one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-- A word is its sign and its magnitude. -/
theorem parts (x : W64) : (x &&& 0x8000000000000000#64) ||| dabs x = x := by
  unfold dabs
  rw [← BitVec.and_or_distrib_left, show 0x8000000000000000#64 ||| 0x7fffffffffffffff#64 =
    BitVec.allOnes 64 by decide, BitVec.and_allOnes]

/-- The rounding of an odd function from that of its size. -/
theorem odd {F : ℝ → ℝ} {x y : W64} (o : ∀ t, F (-t) = -F t) (pos : 0 < F |real64 x|)
    (h : Nearest64 (F |real64 x|) y) : Rounds64 (F (real64 x)) ((x &&& 0x8000000000000000#64) ||| y) := by
  have s := SineSign.signed pos h (SineSign.isNeg x)
  rw [← SineSign.sign_word] at s
  have e : F (real64 x) = cond (SineSign.isNeg x) (-F |real64 x|) (F |real64 x|) := by
    conv_lhs => rw [SineSign.real_sign x]
    cases SineSign.isNeg x
    · rfl
    · exact o _
  rwa [e]

/-- The two words that stand for 0. -/
theorem zero_code {x : W64} (h : x.toNat % 2^63 ≠ 0) : real64 x ≠ 0 := by
  have s := real64_sign (Nat.pos_of_ne_zero h)
  rcases Nat.lt_or_ge x.toNat (2^63) with l | l
  · exact (s.1 l).ne'
  · exact (s.2 l).ne

/-- The test for a small argument. -/
theorem below_test {b x : W64} : BitVec.ult (x &&& 0x7fffffffffffffff#64) b = true ↔
    x.toNat % 2^63 < b.toNat := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, ← SineSign.dabs_toNat]; rfl

/-- A rough bound of `e^v`. -/
theorem exp_rough {v : ℝ} (n : ℕ) (h : v ≤ n) : exp v ≤ 2^(2*n) := by
  have e := exp_one_lt_d9
  calc exp v ≤ exp (n * 1) := exp_le_exp.mpr (by rwa [mul_one])
    _ = exp 1 ^ n := exp_natCast_mul _ _
    _ ≤ 4^n := pow_le_pow_left₀ (exp_pos _).le (by norm_num at e ⊢; linarith) _
    _ = _ := by rw [pow_mul]; norm_num

/-- The rounding step for the pairs of the four functions. -/
theorem pair_right {p : Sdd} {κ ε : ℝ} (bits : W) (h : Approx κ ε p V) (b1 : 56 ≤ bits.toNat)
    (b2 : bits.toNat ≤ 69) (k : κ ≤ 1/2^20) (e : ε ≤ 9/10/2^bits.toNat) (lo : 1/2^800 ≤ V)
    (top : V ≤ 2^1000) : Right V (asif_m64_dd_near p bits) := by
  refine near_right (h.mono le_rfl e) (k.trans (by norm_num)) ?_ b1 (by omega) (le_trans ?_ lo) top
  · calc κ * 2^bits.toNat ≤ 1/2^20 * 2^69 := by
          gcongr
          · norm_num
        _ ≤ _ := by norm_num
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

end AsIfReal.Math64.HyperNear
