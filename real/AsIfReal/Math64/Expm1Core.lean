import AsIfReal.Math64.DdOps
import AsIfReal.Math64.Exp
import AsIfReal.Math64.Expm1Ratio

/-!
**`e^x - 1` with a small relative error.** `asif_m64_expm1_core` is within `9/10 * 2^-65` of it, as
a part of the result, for `2^-54 ≤ |x| ≤ 64`: `expm1_core_spec`. `asif_m64_exp_parts` is `e^x` for
`|x| ≤ 746` as a pair and a power of two (`exp_parts_spec`), and `asif_m64_exp_dd` one pair for
`|x| ≤ 64` (`exp_dd_spec`).
-/

namespace AsIfReal.Math64.Expm1Core
open AsIf AsIf.Math64 AsIf.Float64 Real
open ExpCore (near_trans size_near size_add size_mul)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- What `asif_m64_exp_parts` returns for `x`: a pair for `E = e^x / 2^k`. -/
structure Parts (x : ℝ) (y : Sscaled_dd) : Prop where
  finite : finiteDD y.p
  least : 0.99 ≤ real64 y.p.hi
  most : real64 y.p.hi ≤ 2.01
  small : |real64 y.p.lo| ≤ 7.4/10^6
  near : |realDD y.p - exp x / 2^y.k.toInt| ≤ 17.2/2^74 * (exp x / 2^y.k.toInt)
  close : |realDD y.p - exp x / 2^y.k.toInt| ≤ 33.95/2^74
  low : -0.003 ≤ x - y.k.toInt * log 2
  high : x - y.k.toInt * log 2 ≤ 0.692

theorem _root_.AsIfReal.Math64.exp_parts_spec {x : W64} (fx : finite x) (h : |real64 x| ≤ 746) :
    Parts (real64 x) (asif_m64_exp_parts x) := by
  obtain ⟨n, hw, -, g1, g2, h1, h2, h3⟩ := Exp.reduce fx h
  obtain ⟨j1, j2, j3⟩ := ExpStep.split_word hw
  rw [show asif_m64_exp_parts x = ⟨asif_m64_exp_core
      (asif_m64_fast_two_sum (dsub x (dmul (drint (dmul x 0x40671547652b82fe#64))
        0x3f762e42fefa0000#64)) (dmul (drint (dmul x 0x40671547652b82fe#64))
          (dneg 0x3d0cf79abc9e3b3a#64))).hi
      (asif_m64_fast_two_sum (dsub x (dmul (drint (dmul x 0x40671547652b82fe#64))
        0x3f762e42fefa0000#64)) (dmul (drint (dmul x 0x40671547652b82fe#64))
          (dneg 0x3d0cf79abc9e3b3a#64))).lo
      (d2i32 (drint (dmul x 0x40671547652b82fe#64)) &&& 127#32),
      (d2i32 (drint (dmul x 0x40671547652b82fe#64))).sshiftRight 7⟩ from rfl]
  generalize (asif_m64_fast_two_sum (dsub x (dmul (drint (dmul x 0x40671547652b82fe#64))
        0x3f762e42fefa0000#64)) (dmul (drint (dmul x 0x40671547652b82fe#64))
          (dneg 0x3d0cf79abc9e3b3a#64))) = r at *
  generalize d2i32 (drint (dmul x 0x40671547652b82fe#64)) = w at *
  obtain ⟨f1, f2, b1, b2, b3, b4⟩ := ExpCore.core_spec g1 g2 h1 h2 j3
  obtain ⟨T2, T1⟩ := ExpStep.entry_lt j3
  have L := ExpTable.ln2_bounds
  -- The exact remainder.
  have nk : (n:ℝ) = 128*((w.sshiftRight 7).toInt : ℝ) + ((w &&& 127#32).toNat : ℝ) := by
    rw [j2, ← Int.cast_natCast (n := (w &&& 127#32).toNat), j1]
    exact_mod_cast (Int.mul_ediv_add_emod n 128).symm
  obtain ⟨t, ht⟩ : ∃ t, t = real64 x - n*(log 2/128) := ⟨_, rfl⟩
  rw [← ht] at h3
  have hs := size_add h1 h2
  have t1 : |t| ≤ 0.00272 := by
    rw [abs_sub_comm] at h3
    exact (size_near h3 hs).trans (by norm_num)
  have t2 := abs_le.mp t1
  have m := ExpStep.exp_move (hs.trans (by norm_num)) h3 (by norm_num)
  have E : exp (real64 x) / 2^(w.sshiftRight 7).toInt =
      (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) * exp t := by
    have two (t : ℝ) : (2:ℝ)^t = exp (log 2 * t) := rpow_def_of_pos (by norm_num) t
    rw [← rpow_intCast, two, two, ← exp_sub, ← exp_add, ht, nk]
    congr 1
    ring
  have j0 : (0:ℝ) ≤ ((w &&& 127#32).toNat : ℝ) := Nat.cast_nonneg _
  have j4 : ((w &&& 127#32).toNat : ℝ) ≤ 127 := by exact_mod_cast (by omega : _ ≤ 127)
  have sum : real64 x - (w.sshiftRight 7).toInt * log 2 =
      t + ((w &&& 127#32).toNat : ℝ)*(log 2/128) := by rw [ht, nk]; ring
  have L0 : 0 ≤ log 2/128 := by norm_num at L; linarith [L.1]
  have J0 := mul_nonneg j0 L0
  have J1 := mul_le_mul_of_nonneg_right j4 L0
  have m2 := mul_le_mul_of_nonneg_left m
    (show 0 ≤ (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) by linarith)
  rw [← abs_of_nonneg (show 0 ≤ (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) by linarith), ← abs_mul,
    mul_sub, abs_of_nonneg (show 0 ≤ (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) by linarith)] at m2
  refine ⟨⟨f1, f2⟩, b1, b2, b3, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [E]
    generalize (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) = T at *
    have e : 0.9972 ≤ exp t := le_trans (by linarith) (add_one_le_exp t)
    have T0 : T ≤ T * exp t * 1.00281 := by
      have := mul_le_mul_of_nonneg_left e (show 0 ≤ T by linarith)
      norm_num at this ⊢; linarith
    refine (near_trans b4 m2).trans ?_
    generalize T * exp t = V at *
    norm_num at T0 ⊢
    linarith
  · dsimp only
    rw [E]
    refine (near_trans b4 m2).trans ?_
    generalize (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) = T at *
    norm_num at T2 ⊢
    linarith
  · dsimp only
    rw [sum]
    generalize ((w &&& 127#32).toNat : ℝ) = j at *
    norm_num at t2 ⊢; linarith [t2.1]
  · dsimp only
    rw [sum]
    generalize ((w &&& 127#32).toNat : ℝ) = j at *
    norm_num at t2 J1 L ⊢; linarith [t2.2, L.2]

/-! One pair for moderate exponents. -/

/-- The power of two as a word. -/
theorem power_word {k : W} (h : |k.toInt| ≤ 100) :
    finite (BitVec.signExtend 64 (k + 1023#32) <<< 52) ∧
      real64 (BitVec.signExtend 64 (k + 1023#32) <<< 52) = 2^k.toInt := by
  have h := abs_le.mp h
  have a : (k + 1023#32).toInt = k.toInt + 1023 := by
    rw [BitVec.toInt_add, show (1023#32).toInt = 1023 from rfl]
    simp only [Int.bmod_def]
    omega
  have b : (BitVec.signExtend 64 (k + 1023#32)).toInt = k.toInt + 1023 := by
    rw [BitVec.toInt_signExtend_of_le (by norm_num), a]
  have n := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 (k + 1023#32))
  have lt := (BitVec.signExtend 64 (k + 1023#32)).isLt
  generalize BitVec.signExtend 64 (k + 1023#32) = j at *
  have c : (j.toNat : ℤ) = k.toInt + 1023 := by
    rw [b] at n; split at n <;> omega
  obtain ⟨f, e⟩ := real64_pow (j := j) (by omega) (by omega)
  exact ⟨f, by rw [e, c]; congr 1; ring⟩

variable {x : W64} {y : Sscaled_dd}

/-- The exponent for a moderate number, and the sizes of the parts. -/
theorem moderate {v : ℝ} (h : Parts v y) (small : |v| ≤ 64) :
    |y.k.toInt| ≤ 100 ∧ exp v / 2^y.k.toInt ≤ 2.02 ∧ 0.98 ≤ exp v / 2^y.k.toInt := by
  have L := ExpTable.ln2_bounds
  have a := h.low
  have b := h.high
  have c := abs_le.mp small
  constructor
  · have : |(y.k.toInt : ℝ)| < 101 := by
      norm_num at L
      rw [abs_lt]
      constructor <;> by_contra n <;> have n := not_lt.mp n <;> nlinarith [L.1, L.2]
    have : |y.k.toInt| < 101 := by rw [← Int.cast_abs] at this; exact_mod_cast this
    omega
  · have e := abs_le.mp h.near
    have s := abs_le.mp h.small
    have l := h.least
    have m := h.most
    unfold realDD at e
    generalize exp v / 2^y.k.toInt = E at *
    norm_num at e s l m ⊢
    constructor <;> linarith [e.1, e.2, s.1, s.2]

/-- Both words times the power of two. -/
theorem scaled {v : ℝ} (h : Parts v y) (small : |v| ≤ 64) :
    let t := BitVec.signExtend 64 (y.k + 1023#32) <<< 52
    finite t ∧ real64 t = 2^y.k.toInt ∧ finite (dmul y.p.hi t) ∧
      real64 (dmul y.p.hi t) = real64 y.p.hi * 2^y.k.toInt := by
  intro t
  obtain ⟨k1, -, -⟩ := moderate h small
  obtain ⟨ft, ht⟩ := power_word k1
  have k1 := abs_le.mp k1
  have l := h.least
  have m := h.most
  have p1 : (2:ℝ)^(-100:ℤ) ≤ 2^y.k.toInt := zpow_le_zpow_right₀ (by norm_num) k1.1
  have p2 : (2:ℝ)^y.k.toInt ≤ 2^(100:ℤ) := zpow_le_zpow_right₀ (by norm_num) k1.2
  have p0 : (0:ℝ) < 2^y.k.toInt := by positivity
  obtain ⟨f, e⟩ := dmul_pow h.finite.1 ft ht (by
    rw [abs_of_nonneg (mul_nonneg (by linarith) p0.le)]
    calc real64 y.p.hi * 2^y.k.toInt ≤ 2.01 * 2^(100:ℤ) := by gcongr
      _ ≤ 2^102 := by norm_num
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)) (.inl (by
    rw [abs_of_nonneg (mul_nonneg (by linarith) p0.le)]
    calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-102:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 0.99 * 2^(-100:ℤ) := by norm_num
      _ ≤ _ := by gcongr))
  exact ⟨ft, ht, f, e⟩

theorem tiny_small : tiny ≤ 1/2^300 := tiny_le (by norm_num)

/-- `e^x` as one pair, with an error that leaves room for more steps. -/
theorem _root_.AsIfReal.Math64.exp_dd_fine (fx : finite x) (h : |real64 x| ≤ 64) :
    Approx (1/2^53) (6/10/2^69) (asif_m64_exp_dd x) (exp (real64 x)) := by
  have s := exp_parts_spec fx (h.trans (by norm_num))
  rw [show asif_m64_exp_dd x = asif_m64_fast_two_sum
    (dmul (asif_m64_exp_parts x).p.hi
      (BitVec.signExtend 64 ((asif_m64_exp_parts x).k + 1023#32) <<< 52))
    (dmul (asif_m64_exp_parts x).p.lo
      (BitVec.signExtend 64 ((asif_m64_exp_parts x).k + 1023#32) <<< 52)) from rfl]
  generalize asif_m64_exp_parts x = y at *
  obtain ⟨k1, E1, E2⟩ := moderate s h
  obtain ⟨ft, ht, fh, eh⟩ := scaled s h
  generalize BitVec.signExtend 64 (y.k + 1023#32) <<< 52 = t at *
  have k1 := abs_le.mp k1
  have p1 : (2:ℝ)^(-100:ℤ) ≤ 2^y.k.toInt := zpow_le_zpow_right₀ (by norm_num) k1.1
  have p2 : (2:ℝ)^y.k.toInt ≤ 2^(100:ℤ) := zpow_le_zpow_right₀ (by norm_num) k1.2
  have p0 : (0:ℝ) < 2^y.k.toInt := by positivity
  have X : exp (real64 x) = exp (real64 x) / 2^y.k.toInt * 2^y.k.toInt :=
    (div_mul_cancel₀ _ p0.ne').symm
  have n := s.near
  have sm := s.small
  have l := s.least
  have m := s.most
  have big : (2:ℝ)^102 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have low : |real64 y.p.lo * 2^y.k.toInt| ≤ 7.4/10^6 * 2^y.k.toInt := by
    rw [abs_mul, abs_of_pos p0]; gcongr
  obtain ⟨fl, el⟩ := dmul_pow_error s.finite.2 ft ht (low.trans (by
    refine le_trans ?_ (big.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    calc 7.4/10^6 * (2:ℝ)^y.k.toInt ≤ 7.4/10^6 * 2^(100:ℤ) := by gcongr
      _ ≤ _ := by norm_num))
  have tn := tiny_small
  rw [X]
  unfold realDD at n
  generalize exp (real64 x) / 2^y.k.toInt = E at *
  generalize (2:ℝ)^y.k.toInt = P at *
  have a0 : 0 ≤ real64 y.p.hi * P := mul_nonneg (by linarith) p0.le
  have hi1 : real64 y.p.hi * P ≤ 2.01 * P := by gcongr
  have hi2 : 0.99 * P ≤ real64 y.p.hi * P := by gcongr
  have el := abs_le.mp el
  have low := abs_le.mp low
  have lo1 : |real64 (dmul y.p.lo t)| ≤ 7.5/10^6 * P := by
    rw [abs_le]
    norm_num at el low tn p1 ⊢
    constructor <;> linarith [el.1, el.2, low.1, low.2]
  have ord : |real64 (dmul y.p.lo t)| ≤ |real64 (dmul y.p.hi t)| := by
    rw [eh, abs_of_nonneg a0]
    norm_num at lo1 hi2 ⊢
    linarith
  have r1 : |real64 (dmul y.p.hi t)| ≤ 2^1020 := by
    rw [eh, abs_of_nonneg a0]
    refine le_trans ?_ big
    norm_num at hi1 p2 ⊢
    linarith
  refine ⟨fast_two_sum_low fh fl r1 (ord.trans r1) (.inl ord), ?_⟩
  obtain ⟨-, -, e, -⟩ := fast_two_sum fh fl r1 (ord.trans r1) (.inl ord)
  rw [e, eh]
  have E0 : 0 ≤ E * P := mul_nonneg (by linarith) p0.le
  rw [abs_of_nonneg E0]
  have n2 := mul_le_mul_of_nonneg_right n p0.le
  rw [← abs_of_pos p0, ← abs_mul, abs_of_pos p0] at n2
  have n2 := abs_le.mp n2
  have E3 : 0.98 * P ≤ E * P := by gcongr
  rw [abs_le]
  norm_num at n2 el tn p1 E3 ⊢
  constructor <;> linarith [n2.1, n2.2, el.1, el.2]

/-- **`e^x` as one pair.** -/
theorem _root_.AsIfReal.Math64.exp_dd_spec (fx : finite x) (h : |real64 x| ≤ 64) :
    Approx (1/2^53) (9/10/2^69) (asif_m64_exp_dd x) (exp (real64 x)) :=
  (exp_dd_fine fx h).mono le_rfl (by norm_num)

/-! The difference to 1. -/

/-- From `1/16` on, the result is at least a part 1/17 of `e^x`. -/
theorem no_cancel {v : ℝ} (h : 1/2^4 ≤ |v|) : exp v ≤ 17*|exp v - 1| := by
  have p := exp_pos v
  rcases le_or_gt 0 v with a | a
  · rw [abs_of_nonneg a] at h
    have := add_one_le_exp v
    rw [abs_of_nonneg (by linarith)]
    norm_num at h; linarith
  · rw [abs_of_neg a] at h
    have b := add_one_le_exp (-v)
    have c : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
    have d : exp v * (17/16) ≤ 1 := by
      rw [← c]; gcongr; norm_num at h; linarith
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The rounding error of the last word. `P` is the power of two. -/
theorem last {z : W64} {v P : ℝ} {k : ℤ} (r : Rounded64 v z) (hP : P = 2^k) (k1 : |k| ≤ 100)
    (hv : |v| ≤ 7.5/10^6*P + 1/2^52*(P + 1)) :
    finite z ∧ |real64 z - v| ≤ 8/2^74*P + 1/2^90 := by
  have k1 := abs_le.mp k1
  have p0 : 0 < P := by rw [hP]; positivity
  have p2 : P ≤ 2^(100:ℤ) := by rw [hP]; exact zpow_le_zpow_right₀ (by norm_num) k1.2
  have f := r.finite (hv.trans (by
    refine le_trans ?_ (show (2:ℝ)^101 ≤ 2^1023 from pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at p2 ⊢; linarith))
  refine ⟨f, ?_⟩
  by_cases c : -20 ≤ k
  · have p1 : 1/2^20 ≤ P := by
      rw [hP]
      calc (1:ℝ)/2^20 = 2^(-20:ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) c
    have := r.error_pow f (e := k - 17) (by omega) (hv.trans (by
      rw [zpow_sub₀ (by norm_num), ← hP]; norm_num at p1 ⊢; linarith))
    rw [show k - 17 - 54 = k - 71 by ring, zpow_sub₀ (by norm_num), ← hP] at this
    refine this.trans ?_
    norm_num; linarith
  · have p1 : P ≤ 1/2^21 := by
      rw [hP]
      calc (2:ℝ)^k ≤ 2^(-21:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    refine (r.error f).trans ?_
    have t := tiny_small
    norm_num at hv p1 t ⊢
    linarith

/-- The case from `1/16` on. -/
theorem far (fx : finite x) (lo : 1/2^4 ≤ |real64 x|) (h : |real64 x| ≤ 64) :
    let y := asif_m64_exp_parts x
    let t := BitVec.signExtend 64 (y.k + 1023#32) <<< 52
    let s := asif_m64_two_sum (dmul y.p.hi t) (dneg 0x3ff0000000000000#64)
    let r := asif_m64_fast_two_sum s.hi (dfma y.p.lo t s.lo)
    Low (1/2^53) r ∧ |realDD r - (exp (real64 x) - 1)| ≤ 17/20/2^65 * |exp (real64 x) - 1| := by
  intro y t s
  change Low _ (asif_m64_fast_two_sum s.hi (dfma y.p.lo t s.lo)) ∧
    |realDD (asif_m64_fast_two_sum s.hi (dfma y.p.lo t s.lo)) - _| ≤ _
  have a := exp_parts_spec fx (h.trans (by norm_num))
  change Parts _ y at a
  obtain ⟨k1, E1, E2⟩ := moderate a h
  obtain ⟨ft, ht, fh, eh⟩ := scaled a h
  change finite t at ft
  change real64 t = _ at ht
  change finite (dmul y.p.hi t) at fh
  change real64 (dmul y.p.hi t) = _ at eh
  have nc := no_cancel lo
  have k2 := abs_le.mp k1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2^y.k.toInt := ⟨_, rfl⟩
  have p1 : 2^(-100:ℤ) ≤ P := by rw [hP]; exact zpow_le_zpow_right₀ (by norm_num) k2.1
  have p2 : P ≤ 2^(100:ℤ) := by rw [hP]; exact zpow_le_zpow_right₀ (by norm_num) k2.2
  have p0 : 0 < P := by rw [hP]; positivity
  have X : exp (real64 x) = exp (real64 x) / 2^y.k.toInt * P := by
    rw [hP]; exact (div_mul_cancel₀ _ (by positivity)).symm
  have n := a.near
  have sm := a.small
  have l := a.least
  have m := a.most
  have fl := a.finite.2
  have big : (2:ℝ)^102 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have one : finite (dneg 0x3ff0000000000000#64) ∧ real64 (dneg 0x3ff0000000000000#64) = -1 := by
    obtain ⟨f, e⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
      (by norm_num) (by norm_num)
    exact ⟨finite_dneg.mpr f, by rw [real64_dneg, e]; norm_num⟩
  rw [X] at nc ⊢
  rw [← hP] at ht eh
  clear X
  unfold realDD at n
  generalize exp (real64 x) / 2^y.k.toInt = E at *
  have hi1 : real64 y.p.hi * P ≤ 2.01 * P := by gcongr
  have hi2 : 0.99 * P ≤ real64 y.p.hi * P := by gcongr
  have a0 : 0 ≤ real64 y.p.hi * P := by linarith
  have low : |real64 y.p.lo * P| ≤ 7.4/10^6 * P := by
    rw [abs_mul, abs_of_pos p0]; gcongr
  -- The sum with -1.
  obtain ⟨⟨fs, fs'⟩, -, s1, s2⟩ := two_sum fh one.1 (by
      rw [eh, abs_of_nonneg a0]; refine le_trans ?_ big; norm_num at hi1 p2 ⊢; linarith) (by
      rw [one.2]; refine le_trans ?_ big; norm_num)
  change finite s.hi at fs
  change finite s.lo at fs'
  change realDD s = _ at s1
  change |real64 s.lo| ≤ _ at s2
  rw [eh, one.2] at s1 s2
  clear_value s t y
  have size : |real64 y.p.hi * P + -1| ≤ 2.01 * P + 1 := by
    rw [abs_le]; constructor <;> linarith
  have s3 : |real64 s.lo| ≤ (2.01 * P + 1)/2^53 := s2.trans (by gcongr)
  -- The last word.
  have o := dfma_rounded fl ft fs'
  rw [ht] at o
  obtain ⟨fo, eo⟩ := last o hP k1 ((size_add low s3).trans (by norm_num; linarith))
  generalize dfma y.p.lo t s.lo = z at *
  clear o
  have E0 : 0 ≤ E * P := mul_nonneg (by linarith) p0.le
  have E3 : 0.98 * P ≤ E * P := by gcongr
  have n2 := mul_le_mul_of_nonneg_right n p0.le
  rw [← abs_of_pos p0, ← abs_mul, abs_of_pos p0] at n2
  have n2 := abs_le.mp n2
  have low := abs_le.mp low
  have s4 := abs_le.mp s3
  have eo := abs_le.mp eo
  unfold realDD at s1
  obtain ⟨V, hV⟩ : ∃ V, V = |E*P - 1| := ⟨_, rfl⟩
  rw [← hV] at nc ⊢
  have V1 : 1/18 ≤ V := by
    rcases le_or_gt 1 (E*P) with c | c
    · linarith
    · rw [abs_of_neg (by linarith)] at hV; linarith
  have near : |real64 s.hi + real64 z - (E*P - 1)| ≤ 17/20/2^65*V := by
    rw [abs_le]
    norm_num at n2 eo nc E3 V1 ⊢
    constructor <;> linarith [n2.1, n2.2, eo.1, eo.2]
  have z1 : |real64 z| ≤ 7.5/10^6*P + 1/2^52 := by
    rw [abs_le]
    norm_num at low eo s4 ⊢
    constructor <;> linarith [low.1, low.2, eo.1, eo.2, s4.1, s4.2]
  have ord : |real64 z| ≤ |real64 s.hi| := by
    have : V ≤ |real64 s.hi| + |real64 z| + 17/20/2^65*V := by
      calc V = |real64 s.hi + real64 z - (real64 s.hi + real64 z - (E*P - 1))| := by
            rw [hV]; congr 1; ring
        _ ≤ |real64 s.hi + real64 z| + |real64 s.hi + real64 z - (E*P - 1)| := abs_sub _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) near
    norm_num at this z1 nc V1 E3 ⊢
    linarith
  have r1 : |real64 s.hi| ≤ 2^1020 := by
    refine le_trans ?_ big
    have : |real64 s.hi| ≤ (2.01 * P + 1) + (2.01*P + 1)/2^53 := by
      calc |real64 s.hi| = |(real64 y.p.hi * P + -1) - real64 s.lo| := by rw [← s1]; congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add size s3)
    norm_num at this p2 ⊢
    linarith
  refine ⟨fast_two_sum_low fs fo r1 (ord.trans r1) (.inl ord), ?_⟩
  obtain ⟨-, -, e, -⟩ := fast_two_sum fs fo r1 (ord.trans r1) (.inl ord)
  rw [e]
  exact near

/-- Next to 0 the result is close to `x`. -/
theorem small_size {v : ℝ} (h : |v| ≤ 1/2^4) : |v| * (15/16) ≤ |exp v - 1| := by
  have s := abs_exp_sub_one_sub_id_le (h.trans (by norm_num))
  have q : v^2 ≤ |v| * (1/16) := by
    rw [← sq_abs, sq]; gcongr; norm_num at h ⊢; linarith
  have : |v| ≤ |exp v - 1| + |exp v - 1 - v| := by
    calc |v| = |(exp v - 1) - (exp v - 1 - v)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith

/-- A number `L` close to `x` as the product of `x` and a pair for `L/x`. -/
theorem product {r : Sdd} {L : ℝ} (fx : finite x) (lo : 1/2^54 ≤ |real64 x|)
    (h : |real64 x| ≤ 1/2^4) (fr : finiteDD r) (r1 : |real64 r.lo| ≤ 1/2^15)
    (r2 : |real64 x * realDD r - L| ≤ |real64 x| * (1/2^66)) (size : |real64 x| * (15/16) ≤ |L|)
    (top : |L| ≤ |real64 x| * 1.07) :
    Approx (1/2^53) (17/20/2^65) (asif_m64_dd_norm (asif_m64_dd_mul_d r x)) L := by
  change Approx _ _ (ddNorm (ddMulD r x)) L
  -- The high word of the ratio.
  have x0 : 0 < |real64 x| := lt_of_lt_of_le (by positivity) lo
  have m1 : |real64 x| * |realDD r| ≤ |real64 x| * 1.08 := by
    rw [← abs_mul]
    refine (size_near r2 top).trans ?_
    rw [← mul_add]; gcongr; norm_num
  have m2 := le_of_mul_le_mul_left m1 x0
  have m3 : |real64 x| * 0.93 ≤ |real64 x| * |realDD r| := by
    rw [← abs_mul]
    rw [abs_sub_comm] at r2
    have : |L| ≤ |real64 x * realDD r| + |real64 x| * (1/2^66) := by
      calc _ = |real64 x * realDD r + (L - real64 x * realDD r)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl r2)
    norm_num at this size ⊢
    linarith
  have hi1 : |real64 r.hi| ≤ 1.09 := by
    calc |real64 r.hi| = |realDD r - real64 r.lo| := by unfold realDD; congr 1; ring
      _ ≤ 1.08 + 1/2^15 := (abs_sub _ _).trans (add_le_add m2 r1)
      _ ≤ _ := by norm_num
  -- The product.
  have q1 : |real64 r.hi * real64 x| ≤ 1.09 * |real64 x| := by rw [abs_mul]; gcongr
  have q2 : |real64 r.lo * real64 x| ≤ 1/2^15 * |real64 x| := by rw [abs_mul]; gcongr
  have one : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num)
  obtain ⟨fp, e1, e2⟩ := ddMulD_error fr fx (q1.trans (by norm_num at h; linarith))
    (q2.trans (by norm_num at h ⊢; linarith))
  generalize ddMulD r x = p at *
  have t := tiny_small
  have t2 : tiny ≤ |real64 x| * (1/2^240) := by
    norm_num at t lo ⊢; linarith
  have e3 : |realDD p - realDD r * real64 x| ≤ |real64 x| * (1.01/2^68) := by
    norm_num at e1 q1 q2 t2 ⊢; linarith
  have e4 : |real64 p.lo| ≤ |real64 x| * (1/2^14) := by
    norm_num at e2 q1 q2 t2 ⊢; linarith
  rw [mul_comm (realDD r)] at e3
  have e5 := near_trans e3 r2
  have ord : |real64 p.lo| ≤ |real64 p.hi| := by
    have : |real64 x| * |realDD r| ≤ |real64 p.hi| + |real64 p.lo| +
        |real64 x| * (1.01/2^68) := by
      rw [← abs_mul]
      rw [abs_sub_comm] at e3
      calc _ = |realDD p + (real64 x * realDD r - realDD p)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) e3)
    norm_num at this m3 e4 ⊢
    linarith
  have r3 : |real64 p.hi| ≤ 2^1020 := by
    have : |real64 p.hi| ≤ |realDD p| + |real64 p.lo| := by
      calc |real64 p.hi| = |realDD p - real64 p.lo| := by unfold realDD; congr 1; ring
        _ ≤ _ := abs_sub _ _
    have b := size_near e5 top
    refine le_trans ?_ (one.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    norm_num at this b e4 h ⊢
    linarith
  obtain ⟨n1, n2⟩ := ddNorm_spec (x := p) (κ := 1) ⟨fp, by rwa [one_mul]⟩ le_rfl r3
  refine ⟨n1, ?_⟩
  rw [n2]
  norm_num at e5 size ⊢
  linarith

/-- The case below `1/16`. -/
theorem near (fx : finite x) (lo : 1/2^54 ≤ |real64 x|) (h : |real64 x| ≤ 1/2^4) :
    Approx (1/2^53) (17/20/2^65)
      (asif_m64_dd_norm (asif_m64_dd_mul_d (asif_m64_expm1_ratio x) x)) (exp (real64 x) - 1) := by
  obtain ⟨fr, r1, r2⟩ := Expm1Ratio.ratio_spec fx h
  refine product fx lo h fr r1 (r2.trans (by gcongr; norm_num)) (small_size h) ?_
  have s := abs_exp_sub_one_sub_id_le (h.trans (by norm_num))
  have q : (real64 x)^2 ≤ |real64 x| * (1/16) := by
    rw [← sq_abs, sq]; gcongr; norm_num at h ⊢; linarith
  calc |exp (real64 x) - 1| = |(exp (real64 x) - 1 - real64 x) + real64 x| := by congr 1; ring
    _ ≤ |real64 x| * (1/16) + |real64 x| := (abs_add_le _ _).trans (by linarith)
    _ ≤ _ := by linarith [abs_nonneg (real64 x)]

/-- The core with an error that leaves room for more steps. -/
theorem _root_.AsIfReal.Math64.expm1_core_fine (fx : finite x) (lo : 1/2^54 ≤ |real64 x|)
    (h : |real64 x| ≤ 64) :
    Approx (1/2^53) (17/20/2^65) (asif_m64_expm1_core x) (exp (real64 x) - 1) := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3fb0000000000000#64) (b := 1019) (by decide)
    (by norm_num) (by norm_num)
  have c := dlt_iff (finite_dabs.mpr fx) f
  rw [real64_dabs, e, show (2:ℝ)^(((1019:ℕ):ℤ) - 1023) = 1/2^4 by norm_num] at c
  unfold asif_m64_expm1_core
  cases b : dlt (dabs x) 0x3fb0000000000000#64 with
  | true => exact near fx lo (c.mp b).le
  | false =>
    have lo : 1/2^4 ≤ |real64 x| := not_lt.mp fun n => by rw [c.mpr n] at b; cases b
    exact ⟨(far fx lo h).1, (far fx lo h).2⟩

/-- **The core.** `e^x - 1` for `2^-54 ≤ |x| ≤ 64`, with an error below `9/10 * 2^-65` of it. The
second word is at most `2^-53` of the first one. -/
theorem _root_.AsIfReal.Math64.expm1_core_spec (fx : finite x) (lo : 1/2^54 ≤ |real64 x|)
    (h : |real64 x| ≤ 64) :
    Approx (1/2^53) (9/10/2^65) (asif_m64_expm1_core x) (exp (real64 x) - 1) :=
  (expm1_core_fine fx lo h).mono le_rfl (by norm_num)

end AsIfReal.Math64.Expm1Core
