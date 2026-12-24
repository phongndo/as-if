import AsIfReal.Math64.DdOps
import AsIfReal.Math64.SineRound
import AsIf.Math64.Source.DdRound

/-!
**One rounding step for all functions with a double-double result.** The double-double stands for a
positive number `V` with a relative error of at most `9/10 * 2^-bits`. `asif_m64_dd_code` and
`asif_m64_dd_near` return the rounding of `2^k * V` and of `V`, or say that they are not sure. Then
the number lies between the ones with the codes `c` and `c + 1`: `code_right` and `near_right`. An
exact test for the midpoint ends it: `Right.side`. The midpoint is `m*2^e` with the fields of
`asif_m64_mid(c)` (`cut_point`), or a number of at most 54 bits over or times a power of two
(`cut_small`, `cut_large`).

This is `SineRound.lean` for each `bits` from 56 to 100, and also for subnormal results.
-/

namespace AsIfReal.Math64.DdRound
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- A result of the step is right. If it is not sure, `V` is strictly between two neighbors. -/
def Right (V : ℝ) (r : Sguess) : Prop :=
  (r.sure ≠ 0#32 → Nearest64 V r.c) ∧
  (r.sure = 0#32 → r.c.toNat < 0x7ff0000000000000 ∧ point .binary64 r.c.toNat < V ∧
    V < point .binary64 (r.c.toNat + 1))

variable {p : Sdd} {V κ : ℝ}

/-- The integers on both sides of `V`, where `b` is `2^-bits`. -/
theorem enclose {v n : ℕ} {e : ℤ} {S V b : ℝ} (hb : b = 1/2^n) (b1 : 56 ≤ n) (b2 : n ≤ 100)
    (big : 2^112 ≤ v) (fix : |fixed v e - S| < 2^e) (near : |S - V| ≤ V * (9/10*b)) :
    fixed (v - v/2^n) e < V ∧ V < fixed (v + v/2^n) e ∧
      fixed (v + v/2^n) e ≤ V * (1 + 1/2^55) := by
  have p : (0:ℝ) < 2^e := by positivity
  have big : (2:ℝ)^112 ≤ v := by exact_mod_cast big
  have N : (0:ℝ) < 2^n := by positivity
  have e1 : ((v/2^n : ℕ) : ℝ) ≤ v*b := by
    rw [hb, mul_one_div]; exact_mod_cast Nat.cast_div_le (α := ℝ)
  have e2 : (v:ℝ)*b - 1 ≤ ((v/2^n : ℕ) : ℝ) := by
    have : v < (v/2^n + 1) * 2^n := by
      have := Nat.div_add_mod v (2^n)
      have := Nat.mod_lt v (Nat.two_pow_pos n)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have : (v:ℝ) < (((v/2^n : ℕ) : ℝ) + 1) * 2^n := by exact_mod_cast this
    have := (div_lt_iff₀ N).mpr this
    rw [hb, mul_one_div]
    linarith
  have b0 : 0 < b := by rw [hb]; positivity
  have b3 : b ≤ 1/2^56 := by
    rw [hb]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) b1)
  have b4 : 1/2^100 ≤ b := by
    rw [hb]; exact one_div_le_one_div_of_le N (pow_le_pow_right₀ (by norm_num) b2)
  unfold fixed at *
  rw [Nat.cast_sub (Nat.div_le_self _ _), Nat.cast_add, sub_mul, add_mul]
  generalize ((v/2^n : ℕ) : ℝ) = E at *
  have big := mul_le_mul_of_nonneg_right big p.le
  have e1 := mul_le_mul_of_nonneg_right e1 p.le
  have e2 := mul_le_mul_of_nonneg_right e2 p.le
  rw [mul_right_comm] at e1
  rw [sub_mul, mul_right_comm, one_mul] at e2
  generalize (2:ℝ)^e = u at *
  generalize (v:ℝ) * u = x at *
  generalize E * u = w at *
  have fix := abs_lt.mp fix
  have near := abs_le.mp near
  have V0 : 0 < V := by
    by_contra n
    have : V * (9/10*b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity)
    linarith
  -- Everything in terms of `V`, `V*b` and `u`.
  have h1 : x ≤ V + 9/10*(V*b) + u := by linarith
  have h2 : V - 9/10*(V*b) - u ≤ x := by linarith
  have c1 : V*b ≤ V*(1/2^56) := by gcongr
  have c2 : V*(1/2^100) ≤ V*b := by gcongr
  have c3 : (V*b)*b ≤ (V*b)*(1/2^56) := by gcongr
  have c4 : u*b ≤ u*(1/2^56) := by gcongr
  have m1 := mul_le_mul_of_nonneg_right h1 b0.le
  have m2 := mul_le_mul_of_nonneg_right h2 b0.le
  clear hb fix near
  norm_num at *
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The words of an approximation of a positive number. -/
theorem words {ε : ℝ} (h : Approx κ ε p V) (V0 : 0 < V) (κ1 : κ ≤ 1/2^15) (ε1 : ε ≤ 1/2^50) :
    0 < real64 p.hi ∧ V*(1-1/2^14) ≤ real64 p.hi ∧ real64 p.hi ≤ V*(1+1/2^14) ∧
      |real64 p.lo| ≤ κ * real64 p.hi := by
  have n := h.near
  have l := h.low.2
  rw [abs_of_pos V0] at n
  have n := abs_le.mp n
  have e := mul_le_mul_of_nonneg_right ε1 V0.le
  have k := mul_le_mul_of_nonneg_right κ1 (abs_nonneg (real64 p.hi))
  have lo := abs_le.mp (l.trans k)
  unfold realDD at n
  have H : 0 < real64 p.hi := by
    by_contra c
    rw [abs_of_nonpos (not_lt.mp c)] at lo
    linarith
  rw [abs_of_pos H] at lo l
  exact ⟨H, by linarith, by linarith, l⟩

theorem ratio {n : ℕ} (b1 : 56 ≤ n) : (9/10/2^n : ℝ) ≤ 1/2^50 := by
  have : (1:ℝ)/2^n ≤ 1/2^56 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) b1)
  rw [show (9/10/2^n : ℝ) = 9/10*(1/2^n) by ring]
  linarith

/-- **The rounding through integers** of `2^k * V`, which may be subnormal, and may round to
infinity as long as it is below `2^1024`. -/
theorem code_right {bits k : W} (h : Approx κ (9/10/2^bits.toNat) p V) (κ1 : κ ≤ 1/2^15)
    (b1 : 56 ≤ bits.toNat) (b2 : bits.toNat ≤ 100) (lo : 1/2^899 ≤ V) (top : V ≤ 2^1000)
    (k1 : -2^20 ≤ k.toInt) (k2 : k.toInt ≤ 2^20)
    (hi : 2^k.toInt * V * (1 + 1/2^54) ≤ 2^1024) :
    Right (2^k.toInt * V) (asif_m64_dd_code p k bits) := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  have two : (0:ℝ) < 2^k.toInt := by positivity
  obtain ⟨H, h1, h2, l⟩ := words h V0 κ1 (ratio b1)
  have near := h.near
  rw [abs_of_pos V0, mul_comm] at near
  have small : |real64 p.lo| ≤ real64 p.hi := by
    refine l.trans (mul_le_of_le_one_left H.le (κ1.trans (by norm_num)))
  have big : real64 p.hi ≤ 2^1020 := by
    have : (2:ℝ)^1000 * 2 ≤ 2^1020 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have a0 := abs_of_pos H
  obtain ⟨⟨fs, fs'⟩, -, s1, s2⟩ := fast_two_sum h.low.1.1 h.low.1.2 (by rwa [a0])
    (small.trans big) (.inl (by rwa [a0]))
  rw [show real64 p.hi + real64 p.lo = realDD p from rfl] at s1 s2
  rw [← s1] at near s2
  have r1 := ratio b1
  generalize hN : bits.toNat = N at *
  unfold asif_m64_dd_code
  extract_lets q f e c d
  change finite q.hi at fs
  change finite q.lo at fs'
  change |realDD q - V| ≤ _ at near
  change |real64 q.lo| ≤ |realDD q|/2^53 at s2
  clear_value q
  have n := abs_le.mp near
  have r2 := mul_le_mul_of_nonneg_left r1 V0.le
  have Q0 : 0 < realDD q := by linarith
  rw [abs_of_pos Q0] at s2
  have b := abs_le.mp s2
  unfold realDD at n b near s2 Q0
  obtain ⟨v1, v2, e1, e2, fix⟩ := to_fix_real fs fs' (by
      have : (2:ℝ)^(-900:ℤ) = 1/2^899 * (1/2) := by
        rw [show (-900:ℤ) = -(899:ℕ) + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg,
          zpow_natCast]
        norm_num
      rw [this]
      generalize (1:ℝ)/2^899 = z at *
      linarith) (by linarith)
  change 2^112 ≤ f.v.toNat at v1
  change f.v.toNat < 2^115 at v2
  change -1036 ≤ f.e.toInt at e1
  change f.e.toInt ≤ 910 at e2
  change |fixed f.v.toNat f.e.toInt - _| < 2^f.e.toInt at fix
  clear_value f
  obtain ⟨c1, c2, c3⟩ := enclose (n := N) rfl b1 b2 v1 fix
    (near.trans (le_of_eq (by ring)))
  have en : e.toNat = f.v.toNat/2^N := by
    simp only [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hN]
  have cut56 : f.v.toNat/2^N ≤ f.v.toNat/2^56 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) b1) (by norm_num)
  generalize f.v.toNat/2^N = E at *
  have w1 : (f.v - e).toNat = f.v.toNat - E := by
    rw [BitVec.toNat_sub, en]; omega
  have w2 : (f.v + e).toNat = f.v.toNat + E := by
    rw [BitVec.toNat_add, en]; omega
  have e3 : (f.e + k).toInt = f.e.toInt + k.toInt := by
    rw [BitVec.toInt_add]
    simp only [Int.bmod_def]
    omega
  have move (n : ℕ) : fixed n (f.e + k).toInt = 2^k.toInt * fixed n f.e.toInt := by
    unfold fixed; rw [e3, zpow_add₀ (by norm_num)]; ring
  have lo : fixed (f.v - e).toNat (f.e + k).toInt < 2^k.toInt * V := by
    rw [w1, move]; exact mul_lt_mul_of_pos_left c1 two
  have hi' : 2^k.toInt * V < fixed (f.v + e).toNat (f.e + k).toInt := by
    rw [w2, move]; exact mul_lt_mul_of_pos_left c2 two
  have top : (f.e + k).toInt + (f.v + e).toNat.log2 < 1024 := by
    have lim : fixed (f.v + e).toNat (f.e + k).toInt < 2^(1024:ℤ) := by
      rw [w2, move]
      calc _ ≤ 2^k.toInt * (V * (1 + 1/2^55)) := mul_le_mul_of_nonneg_left c3 two.le
        _ = 2^k.toInt * V * (1 + 1/2^55) := by ring
        _ < 2^k.toInt * V * (1 + 1/2^54) := by gcongr <;> norm_num
        _ ≤ 2^1024 := hi
        _ = _ := by rw [← zpow_natCast]; rfl
    have nz : (f.v + e).toNat ≠ 0 := by rw [w2]; omega
    generalize (f.v + e).toNat = w at *
    have l : (2:ℝ)^w.log2 ≤ w := by
      rw [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.log2_self_le nz)
    have q : (0:ℝ) < 2^(f.e + k).toInt := by positivity
    have := (mul_le_mul_of_nonneg_right l q.le).trans_lt lim
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
    omega
  have large : 2^64 ≤ (f.v - e).toNat := by rw [w1]; omega
  have low : -2^30 ≤ (f.e + k).toInt := by omega
  have narrow : ((f.v + e).toNat - (f.v - e).toNat) * 2^54 ≤ (f.v - e).toNat := by
    rw [w1, w2]; omega
  obtain ⟨same, next⟩ := nearest_cases large low top lo hi'
  constructor
  · intro sure
    by_cases eq : c = d
    · exact same (congrArg BitVec.toNat eq)
    · rw [beq_eq_false_iff_ne.mpr eq, Bool.cond_false] at sure
      exact absurd rfl sure
  · intro sure
    have ne : c ≠ d := by
      intro eq
      rw [eq, beq_self_eq_true, Bool.cond_true] at sure
      exact absurd (show 1#32 = 0#32 from sure) (by decide)
    have ne : c.toNat ≠ d.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    exact ⟨(next ne narrow).1, SineRound.between large low top lo hi' ne narrow⟩

/-- The allowance `2^-bits` as a word. -/
theorem allowance {bits : W} (b1 : 56 ≤ bits.toNat) (b2 : bits.toNat ≤ 100) :
    finite (BitVec.setWidth 64 (1023#32 - bits) <<< 52) ∧
      real64 (BitVec.setWidth 64 (1023#32 - bits) <<< 52) = 2^(-(bits.toNat : ℤ)) := by
  have j : (BitVec.setWidth 64 (1023#32 - bits)).toNat = 1023 - bits.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, show (1023#32).toNat = 1023 from rfl]
    omega
  obtain ⟨f, r⟩ := real64_pow (j := BitVec.setWidth 64 (1023#32 - bits)) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [r, j]
  congr 1
  omega

/-- **The rounding with the test in binary64.** The test takes `2^-bits` of `p.hi` for the error,
and its own rounding errors are small as long as `κ` is small against `2^(53-bits)`. -/
theorem near_right {bits : W} (h : Approx κ (9/10/2^bits.toNat) p V) (κ1 : κ ≤ 1/2^15)
    (κ2 : κ * 2^bits.toNat ≤ 2^49) (b1 : 56 ≤ bits.toNat) (b2 : bits.toNat ≤ 100)
    (lo : 1/2^899 ≤ V) (top : V ≤ 2^1000) : Right V (asif_m64_dd_near p bits) := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  unfold asif_m64_dd_near
  extract_lets e u d
  cases c : deq u d with
  | false =>
    have k0 : (0#32 : W).toInt = 0 := by decide
    have := code_right (k := 0#32) h κ1 b1 b2 lo top (by decide) (by decide) (by
      rw [k0, zpow_zero, one_mul]
      have : (2:ℝ)^1000*2 ≤ 2^1024 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith)
    rwa [k0, zpow_zero, one_mul] at this
  | true =>
    refine ⟨fun _ => ?_, fun h => absurd (show 1#32 = 0#32 from h) (by decide)⟩
    obtain ⟨H, h1, h2, l⟩ := words h V0 κ1 (ratio b1)
    obtain ⟨fb, hb⟩ := allowance b1 b2
    obtain ⟨b, eb⟩ : ∃ b : ℝ, b = 1/2^bits.toNat := ⟨_, rfl⟩
    have hb' : (2:ℝ)^(-(bits.toNat : ℤ)) = b := by rw [eb, zpow_neg, zpow_natCast, one_div]
    have b3 : b ≤ 1/2^56 := by
      rw [eb]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) b1)
    have b0 : 0 < b := by rw [eb]; positivity
    have near := h.near
    rw [abs_of_pos V0, show 9/10/2^bits.toNat*V = 9/10*(V*b) by rw [eb]; ring] at near
    have κb : κ ≤ 2^49*b := by
      rw [eb, mul_one_div, le_div_iff₀ (by positivity)]; exact κ2
    have room : (2:ℝ)^1000*2^2 ≤ 2^1023 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have big {v : ℝ} (h : |v| ≤ 2^2*V) : |v| ≤ 2^1023 := by linarith
    have Hb0 : 0 < real64 p.hi * b := mul_pos H b0
    have Hb : real64 p.hi * b ≤ real64 p.hi * (1/2^56) := by gcongr
    obtain ⟨fe, he⟩ := dmul_pow h.low.1.1 fb hb (big (by
      rw [hb', abs_of_pos Hb0]; linarith)) (.inl (by
      rw [abs_mul, abs_of_pos H, abs_of_pos (show (0:ℝ) < 2^(-(bits.toNat:ℤ)) by positivity)]
      calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-1000:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1/2^899*(1/2) * 2^(-100:ℤ) := by
          rw [show (-1000:ℤ) = -899 + -1 + -100 by norm_num, zpow_add₀ (by norm_num),
            zpow_add₀ (by norm_num), show (-899:ℤ) = -(899:ℕ) by norm_num, zpow_neg, zpow_natCast]
          norm_num
        _ ≤ _ := by
          gcongr
          · linarith
          · norm_num
          · omega))
    rw [hb'] at he
    have fe : finite e := fe
    have he : real64 e = real64 p.hi * b := he
    obtain ⟨u', eu⟩ : ∃ u', u' = dadd p.lo e := ⟨_, rfl⟩
    obtain ⟨d', ed⟩ : ∃ d', d' = dsub p.lo e := ⟨_, rfl⟩
    have uu : u = dadd p.hi u' := by rw [eu]
    have dd : d = dadd p.hi d' := by rw [ed]
    clear_value e u d
    -- The rounded sums of `lo` and the allowance.
    have k1 : κ * real64 p.hi ≤ 2^49*b*real64 p.hi := by gcongr
    have k2 : κ * real64 p.hi ≤ 1/2^15*real64 p.hi := by gcongr
    have a := abs_le.mp l
    have both {v : ℝ} (hv : |v| ≤ κ * real64 p.hi + real64 p.hi * b) :
        |v| ≤ 2^1023 ∧ |v|/2^53 ≤ 1/15*(real64 p.hi * b) ∧ |v| ≤ 1/2^14*real64 p.hi :=
      ⟨big (by linarith), by linarith, by linarith⟩
    obtain ⟨t1, t2, t3⟩ := both (v := real64 p.lo + real64 e) (by
      rw [abs_le, he]; constructor <;> linarith)
    obtain ⟨t4, t5, t6⟩ := both (v := real64 p.lo - real64 e) (by
      rw [abs_le, he]; constructor <;> linarith)
    obtain ⟨fu, su⟩ := dadd_spec h.low.1.2 fe t1
    obtain ⟨fd, sd⟩ := dsub_spec h.low.1.2 fe t4
    rw [← eu] at fu su
    rw [← ed] at fd sd
    have su := abs_le.mp (su.trans t2)
    have sd := abs_le.mp (sd.trans t5)
    have t3 := abs_le.mp t3
    have t6 := abs_le.mp t6
    have near := abs_le.mp near
    have Vb : V*(1-1/2^14)*b ≤ real64 p.hi*b := by gcongr
    have V0' : 0 < V*b := by positivity
    unfold realDD at near
    rw [he] at su sd
    have up : V ≤ real64 p.hi + real64 u' := by linarith
    have down : real64 p.hi + real64 d' ≤ V := by linarith
    have pos : 0 < real64 p.hi + real64 d' := by rw [he] at t6; linarith
    have most : real64 p.hi + real64 u' ≤ 2^2*V := by rw [he] at t3; linarith
    have ru := dadd_rounded h.low.1.1 fu
    have rd := dadd_rounded h.low.1.1 fd
    rw [← uu] at ru
    rw [← dd] at rd
    exact SineRound.same_code ru rd
      (ru.finite (big (by rw [abs_le]; constructor <;> linarith)))
      (rd.finite (big (by rw [abs_le]; constructor <;> linarith))) pos down up c

/-! ## The exact test for the midpoint -/

/-- **The end.** `V` is between the codes `c` and `c+1` and not the midpoint, and `side` is 1
exactly if the midpoint is below `V`. Then `c + side` is the rounding. -/
theorem Right.side {r : Sguess} {side : W} (h : Right V r) (s : r.sure = 0#32)
    (ne : V ≠ cut .binary64 r.c.toNat)
    (hs : side = if cut .binary64 r.c.toNat < V then 1#32 else 0#32) :
    Nearest64 V (r.c + BitVec.setWidth 64 side) := by
  obtain ⟨hc, lo, hi⟩ := h.2 s
  obtain ⟨up, down, -⟩ := nearest_of_side (f := .binary64)
    (hc.trans_eq (by decide +kernel)) lo.le hi.le
  unfold Nearest64
  split at hs <;> rw [hs]
  · rename_i h
    rw [show BitVec.setWidth 64 1#32 = 1#64 from rfl, BitVec.toNat_add,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact up h
  · rename_i h
    rw [show BitVec.setWidth 64 0#32 = 0#64 from rfl, BitVec.add_zero]
    exact down (lt_of_le_of_ne (not_lt.mp h) ne)

variable {c : W64}

/-- The midpoint after any finite code, as the number that `asif_m64_mid` returns. -/
theorem cut_point (hc : c.toNat < 0x7ff0000000000000) :
    2^63 ≤ (asif_m64_mid c).m.toNat ∧ -1138 ≤ (asif_m64_mid c).e.toInt ∧
      (asif_m64_mid c).e.toInt ≤ 970 ∧
      ((asif_m64_mid c).m.toNat : ℝ) * 2^(asif_m64_mid c).e.toInt = cut .binary64 c.toNat :=
  mid_real hc

/-- The midpoint has at most 54 bits, so its integer may lose the last 10. -/
theorem cut_short (hc : c.toNat < 0x7ff0000000000000) :
    2^53 ≤ ((asif_m64_mid c).m >>> 10).toNat ∧ ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
      (((asif_m64_mid c).m >>> 10).toNat : ℝ) * 2^((asif_m64_mid c).e.toInt + 10) =
        cut .binary64 c.toNat ∧
      (c.toNat < 0x4350000000000000 → (asif_m64_mid c).e.toInt + 10 ≤ 0) ∧
      (0x4350000000000000 ≤ c.toNat → 0 < (asif_m64_mid c).e.toInt + 10) := by
  obtain ⟨z, hz, lo, eq, val⟩ := mid_spec hc
  obtain ⟨-, -, -, real⟩ := mid_real hc
  generalize asif_m64_mid c = p at *
  have ml := p.m.isLt
  obtain ⟨t, ht⟩ : ∃ t, t = c.toNat/2^52 - 1 := ⟨_, rfl⟩
  obtain ⟨m, hm, m0, odd⟩ : ∃ m < 2^54, (1 ≤ c.toNat/2^52 → 2^53 ≤ m) ∧
      value (2^52) c.toNat + value (2^52) (c.toNat+1) = m * 2^t := by
    have s := step (n := 2^52) (by norm_num) c.toNat
    have l := Nat.mod_lt c.toNat (show 0 < 2^52 by norm_num)
    refine ⟨2 * ((if c.toNat/2^52 = 0 then 0 else 2^52) + c.toNat % 2^52) + 1, ?_, ?_, ?_⟩
    · split <;> omega
    · intro h; rw [ite_eq_right (by omega)]; omega
    · rw [s, ht]
      unfold value spacing
      ring
  rw [odd, ← ht, Nat.mul_right_comm] at val
  rw [← ht] at eq
  have val := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos t) val
  -- The first bit moves by at least 10, and by 10 for a normal number.
  have z10 : 10 ≤ z := by
    by_contra n
    have : 2^z ≤ 2^9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le hm this (by norm_num)
    omega
  have z11 (h : 1 ≤ c.toNat/2^52) : z ≤ 10 := by
    by_contra n
    have : 2^11 ≤ 2^z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul (m0 h) this
    omega
  have div : 2^10 ∣ p.m.toNat := by
    rw [← val]
    exact (Nat.pow_dvd_pow 2 z10).mul_left m
  have shift : (p.m >>> 10).toNat = p.m.toNat/2^10 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [shift]; omega, by rw [shift]; omega, ?_, fun h => by omega, fun h => by omega⟩
  rw [← real, shift, Nat.cast_div div (by positivity)]
  unfold fixed
  rw [show p.e.toInt + 10 = p.e.toInt + (10:ℕ) by norm_num, zpow_add₀ (by norm_num), zpow_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A midpoint below `2^54` as `ym/2^yk` with `ym = z.m >> 10` and `yk = -10 - z.e`. -/
theorem cut_small (hc : c.toNat < 0x4350000000000000) :
    2^53 ≤ ((asif_m64_mid c).m >>> 10).toNat ∧ ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
      ((-10#32) - (asif_m64_mid c).e).toNat ≤ 1128 ∧
      (((asif_m64_mid c).m >>> 10).toNat : ℝ)/2^((-10#32) - (asif_m64_mid c).e).toNat =
        cut .binary64 c.toNat := by
  obtain ⟨m1, m2, real, small, -⟩ := cut_short (c := c) (by omega)
  obtain ⟨-, e1, -, -⟩ := mid_real (c := c) (by omega)
  have small := small hc
  generalize asif_m64_mid c = p at *
  have count : ((((-10#32) - p.e).toNat : ℕ) : ℤ) = -10 - p.e.toInt := by
    have := BitVec.toInt_eq_toNat_cond p.e
    rw [BitVec.toNat_sub, show (-10#32 : W).toNat = 2^32 - 10 from by decide]
    have := p.e.isLt
    split at * <;> omega
  refine ⟨m1, m2, by omega, ?_⟩
  rw [← real, show p.e.toInt + 10 = -(((-10#32) - p.e).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

/-- A midpoint above `2^54` as `ym*2^yk` with `ym = z.m >> 10` and `yk = z.e + 10`. -/
theorem cut_large (lo : 0x4350000000000000 ≤ c.toNat) (hc : c.toNat < 0x7ff0000000000000) :
    2^53 ≤ ((asif_m64_mid c).m >>> 10).toNat ∧ ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
      0 < ((asif_m64_mid c).e + 10#32).toNat ∧ ((asif_m64_mid c).e + 10#32).toNat ≤ 980 ∧
      (((asif_m64_mid c).m >>> 10).toNat : ℝ) * 2^((asif_m64_mid c).e + 10#32).toNat =
        cut .binary64 c.toNat := by
  obtain ⟨m1, m2, real, -, large⟩ := cut_short hc
  obtain ⟨-, -, e2, -⟩ := mid_real hc
  have large := large lo
  generalize asif_m64_mid c = p at *
  have count : (((p.e + 10#32).toNat : ℕ) : ℤ) = p.e.toInt + 10 := by
    have := BitVec.toInt_eq_toNat_cond p.e
    rw [BitVec.toNat_add, show (10#32 : W).toNat = 10 from rfl]
    have := p.e.isLt
    split at * <;> omega
  refine ⟨m1, m2, by omega, by omega, ?_⟩
  rw [← real, ← count, zpow_natCast]

end AsIfReal.Math64.DdRound
