import AsIfReal.Math64.Round
import AsIfReal.Math64.Rounded
import AsIfReal.Math64.Exact
import AsIf.Math64.Source.TrigCore

/-!
**The rounding step of `sinpi`, `cospi`, `sin` and `cos`.** From a pair of doubles close to a number
`V`, `asif_m64_sine_round` (`sine_round`) and `asif_m64_sine_hard` (`sine_hard`) return the rounding
of `V`, or say that they are not sure. Then `V` lies between the numbers with the codes `c` and
`c + 1`, and the side of the midpoint between them decides: `sine_side`.
-/

namespace AsIfReal.Math64.SineRound
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- What the step needs from the pair. The code takes `2^-66` of the result for the error. The sum
of that and `p.lo` has a rounding error below `2^-69.3` of the result, which leaves
`9/10 * 2^-66`. -/
structure Close (p : Sdd) (V : ℝ) : Prop where
  finite : finiteDD p
  small : |real64 p.lo| ≤ V * (12/10^6)
  near : |realDD p - V| ≤ V * (9/10/2^66)

/-- A result of the step is right. If it is not sure, `V` is strictly between two neighbors, and the
first of them is below 1. -/
def Right (V : ℝ) (r : Sguess) : Prop :=
  (r.sure ≠ 0#32 → Nearest64 V r.c) ∧
  (r.sure = 0#32 → r.c.toNat < 0x3ff0000000000000 ∧ point .binary64 r.c.toNat < V ∧
    V < point .binary64 (r.c.toNat + 1))

/-! The test in binary64. -/

/-- Two sums with one rounding give the rounding of every number between them. -/
theorem same_code {a b V : ℝ} {u d : W64} (ru : Rounded64 a u) (rd : Rounded64 b d) (fu : finite u)
    (fd : finite d) (pos : 0 < b) (lo : b ≤ V) (hi : V ≤ a) (eq : deq u d = true) :
    Nearest64 V u := by
  have pa : 0 < a := pos.trans_le (lo.trans hi)
  have su := ru.pos pa
  have sd := rd.pos pos
  have nu := ru.near
  have nd := rd.near
  rw [abs_of_pos pa, Nat.mod_eq_of_lt su] at nu
  rw [abs_of_pos pos, Nat.mod_eq_of_lt sd] at nd
  have eq := (deq_iff fu fd).mp eq
  rw [real64_pos su, real64_pos sd] at eq
  have same : d.toNat = u.toNat := by
    rcases Nat.lt_trichotomy d.toNat u.toNat with l | l | l
    · have := point_lt (f := .binary64) l; linarith
    · exact l
    · have := point_lt (f := .binary64) l; linarith
  rw [same] at nd
  exact nd.between nu lo hi

variable {p : Sdd} {V : ℝ}

/-- The ends of the test are on both sides of `V`. -/
theorem fast_spec (h : Close p V) (lo : 1/2^65 ≤ V) (hi : V ≤ 1)
    (eq : deq (dadd p.hi (dadd p.lo (dmul p.hi 0x3bd0000000000000#64)))
      (dadd p.hi (dsub p.lo (dmul p.hi 0x3bd0000000000000#64))) = true) :
    Nearest64 V (dadd p.hi (dadd p.lo (dmul p.hi 0x3bd0000000000000#64))) := by
  obtain ⟨⟨fh, fl⟩, small, near⟩ := h
  unfold realDD at near
  have big {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2^1023 := by
    have : (2:ℝ)^2 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  have s := abs_le.mp small
  have n := abs_le.mp near
  have h1 : V*0.99998 ≤ real64 p.hi := by norm_num at s n ⊢; linarith
  have h2 : real64 p.hi ≤ V*1.00002 := by norm_num at s n ⊢; linarith
  have a0 : |real64 p.hi| ≤ 1.1 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨fe, he⟩ := dmul_pow fh (b := 0x3bd0000000000000#64) (e := -66)
    (by unfold Float64.finite; decide)
    (by rw [(real64_power (b := 957) (by decide) (by norm_num) (by norm_num)).2]; norm_num)
    (big (by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^(-66:ℤ) by positivity)]
      calc |real64 p.hi| * 2^(-66:ℤ) ≤ 1.1 * 2^(-66:ℤ) := by gcongr
        _ ≤ 4 := by norm_num))
    (.inl (by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^(-66:ℤ) by positivity),
        abs_of_nonneg (by norm_num at h1; linarith)]
      calc (2:ℝ)^(-1022:ℤ) ≤ 2^(-132:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1/2^66 * 2^(-66:ℤ) := by norm_num
        _ ≤ _ := by gcongr; norm_num at h1 lo ⊢; linarith))
  rw [show (2:ℝ)^(-66:ℤ) = 1/2^66 by norm_num] at he
  generalize dmul p.hi 0x3bd0000000000000#64 = E at *
  have t : tiny ≤ V/2^200 := (tiny_le (k := 300) (by norm_num)).trans (by
    norm_num at lo ⊢; linarith)
  -- The rounded sum of `lo` and the allowance.
  have low {y : W64} {v : ℝ} (r : Rounded64 v y) (hv : |v| ≤ V*(121/10^7)) : finite y ∧
      |real64 y - v| ≤ V*(1345/10^24) := by
    have f := r.finite (big (hv.trans (by norm_num; linarith)))
    refine ⟨f, (r.error f).trans ?_⟩
    norm_num at hv t ⊢
    linarith
  obtain ⟨fa, a⟩ := low (dadd_rounded fl fe) (by
    rw [he, abs_le]; constructor <;> norm_num at * <;> linarith)
  obtain ⟨fb, b⟩ := low (dsub_rounded fl fe) (by
    rw [he, abs_le]; constructor <;> norm_num at * <;> linarith)
  rw [he] at a b
  generalize dadd p.lo E = x at *
  generalize dsub p.lo E = y at *
  have a := abs_le.mp a
  have b := abs_le.mp b
  have up : V ≤ real64 p.hi + real64 x := by norm_num at a n h1 ⊢; linarith
  have down : real64 p.hi + real64 y ≤ V := by norm_num at b n h1 ⊢; linarith
  have pos : 0 < real64 p.hi + real64 y := by norm_num at b s h1 h2 ⊢; linarith
  have top : real64 p.hi + real64 x ≤ 4 := by norm_num at a s h1 h2 ⊢; linarith
  have ru := dadd_rounded fh fa
  have rd := dadd_rounded fh fb
  exact same_code ru rd (ru.finite (big (by rw [abs_le]; constructor <;> linarith)))
    (rd.finite (big (by rw [abs_le]; constructor <;> linarith))) pos down up eq

/-! The test in integers. -/

/-- The integers on both sides of `V`. -/
theorem enclose {v : ℕ} {e : ℤ} {S V : ℝ} (big : 2^112 ≤ v) (fix : |fixed v e - S| < 2^e)
    (near : |S - V| ≤ V * (9/10/2^66)) :
    fixed (v - v/2^66) e < V ∧ V < fixed (v + v/2^66) e ∧
      fixed (v + v/2^66) e ≤ V * (1 + 1/2^60) := by
  have p : (0:ℝ) < 2^e := by positivity
  have big : (2:ℝ)^112 ≤ v := by exact_mod_cast big
  have e1 : ((v/2^66 : ℕ) : ℝ) ≤ v/2^66 := by exact_mod_cast Nat.cast_div_le (α := ℝ)
  have e2 : (v:ℝ)/2^66 - 1 ≤ ((v/2^66 : ℕ) : ℝ) := by
    have : v < (v/2^66 + 1) * 2^66 := by omega
    have : (v:ℝ) < (((v/2^66 : ℕ) : ℝ) + 1) * 2^66 := by exact_mod_cast this
    have := (div_lt_iff₀ (by positivity)).mpr this
    linarith
  unfold fixed at *
  rw [Nat.cast_sub (Nat.div_le_self _ _), Nat.cast_add, sub_mul, add_mul]
  generalize ((v/2^66 : ℕ) : ℝ) = E at *
  have big := mul_le_mul_of_nonneg_right big p.le
  have e1 := mul_le_mul_of_nonneg_right e1 p.le
  have e2 := mul_le_mul_of_nonneg_right e2 p.le
  rw [div_mul_eq_mul_div] at e1
  rw [sub_mul, div_mul_eq_mul_div] at e2
  generalize (2:ℝ)^e = u at *
  generalize (v:ℝ) * u = x at *
  generalize E * u = w at *
  have fix := abs_lt.mp fix
  have near := abs_le.mp near
  norm_num at *
  refine ⟨by linarith, by linarith, by linarith⟩

/-- If the codes of both ends are different, the number is between two neighbors. -/
theorem between {v w : W128} {e : W} {x : ℝ} (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + w.toNat.log2 < 1024) (lo : fixed v.toNat e.toInt < x)
    (hi : x < fixed w.toNat e.toInt)
    (ne : (asif_m64_nearest v e).toNat ≠ (asif_m64_nearest w e).toNat)
    (narrow : (w.toNat - v.toNat) * 2^54 ≤ v.toNat) :
    point .binary64 (asif_m64_nearest v e).toNat < x ∧
      x < point .binary64 ((asif_m64_nearest v e).toNat + 1) := by
  have two : (0:ℝ) < (2:ℝ)^e.toInt := by positivity
  have vw : v.toNat < w.toNat := by
    have := lo.trans hi
    unfold fixed at this
    exact_mod_cast lt_of_mul_lt_mul_right this two.le
  have logs : v.toNat.log2 ≤ w.toNat.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right vw.le
  obtain ⟨f, hf⟩ : ∃ f, f = Format.binary64 := ⟨_, rfl⟩
  obtain ⟨bv, v1, v2⟩ := halves_real hf hv he (by omega)
  obtain ⟨bw, w1, w2⟩ := halves_real (v := w) hf (by omega) he top
  have nv := nearest_eq bv
  have nw := nearest_eq bw
  have small : (fixed w.toNat e.toInt - fixed v.toNat e.toInt) * (4*f.n : ℕ) ≤
      fixed v.toNat e.toInt := by
    rw [show 4*f.n = 2^54 by rw [hf]; rfl]
    unfold fixed
    have : ((w.toNat:ℝ) - v.toNat) * (2^54 : ℕ) ≤ v.toNat := by
      rw [← Nat.cast_sub vw.le]
      exact_mod_cast narrow
    calc _ = ((w.toNat:ℝ) - v.toNat) * (2^54 : ℕ) * 2^e.toInt := by ring
      _ ≤ _ := by gcongr
  rw [← hf]
  generalize (asif_m64_halves v e).toNat = a at *
  generalize (asif_m64_halves w e).toNat = b at *
  generalize (asif_m64_nearest v e).toNat = c at *
  generalize (asif_m64_nearest w e).toNat = d at *
  have order : a < b + 1 := lt_of_half (v1.trans_lt ((lo.trans hi).trans w2))
  have near : b ≤ a + 1 := half_near v2 w1 small
  have ea : a = 2*c := by omega
  have eb : b + 1 = 2*(c + 1) := by omega
  rw [← half_even, ← half_even, ← ea, ← eb]
  exact ⟨v1.trans_lt lo, hi.trans w2⟩

/-- A code whose number is below 1. -/
theorem below_one {c : ℕ} (h : point .binary64 c < 1) : c < 0x3ff0000000000000 := by
  by_contra n
  have := point_le (f := .binary64) (not_lt.mp n)
  obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide) (by norm_num)
    (by norm_num)
  rw [real64_pos (by decide), show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at o
  rw [o] at this
  norm_num at this
  linarith

/-- **The rounding through integers.** The pair is close to `V`, and the result is that of
`2^k * V`, which may be subnormal. -/
theorem sine_hard {k : W} (h : Close p V) (lo : 1/2^899 ≤ V) (k1 : -1000 ≤ k.toInt)
    (k2 : k.toInt ≤ 0) (hi : 2^k.toInt * V ≤ 1) :
    Right (2^k.toInt * V) (asif_m64_sine_hard p k) := by
  obtain ⟨⟨fh, fl⟩, small, near⟩ := h
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
  have two : (0:ℝ) < 2^k.toInt := by positivity
  have V1 : V ≤ 2^1000 := by
    have : (2:ℝ)^(-1000:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) k1
    have := (mul_le_mul_of_nonneg_right this V0.le).trans hi
    rwa [zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one, ← Nat.cast_ofNat (n := 1000),
      zpow_natCast] at this
  have s := abs_le.mp small
  have n := abs_le.mp near
  unfold realDD at n
  have h1 : V*0.99998 ≤ real64 p.hi := by norm_num at s n ⊢; linarith
  have h2 : real64 p.hi ≤ V*1.00002 := by norm_num at s n ⊢; linarith
  have big {v : ℝ} (h : |v| ≤ V*1.00002) : |v| ≤ 2^1020 := by
    have : (2:ℝ)^1000 * 2 ≤ 2^1020 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    norm_num at h; linarith
  have a0 : |real64 p.hi| = real64 p.hi := abs_of_nonneg (by norm_num at h1; linarith)
  obtain ⟨⟨fs, fs'⟩, -, s1, s2⟩ := fast_two_sum fh fl (big (by rw [a0]; exact h2))
    (big (small.trans (by norm_num; linarith)))
    (.inl (by rw [a0]; norm_num at small h1; linarith))
  change |realDD p - V| ≤ _ at near
  rw [show real64 p.hi + real64 p.lo = realDD p from rfl] at s1 s2
  rw [← s1] at near s2
  unfold asif_m64_sine_hard
  extract_lets q f e c d
  change finite q.hi at fs
  change finite q.lo at fs'
  change |realDD q - V| ≤ _ at near
  change |real64 q.lo| ≤ |realDD q|/2^53 at s2
  clear_value q
  have n := abs_le.mp near
  have Q0 : 0 ≤ realDD q := by norm_num at n; linarith
  rw [abs_of_nonneg Q0] at s2
  have b := abs_le.mp s2
  unfold realDD at n b near s2
  obtain ⟨v1, v2, e1, e2, fix⟩ := to_fix_real fs fs' (by
      have : (2:ℝ)^(-900:ℤ) = 1/2^899 * (1/2) := by
        rw [show (-900:ℤ) = -(899:ℕ) + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg,
          zpow_natCast]
        norm_num
      rw [this]
      generalize (1:ℝ)/2^899 = z at *
      norm_num at n b ⊢; linarith) (by
      norm_num at n b s2 ⊢
      linarith)
  change 2^112 ≤ f.v.toNat at v1
  change f.v.toNat < 2^115 at v2
  change -1036 ≤ f.e.toInt at e1
  change f.e.toInt ≤ 910 at e2
  change |fixed f.v.toNat f.e.toInt - _| < 2^f.e.toInt at fix
  clear_value f
  obtain ⟨c1, c2, c3⟩ := enclose v1 fix near
  have en : e.toNat = f.v.toNat/2^66 := by
    simp only [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have w1 : (f.v - e).toNat = f.v.toNat - f.v.toNat/2^66 := by
    rw [BitVec.toNat_sub, en]; omega
  have w2 : (f.v + e).toNat = f.v.toNat + f.v.toNat/2^66 := by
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
    have lim : fixed (f.v + e).toNat (f.e + k).toInt < 2^(1:ℤ) := by
      rw [w2, move]
      calc _ ≤ 2^k.toInt * (V * (1 + 1/2^60)) := mul_le_mul_of_nonneg_left c3 two.le
        _ = 2^k.toInt * V * (1 + 1/2^60) := by ring
        _ ≤ 1 * (1 + 1/2^60) := by gcongr
        _ < _ := by norm_num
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
  have cases := (nearest_cases large low top lo hi').1
  constructor
  · intro sure
    by_cases eq : c = d
    · exact cases (congrArg BitVec.toNat eq)
    · rw [beq_eq_false_iff_ne.mpr eq, Bool.cond_false] at sure
      exact absurd rfl sure
  · intro sure
    have ne : c ≠ d := by
      intro eq
      rw [eq, beq_self_eq_true, Bool.cond_true] at sure
      exact absurd (show 1#32 = 0#32 from sure) (by decide)
    obtain ⟨l, r⟩ := between large low top lo hi' (fun h => ne (BitVec.eq_of_toNat_eq h))
      (by rw [w1, w2]; omega)
    exact ⟨below_one (l.trans_le hi), l, r⟩

/-- **The rounding with the test in binary64.** -/
theorem sine_round (h : Close p V) (lo : 1/2^65 ≤ V) (hi : V ≤ 1) :
    Right V (asif_m64_sine_round p) := by
  unfold asif_m64_sine_round
  extract_lets e u d
  cases c : deq u d with
  | false =>
    have k0 : (0#32 : W).toInt = 0 := by decide
    have := sine_hard (k := 0#32) h
      ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans lo)
      (by decide) (by decide) (by rw [k0, zpow_zero, one_mul]; exact hi)
    rwa [k0, zpow_zero, one_mul] at this
  | true =>
    exact ⟨fun _ => fast_spec h lo hi c, fun h => absurd (show 1#32 = 0#32 from h) (by decide)⟩

/-! The end of the four functions. -/

/-- The number of bits after the point fits in 11 bits, so the mask of the program changes nothing. -/
theorem mid_mask {c : W64} (hc : c.toNat < 0x3ff0000000000000) :
    ((-10#32) - (asif_m64_mid c).e) &&& 2047#32 = (-10#32) - (asif_m64_mid c).e := by
  obtain ⟨z, hz, -, eq, -⟩ := mid_spec (c := c) (by omega)
  obtain ⟨-, low, -, -⟩ := mid_real (c := c) (by omega)
  generalize asif_m64_mid c = p at *
  have count : ((((-10#32) - p.e).toNat : ℕ) : ℤ) = -10 - p.e.toInt := by
    have := BitVec.toInt_eq_toNat_cond p.e
    rw [BitVec.toNat_sub, show (-10#32 : W).toNat = 2^32 - 10 from by decide]
    have := p.e.isLt
    split at * <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (2047#32).toNat = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- The midpoint after `c`, as the arguments `z.m >> 10` and `-10 - z.e` of the exact step. The
shift loses nothing. -/
theorem mid_args {c : W64} (hc : c.toNat < 0x3ff0000000000000) :
    ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
    (((asif_m64_mid c).m >>> 10).toNat : ℝ)/2^((-10#32) - (asif_m64_mid c).e).toNat =
      cut .binary64 c.toNat := by
  obtain ⟨z, hz, lo, eq, val⟩ := mid_spec (c := c) (by omega)
  obtain ⟨-, -, -, real⟩ := mid_real (c := c) (by omega)
  generalize asif_m64_mid c = p at *
  have ml := p.m.isLt
  obtain ⟨t, ht⟩ : ∃ t, t = c.toNat/2^52 - 1 := ⟨_, rfl⟩
  obtain ⟨m, hm, odd⟩ : ∃ m < 2^54, value (2^52) c.toNat + value (2^52) (c.toNat+1) = m * 2^t := by
    have s := step (n := 2^52) (by norm_num) c.toNat
    have l := Nat.mod_lt c.toNat (show 0 < 2^52 by norm_num)
    refine ⟨2 * ((if c.toNat/2^52 = 0 then 0 else 2^52) + c.toNat % 2^52) + 1, ?_, ?_⟩
    · split <;> omega
    · rw [s, ht]
      unfold value spacing
      ring
  rw [odd, ← ht, Nat.mul_right_comm] at val
  rw [← ht] at eq
  have val := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos t) val
  -- The midpoint has at most 54 bits, so its first bit moves by at least 10.
  have z10 : 10 ≤ z := by
    by_contra n
    have : 2^z ≤ 2^9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le hm this (by norm_num)
    omega
  have div : 2^10 ∣ p.m.toNat := by
    rw [← val]
    exact (Nat.pow_dvd_pow 2 z10).mul_left m
  have shift : (p.m >>> 10).toNat = p.m.toNat/2^10 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have count : ((((-10#32) - p.e).toNat : ℕ) : ℤ) = -10 - p.e.toInt := by
    have := BitVec.toInt_eq_toNat_cond p.e
    rw [BitVec.toNat_sub, show (-10#32 : W).toNat = 2^32 - 10 from by decide]
    have := p.e.isLt
    split at * <;> omega
  refine ⟨by rw [shift]; omega, ?_⟩
  rw [← real, shift, Nat.cast_div div (by positivity)]
  unfold fixed
  rw [show p.e.toInt = -(10:ℕ) + -(((-10#32) - p.e).toNat : ℤ) by omega,
    zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

/-- **The end.** `V` is between the codes `c` and `c+1`, and `side` is 1 exactly if the midpoint is
below `V`. Then `c + side` is the rounding. -/
theorem sine_side {c : W64} {side : W} (hc : c.toNat < 0x3ff0000000000000)
    (lo : point .binary64 c.toNat < V) (hi : V < point .binary64 (c.toNat + 1))
    (ne : V ≠ cut .binary64 c.toNat)
    (hs : side = if (((asif_m64_mid c).m >>> 10).toNat : ℝ) /
      2^((-10#32) - (asif_m64_mid c).e).toNat < V then 1#32 else 0#32) :
    Nearest64 V (c + BitVec.setWidth 64 side) := by
  obtain ⟨up, down, -⟩ := nearest_of_side (f := .binary64)
    (hc.trans (by decide +kernel)) lo.le hi.le
  rw [(mid_args hc).2] at hs
  unfold Nearest64
  split at hs <;> rw [hs]
  · rename_i h
    rw [show BitVec.setWidth 64 1#32 = 1#64 from rfl, BitVec.toNat_add,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact up h
  · rename_i h
    rw [show BitVec.setWidth 64 0#32 = 0#64 from rfl, BitVec.add_zero]
    exact down (lt_of_le_of_ne (not_lt.mp h) ne)

end AsIfReal.Math64.SineRound
