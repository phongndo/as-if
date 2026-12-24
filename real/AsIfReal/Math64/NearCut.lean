import AsIfReal.Math64.DdRound

/-!
**Where `asif_m64_dd_near` is not sure**, the midpoint after its code is close to the number:
`near_cut`. So the exact step never sees a midpoint that is far above the number. For angles below
`π` this keeps the midpoint below `π` as well: `cut_below_pi`. The largest double below `π` needs
this, because the midpoint after it is above `π`.
-/

namespace AsIfReal.Math64.NearCut
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 DdRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {p : Sdd} {V κ : ℝ}

/-- Two different codes have a midpoint between them that the upper end of the interval reaches. -/
theorem cut_reached {v w : W128} {e : W} (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + w.toNat.log2 < 1024) (vw : v.toNat ≤ w.toNat)
    (ne : asif_m64_nearest v e ≠ asif_m64_nearest w e) :
    cut .binary64 (asif_m64_nearest v e).toNat ≤ fixed w.toNat e.toInt := by
  have logs : v.toNat.log2 ≤ w.toNat.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right vw
  obtain ⟨f, hf⟩ : ∃ f, f = Format.binary64 := ⟨_, rfl⟩
  obtain ⟨bv, v1, -⟩ := halves_real hf hv he (by omega)
  obtain ⟨bw, w1, w2⟩ := halves_real (v := w) hf (by omega) he top
  have nv := nearest_eq bv
  have nw := nearest_eq bw
  have ne : (asif_m64_nearest v e).toNat ≠ (asif_m64_nearest w e).toNat :=
    fun h => ne (BitVec.eq_of_toNat_eq h)
  have mono : fixed v.toNat e.toInt ≤ fixed w.toNat e.toInt := by unfold fixed; gcongr
  have order := lt_of_half (v1.trans_lt (mono.trans_lt w2))
  rw [← hf, ← half_odd]
  exact (half_le (by omega)).trans w1

/-- The ends of the interval of `asif_m64_dd_code` for a number `V`. -/
theorem ends {bits : W} (h : Approx κ (9/10/2^bits.toNat) p V) (κ1 : κ ≤ 1/2^15)
    (b1 : 56 ≤ bits.toNat) (b2 : bits.toNat ≤ 100) (lo : 1/2^899 ≤ V) (top : V ≤ 2^1000) :
    ∃ (v w : W128) (e : W), 2^64 ≤ v.toNat ∧ v.toNat ≤ w.toNat ∧ -2^30 ≤ e.toInt ∧
      e.toInt + w.toNat.log2 < 1024 ∧ fixed w.toNat e.toInt ≤ V * (1 + 1/2^55) ∧
      asif_m64_dd_code p 0#32 bits = ⟨asif_m64_nearest v e,
        cond (asif_m64_nearest v e == asif_m64_nearest w e) 1#32 0#32⟩ := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) lo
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
  change |fixed f.v.toNat f.e.toInt - _| < 2^f.e.toInt at fix
  obtain ⟨-, -, c3⟩ := enclose (n := N) rfl b1 b2 v1 fix (near.trans (le_of_eq (by ring)))
  have en : e.toNat = f.v.toNat/2^N := by
    simp only [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hN]
  have cut56 : f.v.toNat/2^N ≤ f.v.toNat/2^56 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) b1) (by norm_num)
  have e3 : f.e + 0#32 = f.e := BitVec.add_zero _
  have w1 : (f.v - e).toNat = f.v.toNat - f.v.toNat/2^N := by
    rw [BitVec.toNat_sub, en]; omega
  have w2 : (f.v + e).toNat = f.v.toNat + f.v.toNat/2^N := by
    rw [BitVec.toNat_add, en]; omega
  refine ⟨f.v - e, f.v + e, f.e, by rw [w1]; omega, by rw [w1, w2]; omega, by omega, ?_,
    by rw [w2]; exact c3, by simp only [c, d, e3]⟩
  have lim : fixed (f.v + e).toNat f.e.toInt < 2^(1024:ℤ) := by
    rw [w2]
    calc _ ≤ V * (1 + 1/2^55) := c3
      _ ≤ 2^1000 * 2 := by gcongr; norm_num
      _ = 2^1001 := (pow_succ _ _).symm
      _ < 2^1024 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ = _ := by rw [← zpow_natCast]; rfl
  have nz : (f.v + e).toNat ≠ 0 := by rw [w2]; omega
  generalize (f.v + e).toNat = w at *
  have l : (2:ℝ)^w.log2 ≤ w := by
    rw [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.log2_self_le nz)
  have q : (0:ℝ) < 2^f.e.toInt := by positivity
  have := (mul_le_mul_of_nonneg_right l q.le).trans_lt lim
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at this
  have := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this
  omega

/-- **Not sure means close to the midpoint.** The hypotheses are those of `near_right`. -/
theorem near_cut {bits : W} (h : Approx κ (9/10/2^bits.toNat) p V) (κ1 : κ ≤ 1/2^15)
    (b1 : 56 ≤ bits.toNat) (b2 : bits.toNat ≤ 100) (lo : 1/2^899 ≤ V) (top : V ≤ 2^1000)
    (s : (asif_m64_dd_near p bits).sure = 0#32) :
    cut .binary64 (asif_m64_dd_near p bits).c.toNat ≤ V * (1 + 1/2^55) := by
  obtain ⟨v, w, e, hv, vw, he, ht, hw, eq⟩ := ends h κ1 b1 b2 lo top
  unfold asif_m64_dd_near at s ⊢
  dsimp only at s ⊢
  generalize deq (dadd p.hi (dadd p.lo _)) _ = t at s ⊢
  cases t with
  | true => exact absurd (show 1#32 = 0#32 from s) (by decide)
  | false =>
    rw [Bool.cond_false, eq] at s ⊢
    refine (cut_reached hv he ht vw fun same => ?_).trans hw
    rw [same, beq_self_eq_true, Bool.cond_true] at s
    exact absurd (show 1#32 = 0#32 from s) (by decide)

end AsIfReal.Math64.NearCut
