import AsIfReal.Math64.Atan2Ends
import AsIfReal.Math64.Atan2Quotient
import AsIfReal.Math64.AtanNear
import AsIfReal.Math64.AtanPoint

/-!
**The four paths of `asif_m64_atan2_angle`**: `angle_spec`. The function gives the rounded angle of
the point `(d, m*2^k)` or `(-d, m*2^k)`, for every exponent `k`.
-/

namespace AsIfReal.Math64.Atan2Paths
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real TrigSide
open Atan2 (angleOf_scale arctan_ge bit_word)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The word with the exponent field `e` below that of the first bit of `m`. -/
theorem scaled_word {w m : W64} {e : ℕ} (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53) (he : e ≤ 2045)
    (h : w.toNat = e*2^52 + m.toNat) : finite w ∧ real64 w = m.toNat * 2^((e:ℤ) - 1074) := by
  constructor
  · change w.toNat % 2^63 < 0x7ff0000000000000
    omega
  · rw [real64_normal (by omega) (by omega), show w.toNat/2^52 = e + 1 by omega,
      show 2^52 + w.toNat % 2^52 = m.toNat by omega]
    congr 2
    push_cast
    ring

/-- The two words of the C code on the usual path. -/
theorem point_words {m d : W64} {k : W} (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53)
    (d0 : 2^52 ≤ d.toNat) (d1 : d.toNat < 2^53) (k0 : -61 ≤ k.toInt) (k1 : k.toInt ≤ 60) :
    (finite (m + (BitVec.signExtend 64 (k + 1022#32) <<< 52)) ∧
      real64 (m + (BitVec.signExtend 64 (k + 1022#32) <<< 52)) =
        2^(-52:ℤ) * (m.toNat * 2^k.toInt)) ∧
    finite (d + 0x3fe0000000000000#64) ∧
      real64 (d + 0x3fe0000000000000#64) = 2^(-52:ℤ) * d.toNat := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  have ki : (k + 1022#32).toInt = k.toInt + 1022 := by
    rw [BitVec.toInt_add, show (1022#32).toInt = 1022 from rfl, Int.bmod_def]
    omega
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e:ℤ) = k.toInt + 1022 := ⟨(k.toInt + 1022).toNat, by omega⟩
  have kn : (k + 1022#32).toNat = e := by
    have := (k + 1022#32).isLt
    rw [BitVec.toInt_eq_toNat_cond] at ki
    split at ki <;> omega
  have ext : (BitVec.signExtend 64 (k + 1022#32)).toNat = e := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_toInt, ki, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, kn]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · obtain ⟨f, v⟩ := scaled_word (e := e) (w := m + (BitVec.signExtend 64 (k + 1022#32) <<< 52))
      m0 m1 (by omega) (by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, ext, Nat.shiftLeft_eq]
        omega)
    refine ⟨f, ?_⟩
    rw [v, mul_left_comm, ← zpow_add₀ two]
    congr 2
    omega
  · obtain ⟨f, v⟩ := scaled_word (e := 1022) (w := d + 0x3fe0000000000000#64) d0 d1 (by norm_num)
      (by rw [BitVec.toNat_add, show (0x3fe0000000000000#64).toNat = 1022*2^52 from rfl]; omega)
    refine ⟨f, ?_⟩
    rw [v, mul_comm]
    norm_num

/-- The angle on the usual path is not small. -/
theorem angle_ge {m d : W64} {k : ℤ} (m0 : 2^52 ≤ m.toNat) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) (k0 : -61 ≤ k) (l : Bool) :
    1/2^63 ≤ angleOf l ((m.toNat:ℝ)*2^k) d.toNat := by
  have M0 : (2:ℝ)^52 ≤ m.toNat := by exact_mod_cast m0
  have D0 : (0:ℝ) < d.toNat := by exact_mod_cast (show 0 < d.toNat by omega)
  have D1 : (d.toNat:ℝ) ≤ 2^53 := by exact_mod_cast d1.le
  have K : (2:ℝ)^(-61:ℤ) ≤ 2^k := zpow_le_zpow_right₀ (by norm_num) k0
  have q : 1/2^62 ≤ (m.toNat:ℝ)*2^k/d.toNat := by
    rw [le_div_iff₀ D0]
    calc 1/2^62*(d.toNat:ℝ) ≤ 1/2^62*2^53 := by gcongr
      _ = 2^52*2^(-61:ℤ) := by norm_num
      _ ≤ _ := by gcongr
  have a := arctan_strictMono.monotone q
  have a := (arctan_ge (x := 1/2^62) (by positivity) (by norm_num)).trans a
  have t := arctan_lt_pi_div_two ((m.toNat:ℝ)*2^k/d.toNat)
  have p := pi_gt_three
  unfold angleOf
  cases l
  · rw [Bool.cond_false]
    norm_num at a ⊢
    linarith
  · rw [Bool.cond_true]
    norm_num at t ⊢
    linarith

/-- The coordinates of the point satisfy what `atan_core_spec` asks for. -/
theorem ranges {B D : ℝ} (B0 : (2:ℝ)^52*2^(-61:ℤ) ≤ B) (B1 : B ≤ 2^53*2^(60:ℤ)) (D0 : 2^52 ≤ D)
    (D1 : D ≤ 2^53) : Mid (2^(-52:ℤ)*B) ∧ Mid (2^(-52:ℤ)*D) ∧
      2^(-52:ℤ)*D ≤ 2^64*(2^(-52:ℤ)*B) ∧ 2^(-52:ℤ)*B ≤ 2^64*(2^(-52:ℤ)*D) := by
  have b : 0 ≤ B := le_trans (by positivity) B0
  have d : 0 ≤ D := le_trans (by positivity) D0
  unfold Mid
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  norm_num at B0 B1 D0 D1 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

-- Lean must not evaluate the floating-point steps.
attribute [local irreducible] asif_m64_atan_core asif_m64_dd_near asif_m64_atan2_near
  asif_m64_atan2_tiny

variable {m d : W64} {k : W}

/-- The usual path, with the exact step if the first try is not sure. -/
theorem middle_spec (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) (k0 : -61 ≤ k.toInt) (k1 : k.toInt ≤ 60) (l : Bool) {p : Sdd}
    (hp : p = asif_m64_atan_core ⟨m + (BitVec.signExtend 64 (k + 1022#32) <<< 52), 0#64⟩
      ⟨d + 0x3fe0000000000000#64, 0#64⟩ (bit l)) :
    ∃ r, Nearest64 (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) r ∧
      ((asif_m64_dd_near p 67#32).sure ≠ 0#32 → (asif_m64_dd_near p 67#32).c = r) ∧
      ((asif_m64_dd_near p 67#32).sure = 0#32 →
        (∀ fuel s, asif_m64_atan2_near fuel m d k (bit l) (asif_m64_dd_near p 67#32).c = some s →
          s = r) ∧ ∃ enough, ∀ fuel, enough ≤ fuel →
            asif_m64_atan2_near fuel m d k (bit l) (asif_m64_dd_near p 67#32).c = some r) := by
  obtain ⟨⟨fv, ev⟩, fu, eu⟩ := point_words m0 m1 d0 d1 k0 k1
  have M0 : (2:ℝ)^52 ≤ m.toNat := by exact_mod_cast m0
  have M1 : (m.toNat:ℝ) ≤ 2^53 := by exact_mod_cast m1.le
  have D0 : (2:ℝ)^52 ≤ d.toNat := by exact_mod_cast d0
  have D1 : (d.toNat:ℝ) ≤ 2^53 := by exact_mod_cast d1.le
  have K0 : (2:ℝ)^(-61:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) k0
  have K1 : (2:ℝ)^k.toInt ≤ 2^(60:ℤ) := zpow_le_zpow_right₀ (by norm_num) k1
  have B0 : (2:ℝ)^52*2^(-61:ℤ) ≤ m.toNat*2^k.toInt := by gcongr
  have B1 : (m.toNat:ℝ)*2^k.toInt ≤ 2^53*2^(60:ℤ) := by gcongr
  have low := angle_ge m0 d0 d1 k0 l
  have high := (angleOf_mem (b := (m.toNat:ℝ)*2^k.toInt) (a := d.toNat)
    (lt_of_lt_of_le (by positivity) B0) (lt_of_lt_of_le (by positivity) D0) l).2
  have scale := angleOf_scale l (s := 2^(-52:ℤ)) (b := (m.toNat:ℝ)*2^k.toInt) (a := d.toNat)
    (by positivity)
  obtain ⟨r1, r2, r3, r4⟩ := ranges B0 B1 D0 D1
  have C := atan_core_spec (Approx.word fv) (Approx.word fu) (by positivity) (by positivity)
    (by rw [ev]; positivity) (by rw [eu]; positivity)
    (by rw [ev]; exact r1) (by rw [eu]; exact r2) (by rw [ev, eu]; exact r3)
    (by rw [ev, eu]; exact r4) l
  rw [ev, eu, scale] at C
  rw [← hp] at C
  have A : Approx (1/2^53) (9/10/2^(67#32 : W).toNat) p
      (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) := C.mono le_rfl (by
    rw [show (67#32 : W).toNat = 67 from rfl]; norm_num)
  generalize hθ : angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat = θ at *
  have lo : 1/2^899 ≤ θ := (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans low
  have hi : θ ≤ 2^1000 := by
    have p := pi_lt_d2
    have : (2:ℝ)^2 ≤ 2^1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    norm_num at p
    linarith
  obtain ⟨sure, unsure⟩ := DdRound.near_right A (by norm_num) (by
    rw [show (67#32 : W).toNat = 67 from rfl]; norm_num) (by decide) (by decide) lo hi
  by_cases s : (asif_m64_dd_near p 67#32).sure = 0#32
  · obtain ⟨-, c0, c1⟩ := unsure s
    have cp := Atan2Ends.cut_below_pi high
      (NearCut.near_cut A (by norm_num) (by decide) (by decide) lo hi s)
    subst hθ
    obtain ⟨r, n, only, enough⟩ := atan2_near_spec m0 m1 d0 d1 (by omega) (by omega) l c0 c1 cp
    exact ⟨r, n, fun h => absurd s h, fun _ => ⟨only, enough⟩⟩
  · exact ⟨_, sure s, fun _ => rfl, fun h => absurd h s⟩

theorem slt_iff (a b : W) : BitVec.slt a b = decide (a.toInt < b.toInt) := rfl

/-- **The angle is rounded correctly** on every path. The exponent of a quotient of two doubles is
far inside the range of `k`. -/
theorem angle_spec (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) (k0 : -2^20 ≤ k.toInt) (l : Bool) :
    ∃ r, Nearest64 (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) r ∧
      (∀ fuel s, asif_m64_atan2_angle fuel m d k (bit l) = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atan2_angle fuel m d k (bit l) = some r := by
  have always {r : W64} (n : Nearest64 (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) r)
      (e : ∀ fuel, asif_m64_atan2_angle fuel m d k (bit l) = some r) :
      ∃ r, Nearest64 (angleOf l ((m.toNat:ℝ)*2^k.toInt) d.toNat) r ∧
        (∀ fuel s, asif_m64_atan2_angle fuel m d k (bit l) = some s → s = r) ∧
        ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_atan2_angle fuel m d k (bit l) = some r :=
    ⟨r, n, fun fuel s h => by rw [e] at h; exact (Option.some.inj h).symm, 0, fun fuel _ => e fuel⟩
  have c60 : (60#32).toInt = 60 := rfl
  have c61 : (-61#32).toInt = -61 := by decide
  by_cases steep : 60 < k.toInt
  · refine always (Atan2Ends.steep_spec m0 d0 d1 steep l) fun fuel => ?_
    unfold asif_m64_atan2_angle
    rw [slt_iff, c60, decide_eq_true steep, Bool.cond_true]
  by_cases flat : k.toInt < -61
  · cases l
    · refine always (r := asif_m64_atan2_tiny m d k) ?_ fun fuel => ?_
      · unfold angleOf
        rw [Bool.cond_false]
        exact Atan2Quotient.tiny_spec m0 m1 d0 d1 k0 flat
      · unfold asif_m64_atan2_angle
        rw [slt_iff, slt_iff, c60, c61, decide_eq_false steep, decide_eq_true flat, bit_word,
          Bool.cond_false, Bool.cond_true, Bool.cond_false]
    · refine always (Atan2Ends.flat_spec m0 m1 d0 flat) fun fuel => ?_
      unfold asif_m64_atan2_angle
      rw [slt_iff, slt_iff, c60, c61, decide_eq_false steep, decide_eq_true flat, bit_word,
        Bool.cond_false, Bool.cond_true, Bool.cond_true]
  have e (fuel) : asif_m64_atan2_angle fuel m d k (bit l) =
      cond ((asif_m64_dd_near (asif_m64_atan_core
        ⟨m + (BitVec.signExtend 64 (k + 1022#32) <<< 52), 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩
          (bit l)) 67#32).sure != 0#32)
        (some (asif_m64_dd_near (asif_m64_atan_core
          ⟨m + (BitVec.signExtend 64 (k + 1022#32) <<< 52), 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩
            (bit l)) 67#32).c)
        (asif_m64_atan2_near fuel m d k (bit l) (asif_m64_dd_near (asif_m64_atan_core
          ⟨m + (BitVec.signExtend 64 (k + 1022#32) <<< 52), 0#64⟩ ⟨d + 0x3fe0000000000000#64, 0#64⟩
            (bit l)) 67#32).c) := by
    unfold asif_m64_atan2_angle
    rw [slt_iff, slt_iff, c60, c61, decide_eq_false steep, decide_eq_false flat, Bool.cond_false,
      Bool.cond_false]
  obtain ⟨r, n, sure, unsure⟩ := middle_spec (k := k) m0 m1 d0 d1 (by omega) (by omega) l rfl
  simp only [e]
  generalize asif_m64_dd_near (asif_m64_atan_core _ _ (bit l)) 67#32 = g at *
  refine ⟨r, n, ?_⟩
  by_cases s : g.sure = 0#32
  · have t : (g.sure != 0#32) = false := by rw [s]; rfl
    simpa only [t, Bool.cond_false] using unsure s
  · have t : (g.sure != 0#32) = true := bne_iff_ne.mpr s
    simp only [t, Bool.cond_true, sure s]
    exact ⟨fun _ s h => (Option.some.inj h).symm, 0, fun _ _ => trivial⟩

end AsIfReal.Math64.Atan2Paths
