import AsIf.MathCore.Expm1Near
import AsIf.MathCore.Cut

/-! The subtraction of `2^-k` from the core, and the last scaling step for a pair of either sign. -/

namespace AsIf.Hyp
open MathCore Real32 Model Fused EFT EFT.Lane Tanpi Grid

set_option exponentiation.threshold 500

/-- The scaling step on a normalized pair of either sign. -/
theorem scale_code {h l k : W} {p q : Nat} (n : Exp.Pair h l) (lo : 2^100 ≤ (val h + val l).natAbs)
    (hi : (val h + val l).natAbs ≤ 2^200) (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt)
    (k2 : k.toInt ≤ 2^30) : (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat =
      round F (2^q) ((val h + val l).natAbs*2^p) + (if val h + val l < 0 then 2^31 else 0) := by
  have code : h.toNat = (if val h + val l < 0 then 2^31 else 0) + round F 1 (val h + val l).natAbs := by
    have := congrArg BitVec.toNat n.sum
    rw [show fadd h l = add h l from rfl, add_val n.hi n.lo, stored] at this
    rw [← this]
    unfold negative
    simp only [Format.pack]
    have ne : val h + val l ≠ 0 := by
      have : (0:Nat) < 2^100 := by decide
      omega
    by_cases s : val h + val l < 0
    · rw [ite_eq_left s, ite_eq_left (by simp [s])]; rfl
    · rw [ite_eq_right s, ite_eq_right (by simp [s, ne]), Nat.zero_add]
  have b := round_between (T := (val h + val l).natAbs) (b := 78*2^23) (c := 178*2^23)
    (by rw [value_fields (by decide)]; simp; omega) (by rw [value_fields (by decide)]; simp; omega)
    (by decide)
  rw [scale_spec n.hi n.lo n.sum (by split at code <;> omega) (by split at code <;> omega) hk k1 k2]
  split at code <;> rename_i s
  · rw [ite_eq_left s]; omega
  · rw [ite_eq_right s]; omega

/-- A pair plus a word, when the high words do not cancel. -/
theorem addf_near {h l b : W} (p : Exp.Pair h l) (fb : finite b) {H B Z : Rat} (hH : Within (rv h) H)
    (hB : Within (rv b) B) (H0 : 1/2^60 ≤ H) (H1 : H ≤ 2^60) (B1 : B ≤ 2^60)
    (hZ : Z ≤ rv h + rv b ∨ rv h + rv b ≤ -Z) (room : (H+B)/2^20 ≤ Z) :
    let r := asif_df_add_f ⟨h, l⟩ b
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi + rv r.lo - (rv h + rv l + rv b)) (101/100/2^48*(2*H+B)) := by
  dsimp only [asif_df_add_f]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have tH : tiny ≤ H/2^70 := by grind
  have hu : u = 8388609 / 140737488355328 := rfl
  have B0 : 0 ≤ B := by unfold Within at hB; grind
  have wl : Within (rv l) (H/2^24) := by
    have := thin_word p.ratio 1 (B := H) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  have s := two_near (S := H+B) p.hi fb (hH.mono (by grind)) (hB.mono (by grind)) (hH.add hB)
  dsimp only at s
  generalize asif_df_2sum h b = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := add_near (B := u*(H+B) + tiny + H/2^24) s2 p.lo (s4.add wl) (by rw [hu]; grind)
  generalize fadd s.lo l = c at *
  have wc : Within (rv c) ((H+B)/2^22) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : (H+B)/2^21 ≤ rv s.hi ∨ rv s.hi ≤ -((H+B)/2^21) := by
    rw [hu] at *; unfold Within at *
    rcases hZ with z | z
    · left; grind
    · right; grind
  have order : (val c).natAbs < (val s.hi).natAbs := by
    have a := natAbs_le wc
    have b := le_natAbs ws
    apply Rat.natCast_lt_natCast.mp
    grind
  have r := fast_near (S := 2*(H+B)) (T := (H+B)/2^22) s1 c1
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) wc (by grind) (by grind) (by grind)
  have pair := fastTwoSum_pair s1 c1 (Nat.le_of_lt order) (by omega) r.1
    (sub_near (B := 4*(H+B)) r.1 s1 (by
      have := r.2.2.1
      rw [hu] at *; unfold Within at *
      have e : (asif_df_fast2sum s.hi c).hi = fadd s.hi c := rfl
      rw [e] at this
      constructor <;> grind) (by grind)).1 r.2.1
  have r1 := r.1
  have r2 := r.2.1
  clear r
  have e : rv (asif_df_fast2sum s.hi c).hi + rv (asif_df_fast2sum s.hi c).lo = rv s.hi + rv c := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    have h1 : (asif_df_fast2sum s.hi c).hi = add s.hi c := rfl
    have h2 : (asif_df_fast2sum s.hi c).lo = sub c (sub (add s.hi c) s.hi) := rfl
    rw [h1, h2]
    unfold rv
    grind
  refine ⟨⟨r1, r2, pair.2⟩, ?_⟩
  rw [e]
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

end AsIf.Hyp

namespace AsIf.Expm1
open MathCore Real32 Model EFT EFT.Lane Hyp Tanpi

local instance (w : W) : Decidable (finite w) := inferInstanceAs (Decidable (_ < _))

/-- The word for `-2^-k`. -/
theorem power_word {k : W} (k1 : -26 ≤ k.toInt) (k2 : k.toInt < 55) :
    finite (fneg ((127#32 - k) <<< 23)) ∧ val (fneg ((127#32 - k) <<< 23)) = -2^(149 - k.toInt).toNat := by
  have all : ((List.range 81).all fun i => decide (finite (fneg ((127#32 - BitVec.ofInt 32 ((i:Int) - 26)) <<< 23)) ∧
      val (fneg ((127#32 - BitVec.ofInt 32 ((i:Int) - 26)) <<< 23)) = -2^(149 - ((i:Int) - 26)).toNat)) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt + 26).toNat (List.mem_range.mpr (by omega)))
  rw [show ((k.toInt + 26).toNat : Int) - 26 = k.toInt by omega, BitVec.ofInt_toInt] at h
  exact h

/-- The core minus `2^-k = P`. -/
theorem shifted_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -26 ≤ k.toInt) (k2 : k.toInt < 55)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat}
    (hP : P*2^149 = ((2^(149 - k.toInt).toNat : Nat) : Rat)) (P0 : 0 < P) (P1 : P ≤ 2^26)
    (gap : (1+P)/10 ≤ rv v.hi - P ∨ rv v.hi - P ≤ -((1+P)/10)) :
    Exp.Pair (shifted v k).hi (shifted v k).lo ∧
      Within (rv (shifted v k).hi + rv (shifted v k).lo - (rv v.hi + rv v.lo - P))
        (102/100/2^48*(2*rv v.hi + P)) := by
  obtain ⟨vh, vl⟩ := v
  dsimp only at *
  obtain ⟨fw, vw⟩ := power_word k1 k2
  have e : rv (fneg ((127#32 - k) <<< 23)) = -P := by
    unfold rv
    rw [vw, Rat.intCast_neg, show ((2:Int)^(149 - k.toInt).toNat) = ((2^(149 - k.toInt).toNat : Nat) : Int) by push_cast; rfl,
      Rat.intCast_natCast, ← hP]
    grind
  have s : shifted ⟨vh, vl⟩ k = asif_df_add_f ⟨vh, vl⟩ (fneg ((127#32 - k) <<< 23)) := by
    unfold shifted
    rw [BitVec.slt, show (55#32 : W).toInt = 55 by decide, decide_eq_true k2, cond_t]
  rw [s]
  generalize fneg ((127#32 - k) <<< 23) = w at *
  have r := addf_near (H := rv vh) (B := P) (Z := (1+P)/10) p fw (by unfold Within; constructor <;> grind)
    (by rw [e]; unfold Within; constructor <;> grind) (by grind) (by grind) (by grind)
    (by
      rw [e]
      rcases gap with g | g
      · left; grind
      · right; grind) (by grind)
  dsimp only at r
  rw [e] at r
  refine ⟨r.1, ?_⟩
  have := r.2
  unfold Within at *
  constructor <;> grind

theorem shifted_same {v : DF} {k : W} (h : 55 ≤ k.toInt) : shifted v k = v := by
  unfold shifted
  rw [BitVec.slt, show (55#32 : W).toInt = 55 by decide, decide_eq_false (by omega), cond_f]

end AsIf.Expm1
