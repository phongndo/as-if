import AsIf.MathCore.Exp2m1Core
import AsIf.MathCore.Exp2m1Link
import AsIf.MathCore.ExpCoreWords
import AsIf.MathCore.SinhFar
import AsIf.MathCore.Expm1Far

/-! The error of `as_if_exp2m1f_cr` for `|x| > 1/4`: the pair `2^x/2^k`, and `v*2^k - 1`. -/

namespace AsIf.Exp2m1
open MathCore Real32 Model Model.Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series coeffs entry registers)

set_option exponentiation.threshold 500

/-- `Exp2.near` with the bound of `analysis'`. -/
theorem core_near {r hi lo : W} (fr : finite r) (hr : Within (rv r) (1/2^7)) (fh : finite hi)
    (hh : 1 ≤ rv hi ∧ rv hi ≤ 2) (fl : finite lo) (hl : Within (rv lo) (1/2^24)) :
    let R := run Exp2.program [r, hi, lo]
    finite (get R 83) ∧ finite (get R 85) ∧ fadd (get R 83) (get R 85) = get R 83 ∧
      Within (rv (get R 83) + rv (get R 85) - (rv hi + rv lo)*series coeffs (rv r)) (13/2^48) := by
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => 2^7*rv r
    | 1 => 2*rv hi - 3
    | 2 => 2^24*rv lo
    | _ => 0
  have b : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 1 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 2 => simp only [ρ₀, Within] at *; constructor <;> grind
    | i+3 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [r, hi, lo]) (2^90) Exp2.program
    (Exp2.close (2^90) (13*2^112)) b (by
      intro ρ _ agree
      have e0 : ρ 0 = 2^7*rv r := agree 0 (by simp [Exp2.start])
      have e1 : ρ 1 = 2*rv hi - 3 := agree 1 (by simp [Exp2.start])
      have e2 : ρ 2 = 2^24*rv lo := agree 2 (by simp [Exp2.start])
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      have m2 : mono ρ (64^2) = ρ 2 := mono_symbol (k := 2) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fr, ?_⟩
        change Holds ρ ⟨[(2^153, 1)], [], 0⟩ (rv r)
        simp only [Holds, poly, sum, m0, e0]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(3*2^159, 0), (2^159, 64)], [], 0⟩ (rv hi)
        simp only [Holds, poly, sum, m1, e1, mono_zero]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 2 =>
        refine ⟨fl, ?_⟩
        change Holds ρ ⟨[(2^136, 64^2)], [], 0⟩ (rv lo)
        simp only [Holds, poly, sum, m2, e2]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | i+3 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) analysis'
  have old (i : Nat) (lt : i < 3) : get (run Exp2.program [r, hi, lo]) i = get [r, hi, lo] i :=
    get_run Exp2.program (l := [r, hi, lo]) lt
  have h := steps_run (p := Exp2.program) (l := [r, hi, lo])
    (by rw [show [r, hi, lo].length = 3 from rfl]; decide)
  rw [show [r, hi, lo].length = 3 from rfl] at h
  have e0 : ρ 0 = 2^7*rv r := agree 0 (by simp [Exp2.start])
  have g1 := (f.2 1).2
  have g2 := (f.2 2).2
  rw [old 1 (by decide)] at g1
  rw [old 2 (by decide)] at g2
  clear old
  dsimp only
  generalize run Exp2.program [r, hi, lo] = R at *
  simp only [Exp2.program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h
  have h83 : fadd (get R 79) (get R 82) = get R 83 := by simp only [h]
  have h84 : fsub (get R 83) (get R 79) = get R 84 := by simp only [h]
  have h85 : fsub (get R 82) (get R 84) = get R 85 := by simp only [h]
  clear h
  simp only [Exp2.close, forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨order, last⟩ := last
  have up := unit_pos
  have big := Model.least_sound bρ (f.2 79).2 (Nat.lt_of_le_of_lt (Nat.zero_le _) order)
  have tail := size_sound bρ (f.2 82).2
  have order : (((at' ms 82).size : Nat) : Rat) < ((at' ms 79).least : Nat) := by
    exact_mod_cast order
  have less : -(rv (get R 79)*unit) < rv (get R 82)*unit ∧ rv (get R 82)*unit < rv (get R 79)*unit := by
    unfold Within at tail
    constructor <;> grind
  have less : -(val (get R 79)) < val (get R 82) ∧ val (get R 82) < val (get R 79) := by
    have p : (0:Rat) < unit/2^149 := by decide +kernel
    unfold rv at less
    constructor <;> apply Rat.intCast_lt_intCast.mp <;> apply Rat.lt_of_mul_lt_mul_right _
      (Rat.le_of_lt p) <;> push_cast <;> grind
  have a83 : EFT.Lane.add (get R 79) (get R 82) = get R 83 := h83
  have a84 : EFT.Lane.sub (get R 83) (get R 79) = get R 84 := h84
  have a85 : EFT.Lane.sub (get R 82) (get R 84) = get R 85 := h85
  have pair := fastTwoSum_pair (f.2 79).1 (f.2 82).1 (by omega) (by omega)
    (by rw [a83]; exact (f.2 83).1) (by rw [a83, a84]; exact (f.2 84).1)
    (by rw [a83, a84, a85]; exact (f.2 85).1)
  rw [a83, a84, a85] at pair
  refine ⟨(f.2 83).1, (f.2 85).1, pair.2, ?_⟩
  have value : rv (get R 83) + rv (get R 85) = rv (get R 79) + rv (get R 82) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ (2^90) (ideal_sound bρ (2^90) f (o := Exp2.last) rfl)
  have poly : Holds ρ ⟨Exp2.terms 0 coeffs, [], 0⟩ (series coeffs (rv r)) := by
    simp only [Holds, Model.poly, sum]
    rw [Exp2.sum_terms ρ coeffs 0 (by decide), e0]
    apply within_of_eq
    rw [show 2^7*rv r/2^7 = rv r by grind]
    simp only [power]
    grind
  have target := trimmed_sound bρ (2^90) (mul_sound bρ (2^90) (add_sound g1 g2) poly)
  have diff := size_sound bρ (add_sound ideal (neg_sound target))
  have last : ((_ : Nat) : Rat) ≤ (13*2^112 : Nat) := Rat.natCast_le_natCast.mpr last
  have diff := diff.mono last
  change Within ((rv (get R 79) + rv (get R 82) + -((rv hi + rv lo)*series coeffs (rv r)))*unit) _ at diff
  rw [value]
  have c : ((13*2^112 : Nat) : Rat) = 13/2^48*unit := by decide +kernel
  rw [c] at diff
  unfold Within at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

/-- **The pair of the table branch**: `x = n/64 + r` exactly, and the pair is the table entry `T`
times the series of `2^r`, within `13/2^48`. -/
theorem far_parts {x : W} (fx : finite x) (hx : (val x).natAbs ≤ 2^157) :
    ∃ (n : Int) (T : Rat) (k : W), n.natAbs ≤ 2^15 ∧ k.toInt = n/64 ∧ far x = Power.ending (core x) k ∧
      Within (rv x - n/64) (1/2^7) ∧
      Within (T - (entry (n%64).toNat : Rat)/2^100) (31/2^54) ∧ 1 - 1/2^24 ≤ T ∧ T ≤ 2 + 1/2^24 ∧
      Exp.Pair (core x).hi (core x).lo ∧
      Within (rv (core x).hi + rv (core x).lo - T*series coeffs (rv x - n/64)) (13/2^48) := by
  obtain ⟨n, int, fr, vr, small, bound⟩ := reduced fx hx
  obtain ⟨hi, lo, e1, e2, f1, f2, ht, lt, entry⟩ := Exp.table_rat (n := n)
  have rr : rv (rest x) = rv x - n/64 := by
    unfold rv; rw [vr]; push_cast; grind
  have wr : Within (rv (rest x)) (1/2^7) := by
    have := Exp.rv_bound (w := rest x) (e := 142) (by omega)
    rwa [show (2:Rat)^142/2^149 = 1/2^7 by decide +kernel] at this
  have cx : core x = ⟨get (run Exp2.program [rest x, hi, lo]) 83, get (run Exp2.program [rest x, hi, lo]) 85⟩ := by
    rw [core_eq, int]; unfold registers; rw [← e1, ← e2]
  obtain ⟨g1, g2, sum, near⟩ := core_near fr wr f1 ht f2 lt
  refine ⟨n, rv hi + rv lo, (toInt (whole x)).sshiftRight 6, bound, by rw [int]; exact shift_part (by omega), rfl,
    by rw [← rr]; exact wr, entry, ?_, ?_, by rw [cx]; dsimp only; exact ⟨g1, g2, sum⟩,
    by rw [cx, ← rr]; dsimp only; exact near⟩
  · unfold Within at lt; grind
  · unfold Within at lt; grind

/-! The last step, `v*2^k - 1`, for `k < 50`. -/

local instance (w : W) : Decidable (finite w) := inferInstanceAs (Decidable (_ < _))

/-- The word `2^k` for `-26 ≤ k ≤ 49`. -/
theorem power_val {k : W} (k1 : -26 ≤ k.toInt) (k2 : k.toInt ≤ 49) :
    finite ((k + 127#32) <<< 23) ∧ val ((k + 127#32) <<< 23) = 2^(k.toInt + 149).toNat := by
  have all : ((List.range 76).all fun i => decide (finite ((BitVec.ofInt 32 ((i:Int) - 26) + 127#32) <<< 23) ∧
      val ((BitVec.ofInt 32 ((i:Int) - 26) + 127#32) <<< 23) = 2^(123 + i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt + 26).toNat (List.mem_range.mpr (by omega)))
  rw [show (((k.toInt + 26).toNat : Nat) : Int) - 26 = k.toInt by omega, BitVec.ofInt_toInt,
    show 123 + (k.toInt + 26).toNat = (k.toInt + 149).toNat by omega] at h
  exact h

/-- A word between `1/2` and `4` times `2^(e-149)`, for `123 ≤ e ≤ 198`, is exact. -/
theorem hi_exact {a w : W} {e : Nat} (fa : finite a) (fw : finite w) (vw : val w = 2^e) (e1 : 123 ≤ e)
    (e2 : e ≤ 198) (lo : 1/2 ≤ rv a) (hi : rv a ≤ 4) : finite (fmul a w) ∧ rv (fmul a w) = rv a * rv w := by
  obtain ⟨m, s, ea, m1, m2, s1⟩ := mantissa fa
  have big : 2^148 ≤ (val a).natAbs := by
    have := le_natAbs (w := a) (B := 1/2) (.inl lo)
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have small : (val a).natAbs ≤ 2^151 := by
    have := natAbs_le (w := a) (B := 4) (by unfold Within; constructor <;> grind)
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have pos : 0 < val a := by
    have : (0:Rat) < val a := by unfold rv at lo; grind
    exact_mod_cast this
  have s2 : 125 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ (2^24-1)*2^124 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have m3 : 2^23 ≤ m := by
    rcases m2 with z | b
    · omega
    · exact b
  have s3 : s ≤ 128 := by
    apply Nat.le_of_not_lt
    intro lt
    have : 2^23*2^129 ≤ m*2^s := Nat.mul_le_mul m3 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have va : val a = ((m*2^s : Nat) : Int) := by rw [← ea]; omega
  have eq : m*2^s*2^e = m*2^(s+e-149)*2^149 := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, show s+e-149+149 = s+e by omega]
  obtain ⟨g, v⟩ := mul_exact (y := ((m*2^(s+e-149) : Nat) : Int)) fa fw
    (by rw [va, vw]; exact_mod_cast eq) (fits_of m (s+e-149) rfl (by omega) (by omega))
  have v' : val (fmul a w) = ((m*2^(s+e-149) : Nat) : Int) := v
  refine ⟨g, ?_⟩
  have eqR : ((m*2^s*2^e : Nat) : Rat) = ((m*2^(s+e-149)*2^149 : Nat) : Rat) := by rw [eq]
  push_cast at eqR
  unfold rv
  rw [v', va, vw]
  push_cast
  generalize (2:Rat)^(s+e-149) = A at *
  generalize (2:Rat)^s = B at *
  generalize (2:Rat)^e = C at *
  grind

/-- A pair near 1 times `2^k`. The high word is exact, the low one up to `2^-48` of the high one. -/
theorem scale_hi {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -26 ≤ k.toInt) (k2 : k.toInt ≤ 49)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) :
    finite (fmul v.hi ((k + 127#32) <<< 23)) ∧ finite (fmul v.lo ((k + 127#32) <<< 23)) ∧
      rv (fmul v.hi ((k + 127#32) <<< 23)) = rv v.hi * rv ((k + 127#32) <<< 23) ∧
      Within (rv (fmul v.lo ((k + 127#32) <<< 23)) - rv v.lo * rv ((k + 127#32) <<< 23))
        (rv v.hi * rv ((k + 127#32) <<< 23) * (101/100)/2^48) ∧
      rv ((k + 127#32) <<< 23) = ((2^(k.toInt + 26).toNat : Nat) : Rat)/2^26 := by
  obtain ⟨fw, vw⟩ := power_val k1 k2
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  have ew : rv ((k + 127#32) <<< 23) = ((2^(k.toInt + 26).toNat : Nat) : Rat)/2^26 := by
    unfold rv
    rw [vw, show (k.toInt + 149).toNat = (k.toInt + 26).toNat + 123 by omega, Int.pow_add]
    push_cast
    generalize (2:Rat)^(k.toInt + 26).toNat = A
    grind
  have P1 : 1/2^26 ≤ rv ((k + 127#32) <<< 23) := by
    rw [ew]
    have : ((1:Nat):Rat) ≤ ((2^(k.toInt + 26).toNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 26).toNat = A at *
    grind
  have P2 : rv ((k + 127#32) <<< 23) ≤ 2^49 := by
    rw [ew]
    have : ((2^(k.toInt + 26).toNat : Nat) : Rat) ≤ ((2^75 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 26).toNat = A at *
    grind
  generalize (k + 127#32) <<< 23 = w at *
  obtain ⟨g1, e1⟩ := hi_exact p.hi fw vw (by omega) (by omega) (by grind) (by grind)
  have wl : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; unfold Within; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have HQ := Rat.mul_le_mul_of_nonneg_left P2 (show (0:Rat) ≤ rv v.hi by grind)
  have HP := Rat.mul_le_mul_of_nonneg_left P1 (show (0:Rat) ≤ rv v.hi by grind)
  obtain ⟨g2, n2⟩ := mul_near (B := rv v.hi * rv w/2^24) p.lo fw
    (by
      have := wl.mul (show Within (rv w) (rv w) by unfold Within; constructor <;> grind)
      unfold Within at *; constructor <;> grind)
    (by grind)
  refine ⟨g1, g2, e1, ?_, ew⟩
  rw [hu, t1] at n2
  unfold Within at *
  constructor <;> grind

/-- `asif_df_add_f` when the low word is at most `2^-23` of the high one. As `Hyp.addf_near`. -/
theorem addf_wide {h l b : W} (fh : finite h) (fl : finite l) (fb : finite b) {H B Z : Rat}
    (hH : Within (rv h) H) (wl : Within (rv l) (H/2^23)) (hB : Within (rv b) B) (H0 : 1/2^60 ≤ H)
    (H1 : H ≤ 2^60) (B1 : B ≤ 2^60) (hZ : Z ≤ rv h + rv b ∨ rv h + rv b ≤ -Z) (room : (H+B)/2^20 ≤ Z) :
    let r := asif_df_add_f ⟨h, l⟩ b
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi + rv r.lo - (rv h + rv l + rv b)) (101/100/2^48*(3*H+B)) := by
  dsimp only [asif_df_add_f]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have tH : tiny ≤ H/2^70 := by grind
  have hu : u = 8388609 / 140737488355328 := rfl
  have B0 : 0 ≤ B := by unfold Within at hB; grind
  have s := two_near (S := H+B) fh fb (hH.mono (by grind)) (hB.mono (by grind)) (hH.add hB)
  dsimp only at s
  generalize asif_df_2sum h b = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := add_near (B := u*(H+B) + tiny + H/2^23) s2 fl (s4.add wl) (by rw [hu]; grind)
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

/-- **`v*2^k - 1`** for a pair `v` between 0.97 and 2.03 and `-26 ≤ k < 50`, with `v*2^k` away from 1:
one rounding of a sum within `(4.04*v.hi*2^k + 1.01)/2^48`. -/
theorem less_value {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -26 ≤ k.toInt) (k2 : k.toInt < 50)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat}
    (hP : P = ((2^(k.toInt + 26).toNat : Nat) : Rat)/2^26)
    (away : 1 + 1/2^10 ≤ rv v.hi*P ∨ rv v.hi*P ≤ 1 - 1/2^10) :
    ∃ S : Int, S ≠ 0 ∧
      (fadd (Power.less v k).hi (Power.less v k).lo).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      Within ((S : Rat)/2^149 - ((rv v.hi + rv v.lo)*P - 1)) ((404/100*(rv v.hi*P) + 101/100)/2^48) := by
  obtain ⟨g1, g2, e1, n2, ew⟩ := scale_hi p k1 (by omega) h1 h2
  have P1 : 1/2^26 ≤ P := by
    rw [hP]
    have : ((1:Nat):Rat) ≤ ((2^(k.toInt + 26).toNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 26).toNat = A at *
    grind
  have P2 : P ≤ 2^49 := by
    rw [hP]
    have : ((2^(k.toInt + 26).toNat : Nat) : Rat) ≤ ((2^75 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 26).toNat = A at *
    grind
  rw [← hP] at ew
  unfold Power.less
  generalize (k + 127#32) <<< 23 = w at *
  rw [ew] at e1 n2
  clear ew hP
  have one : rv (fneg 0x3f800000#32) = -1 := by decide +kernel
  have fo : finite (fneg 0x3f800000#32) := by unfold finite; decide
  have wl0 : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; unfold Within; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have HP := Rat.mul_le_mul_of_nonneg_left P1 (show (0:Rat) ≤ rv v.hi by grind)
  have HQ := Rat.mul_le_mul_of_nonneg_left P2 (show (0:Rat) ≤ rv v.hi by grind)
  have lo : Within (rv v.lo * P) (rv v.hi * P/2^24) := by
    have := wl0.mul (show Within P P by unfold Within; constructor <;> grind)
    unfold Within at *; constructor <;> grind
  have r := addf_wide (H := rv v.hi * P) (B := 1) (Z := (rv v.hi * P + 1)/2^20) g1 g2 fo
    (by rw [e1]; unfold Within; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
    (by rw [one]; unfold Within; constructor <;> grind) (by grind) (by grind) (by grind)
    (by
      rw [e1, one]
      rcases away with a | a
      · left; grind
      · right; grind) (by grind)
  dsimp only at r
  generalize asif_df_add_f ⟨fmul v.hi w, fmul v.lo w⟩ (fneg 0x3f800000#32) = q at *
  obtain ⟨⟨q1, q2, q3⟩, err⟩ := r
  rw [e1, one] at err
  have sum : ((val q.hi + val q.lo : Int) : Rat)/2^149 = rv q.hi + rv q.lo := by unfold rv; push_cast; grind
  have ne : val q.hi + val q.lo ≠ 0 := by
    intro z
    have c : ((val q.hi + val q.lo : Int) : Rat) = 0 := by rw [z]; rfl
    rw [c] at sum
    unfold Within at err n2 lo
    rcases away with a | a <;> grind
  refine ⟨val q.hi + val q.lo, ne, add_code q1 q2 ne, ?_⟩
  rw [sum]
  unfold Within at err n2 ⊢
  constructor <;> grind

end AsIf.Exp2m1
