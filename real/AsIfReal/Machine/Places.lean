import AsIf.Machine.Divisions
import AsIfReal.Math64.Atan2Angle
import AsIfReal.Math64.Atan2Tiny
import AsIfReal.Math64.AtanPoint
import AsIfReal.Math64.HyperParts
import AsIfReal.Math64.TanCore
import AsIfReal.Math64.Tanpi
import AsIfReal.Math64.TrigReduce

/-!
`places` proves the facts that the machine proofs take from the error bounds: the pairs before the
rounding of `tan`, `sinh`, `cosh`, `tanh`, the arc tangents and `atan2f` are finite, with bounds.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 AsIfReal.Math64 Real
open AsIf.Machine (In Places)
open AsIf.Machine.Places (FiniteDD Pair within tanQuotient tanpiQuotient)
open TrigSide (angleOf)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {u v w : W64} {x : Sdd} {κ ε X : ℝ}

/-! ### From reals to codes -/

/-- The powers of two that bound the arguments and results. -/
theorem power {k E : ℕ} (e : k = E*2^52) (hE : 1 ≤ E) :
    point .binary64 k = 2^((E:ℤ) - 1023) := by
  have := Atan2.point_normal (m := 0) hE (by norm_num)
  rw [Nat.add_zero, ← e] at this
  rw [this, show ((2^52 + 0 : ℕ) : ℝ) = 2^(52:ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

theorem positive {k l : ℕ} (h0 : k ≤ u.toNat) (h1 : u.toNat < l) (hl : l ≤ 0x7ff0000000000000) :
    finite u ∧ real64 u = point .binary64 u.toNat ∧ point .binary64 k ≤ real64 u ∧
      real64 u < point .binary64 l := by
  have e := real64_pos (w := u) (by omega)
  refine ⟨?_, e, by rw [e]; exact point_le h0, by rw [e]; exact point_lt h1⟩
  rw [finite_code, Nat.mod_eq_of_lt (by omega)]
  exact lt_of_lt_of_le h1 hl

theorem within_of {k : ℕ} (h : |real64 w| ≤ point .binary64 k)
    (hk : Nat.ble k 0x7ff0000000000000 = true) : In w (within k) := by
  rw [(real64_code w).1, point_le_iff] at h
  exact AsIf.Machine.Places.In.of_abs (by rw [AsIf.Machine.Range.abs_toNat]; exact h) hk

theorem finite_of (h : finiteDD x) : FiniteDD x := ⟨h.1, h.2⟩

theorem point16 : point .binary64 0x4030000000000000 = 16 := by
  rw [power (E := 1027) (by norm_num) (by norm_num)]; norm_num

/-- The parts of an approximation of a number up to 8. -/
theorem pair_of (h : Approx κ ε x X) (κ1 : κ ≤ 1/2^20) (ε1 : ε ≤ 1/2^20) (hX : |X| ≤ 8) :
    Pair 0x4030000000000000 x := by
  have a := (h.hi κ1 ε1).2
  have b := h.low.2.trans (mul_le_mul_of_nonneg_right κ1 (abs_nonneg _))
  have c := abs_nonneg (real64 x.hi)
  constructor <;> refine within_of ?_ (by decide) <;> rw [point16] <;> linarith

/-! ### Tangent -/

/-- The quotient in `tan_guess`: the first part of the proof of `TanCore.tan_right`. -/
theorem quotient {x y : W64} {j : W} {A : ℝ} (hj : j.toNat ≤ 256) (fx : finite x)
    (fy : finite y) (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (h0 : j.toNat = 0 → 1/2^64 ≤ real64 x) (h1 : j.toNat = 256 → real64 x ≤ -(1/2^64))
    (A0 : 0 ≤ A) (A1 : A ≤ π/2)
    (hA : |π * j.toNat/512 + real64 x + real64 y - A| ≤ A/2^72)
    (hB : |π * j.toNat/512 + real64 x + real64 y - A| ≤ (π/2 - A)/2^72) :
    FiniteDD (tanQuotient x y j) := by
  have other : (256#32 - j).toNat = 256 - j.toNat := SineTable.other hj
  have back : |π * (256#32 - j).toNat/512 + real64 (dneg x) + real64 (dneg y) - (π/2 - A)| ≤
      (π/2 - A)/2^72 := by
    rw [other, Nat.cast_sub hj, real64_dneg, real64_dneg]
    refine le_trans (le_of_eq ?_) hB
    rw [← abs_neg]
    congr 1
    push_cast; ring
  have hx' : |real64 (dneg x)| ≤ 0.003068 := by rwa [real64_dneg, abs_neg]
  have hy' : |real64 (dneg y)| ≤ |real64 (dneg x)| /2^51 := by
    rwa [real64_dneg, real64_dneg, abs_neg, abs_neg]
  have h1' : (256#32 - j).toNat = 0 → 1/2^64 ≤ real64 (dneg x) := by
    rw [other, real64_dneg]
    intro h
    linarith [h1 (by omega)]
  have S := TanCore.core_approx hj fx fy hx hy h0 A0 A1 hA
  have C := TanCore.core_approx (by omega) (finite_dneg.mpr fx) (finite_dneg.mpr fy) hx' hy' h1'
    (by linarith) (by linarith) back
  have s0 := SinCos.least hx hy h0 A0 A1 hA
  have c0 := SinCos.least hx' hy' h1' (by linarith) (by linarith) back
  have s1 := sin_le_one A
  have c1 := sin_le_one (π/2 - A)
  have mid {v : ℝ} (b : 1/2^65 ≤ v) (c : v ≤ 1) : Mid v := by
    rw [Mid, abs_of_pos (lt_of_lt_of_le (by positivity) b)]
    exact ⟨(one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans b,
      c.trans (one_le_pow₀ (by norm_num))⟩
  have big {v : ℝ} (b : 1/2^65 ≤ v) (c : v ≤ 1) : |v| ≤ 2^1000 := by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) b)]
    exact c.trans (one_le_pow₀ (by norm_num))
  have S := S.norm (by norm_num) (by norm_num) (big s0 s1)
  have C := C.norm (by norm_num) (by norm_num) (big c0 c1)
  have Q := S.div C (mid s0 s1) (mid c0 c1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (μ := 1/2^51) (E := 9/10/2^65) (by norm_num) (by norm_num)
  exact finite_of Q.low.1

theorem tan_place (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x7ff0000000000000) :
    let t := asif_m64_quarter_turns 0#32 u
    FiniteDD (tanQuotient t.r.hi t.r.lo t.j) := by
  intro t
  have real := quarter_turns_ends (cosine := 0#32) (by decide) lo hi
  have ht : t = asif_m64_quarter_turns 0#32 u := rfl
  rw [← ht] at real
  clear_value t
  obtain ⟨M, B, x, B0, B1, hq, hj, f1, f2, r1, r2, r0, r3, near⟩ := real
  obtain ⟨A, hA⟩ : ∃ A, A = if t.q.toNat % 2 = 1 then π/2 - B else B := ⟨_, rfl⟩
  have p := pi_pos
  have A0 : 1/2^64*(π/2) ≤ A := by rw [hA]; split <;> linarith
  have A1 : A ≤ (1 - 1/2^64)*(π/2) := by rw [hA]; split <;> linarith
  simp only [← hA] at near
  have pos : 0 < A := lt_of_lt_of_le (by positivity) A0
  have top : A < π/2 := lt_of_le_of_lt A1 (by linarith [show 0 < 1/2^64*(π/2) by positivity])
  exact quotient hj f1 f2 r1 r2 r0 r3 pos.le top.le near.1 near.2

/-- As in the proof of `Tanpi.guess_spec`. -/
theorem tanpi_place {g : W64} (fg : finite g) (lo : 1/2^60 ≤ real64 g) (hi : real64 g < 1/2) :
    FiniteDD (tanpiQuotient g) := by
  obtain ⟨N, N1, i, fd, e, d1, d0, z0, z1, a0, a1⟩ := Tanpi.split_ends fg lo hi
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  unfold tanpiQuotient
  extract_lets n d p
  change (d2i32 n).toNat = N at i
  change finite d at fd
  change real64 g = _ + real64 d at e
  change |real64 d| ≤ _ at d1
  change real64 d = 0 ∨ _ ≤ |real64 d| at d0
  change _ → _ ≤ real64 d at z0
  change _ → _ ≤ -real64 d at z1
  change |real64 d| ≤ _ at a0 a1
  have small : (1:ℝ)/2^900 ≤ 1/2^62 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨⟨f1, f2⟩, near, high, low⟩ := Turn.pair_spec fd
    (d1.trans (by have : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num); linarith))
    (d0.imp_right small.trans)
  change FiniteDD (tanQuotient (Turn.pair d).hi (Turn.pair d).lo (d2i32 n))
  clear_value p d n
  generalize d2i32 n = j at *
  generalize Turn.pair d = q at *
  have g0 : 0 < real64 g := lt_of_lt_of_le (by positivity) lo
  have form : π * j.toNat/512 + real64 q.hi + real64 q.lo - π * real64 g =
      realDD q - π * real64 d := by
    unfold realDD; rw [e, i]; ring
  unfold realDD at near form
  have a0 : |real64 d| ≤ π * real64 g := a0.trans (by nlinarith)
  have a1 : |real64 d| ≤ π/2 - π * real64 g := a1.trans (by nlinarith)
  refine quotient (A := π * real64 g) (by omega) f1 f2
    (high.trans (by norm_num at d1 ⊢; linarith)) low ?_ ?_ (by positivity) (by nlinarith) ?_ ?_
  · intro z
    have z0 := z0 (by omega)
    rw [abs_of_nonneg (le_trans (by positivity) z0)] at near
    exact Tanpi.high_ge z0 near low
  · intro z
    have z1 := z1 (by omega)
    rw [abs_of_nonpos (a := real64 d) (by linarith [show (0:ℝ) < 1/2^62 by positivity])] at near
    have := Tanpi.high_ge (h := -real64 q.hi) (l := -real64 q.lo) z1 (by
      refine le_trans (le_of_eq ?_) near
      rw [← abs_neg]
      congr 1; ring) (by rwa [abs_neg, abs_neg])
    linarith
  · rw [form]
    refine near.trans ?_
    calc |real64 d| /2^100 ≤ π * real64 g/2^100 := by gcongr
      _ ≤ _ := by gcongr <;> norm_num
  · rw [form]
    refine near.trans ?_
    calc |real64 d| /2^100 ≤ (π/2 - π * real64 g)/2^100 := by gcongr
      _ ≤ _ := by
        have : 0 ≤ π/2 - π * real64 g := (abs_nonneg _).trans a1
        gcongr <;> norm_num

/-! ### The angle of a point -/

theorem angle_le {Y X : ℝ} (hY : 0 < Y) (hX : 0 < X) (l : Bool) : |angleOf l Y X| ≤ 8 := by
  have a := arctan_pos.mpr (div_pos hY hX)
  have b := arctan_lt_pi_div_two (Y/X)
  have p := pi_lt_d2
  cases l <;> (unfold angleOf; simp only [Bool.cond_true, Bool.cond_false]; rw [abs_le]) <;>
    constructor <;> linarith

theorem bit_of {l : W} (h : l.toNat ≤ 1) : ∃ b : Bool, l = bit b := by
  rcases Nat.eq_zero_or_pos l.toNat with z | z
  · exact ⟨false, by apply BitVec.eq_of_toNat_eq; rw [z]; rfl⟩
  · exact ⟨true, by apply BitVec.eq_of_toNat_eq; rw [show l.toNat = 1 by omega]; rfl⟩

theorem angle_place {y x : Sdd} {Y X : ℝ} {l : W} (hl : l.toNat ≤ 1)
    (hy : Approx (1/2^52) (1/2^90) y Y) (hx : Approx (1/2^52) (1/2^90) x X)
    (Y0 : 1/2^64 ≤ Y) (X0 : 1/2^64 ≤ X) (Y1 : Y ≤ 2^64) (X1 : X ≤ 2^64)
    (lo : X ≤ 2^64*Y) (hi : Y ≤ 2^64*X) :
    Pair 0x4030000000000000 (asif_m64_atan_core y x l) := by
  obtain ⟨b, rfl⟩ := bit_of hl
  have pY : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have pX : 0 < X := lt_of_lt_of_le (by positivity) X0
  have mid {v : ℝ} (b : 1/2^64 ≤ v) (c : v ≤ 2^64) : Mid v := by
    rw [Mid, abs_of_pos (lt_of_lt_of_le (by positivity) b)]
    exact ⟨(one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans b,
      c.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  exact pair_of (atan_core_spec hy hx le_rfl le_rfl pY pX (mid Y0 Y1) (mid X0 X1) lo hi b)
    (by norm_num) (by norm_num) (angle_le pY pX b)

theorem word_approx (h : finite v) : Approx (1/2^52) (1/2^90) ⟨v, 0#64⟩ (real64 v) :=
  (Approx.word h).mono (by positivity) (by positivity)

/-- The largest number below 1. -/
theorem below_one (h0 : 0x3c80000000000000 ≤ v.toNat) (h1 : v.toNat < 0x3ff0000000000000) :
    finite v ∧ 1/2^55 ≤ real64 v ∧ real64 v < 1 ∧ 1/2^27 ≤ √(1 - real64 v^2) ∧
      √(1 - real64 v^2) ≤ 1 := by
  obtain ⟨f, e, lo, hi⟩ := positive h0 h1 (by norm_num)
  rw [power (E := 968) (by norm_num) (by norm_num)] at lo
  rw [power (E := 1023) (by norm_num) (by norm_num)] at hi
  norm_num at lo hi
  have c : real64 v ≤ point .binary64 (1022*2^52 + (2^52 - 1)) := by
    rw [e]; exact point_le (by omega)
  rw [Atan2.point_normal (by norm_num) (by norm_num)] at c
  norm_num at c
  refine ⟨f, by norm_num; exact lo, hi, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (real64 v)])

theorem leg_place (h0 : 0x3c80000000000000 ≤ v.toNat) (h1 : v.toNat < 0x3ff0000000000000) :
    Approx (1/2^52) (1/2^90) (asif_m64_atan_leg v) (√(1 - real64 v^2)) ∧
    In (asif_m64_atan_leg v).hi (.num 0x3e30000000000000 0x4000000000000000) ∧
      In (asif_m64_atan_leg v).lo (within 0x4000000000000000) := by
  obtain ⟨f, lo, hi, r0, r1⟩ := below_one h0 h1
  have h := atan_leg_spec f (le_trans (by norm_num) lo) hi
  refine ⟨h, ?_⟩
  generalize asif_m64_atan_leg v = r at *
  generalize √(1 - real64 v^2) = R at *
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) r0
  obtain ⟨a, b⟩ := h.hi (by norm_num) (by norm_num)
  have c := h.low.2
  have d := abs_le.mp h.near
  rw [abs_of_pos R0] at a b d
  have two : point .binary64 0x4000000000000000 = 2 := by
    rw [power (E := 1024) (by norm_num) (by norm_num)]; norm_num
  have least : point .binary64 0x3e30000000000000 = 1/2^28 := by
    rw [power (E := 995) (by norm_num) (by norm_num)]; norm_num
  have pos : 0 < real64 r.hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at a c
    have := abs_le.mp c
    unfold realDD at d
    norm_num at a d this
    linarith
  have hw := within_of (w := r.hi) (k := 0x4000000000000000) (by rw [two]; linarith) (by decide)
  refine ⟨?_, within_of (by rw [two]; linarith) (by decide)⟩
  have s : r.hi.toNat < 2^63 := by
    by_contra n
    linarith [(real64_code r.hi).2.2 (not_lt.mp n)]
  have g : 0x3e30000000000000 ≤ r.hi.toNat := by
    rw [← point_le_iff (f := .binary64), least, ← real64_pos s]
    rw [abs_of_pos pos] at a
    linarith
  obtain ⟨n, -, k⟩ := hw.has
  have e := AsIf.Machine.Range.key_eq r.hi
  rw [ite_eq_right (by omega)] at e
  exact ⟨n, by omega, k⟩

/-! ### The structure -/

/-- **The facts about finite results** that the machine proofs use. -/
theorem places : Places where
  tan _ lo hi := tan_place lo hi
  tanpi g lo hi := by
    obtain ⟨f, -, a, b⟩ := positive lo hi (by norm_num)
    rw [power (E := 963) (by norm_num) (by norm_num)] at a
    rw [power (E := 1022) (by norm_num) (by norm_num)] at b
    norm_num at a b
    exact tanpi_place f (by norm_num; linarith) (by linarith)
  sinh a lo hi := by
    obtain ⟨f, -, c, d⟩ :=
      positive lo (hi.trans (by norm_num : _ < 0x4050000000000000)) (by norm_num)
    rw [power (E := 997) (by norm_num) (by norm_num)] at c
    rw [power (E := 1029) (by norm_num) (by norm_num)] at d
    norm_num at c d
    exact finite_of (HyperParts.sinh_pair f (by norm_num; linarith) (by linarith)).low.1
  cosh a lo hi := by
    obtain ⟨f, -, c, d⟩ :=
      positive lo (hi.trans (by norm_num : _ < 0x4050000000000000)) (by norm_num)
    rw [power (E := 996) (by norm_num) (by norm_num)] at c
    rw [power (E := 1029) (by norm_num) (by norm_num)] at d
    norm_num at c d
    exact finite_of (HyperParts.cosh_pair f (by linarith) (by linarith)).low.1
  tanh a lo hi := by
    obtain ⟨f, -, c, d⟩ :=
      positive lo (hi.trans (by norm_num : _ < 0x4040000000000000)) (by norm_num)
    rw [power (E := 996) (by norm_num) (by norm_num)] at c
    rw [power (E := 1028) (by norm_num) (by norm_num)] at d
    norm_num at c d
    exact finite_of (HyperParts.tanh_pair f (by norm_num; linarith) (by linarith)).low.1
  leg _ h0 h1 := (leg_place h0 h1).2
  asin v h0 h1 := by
    obtain ⟨f, lo, hi, r0, r1⟩ := below_one (by omega) h1
    exact angle_place (by decide) (word_approx f) (leg_place (by omega) h1).1
      (le_trans (by norm_num) lo) (le_trans (by norm_num) r0) (by linarith) (by linarith)
      (by linarith) (by linarith)
  acos v left h0 h1 hl := by
    obtain ⟨f, lo, hi, r0, r1⟩ := below_one h0 h1
    exact angle_place hl (leg_place h0 h1).1 (word_approx f)
      (le_trans (by norm_num) r0) (le_trans (by norm_num) lo) (by linarith) (by linarith)
      (by linarith) (by linarith)
  atan v lo hi := by
    obtain ⟨f, -, c, d⟩ := positive lo hi (by norm_num)
    rw [power (E := 987) (by norm_num) (by norm_num)] at c
    rw [power (E := 1079) (by norm_num) (by norm_num)] at d
    norm_num at c d
    have v0 : 0 < real64 v := by linarith
    refine pair_of (atan_word_spec f (by norm_num; linarith) (by linarith)) (by norm_num)
      (by norm_num) ?_
    have := angle_le v0 one_pos false
    rwa [angleOf, Bool.cond_false, div_one] at this
  atan2 v u left v0 v1 u0 u1 hl := by
    obtain ⟨f, -, a, b⟩ := positive v0 v1 (by norm_num)
    obtain ⟨g, -, c, d⟩ := positive u0 u1 (by norm_num)
    rw [power (E := 961) (by norm_num) (by norm_num)] at a
    rw [power (E := 1085) (by norm_num) (by norm_num)] at b
    rw [power (E := 1023) (by norm_num) (by norm_num)] at c
    rw [power (E := 1024) (by norm_num) (by norm_num)] at d
    norm_num at a b c d
    exact angle_place hl (word_approx f) (word_approx g) (by norm_num; linarith)
      (by norm_num; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  fast b a left b0 b1 a0 a1 hl := by
    obtain ⟨l, rfl⟩ := bit_of hl
    obtain ⟨-, N, E, hb⟩ := Atan2.f2d_bits b0 b1
    obtain ⟨-, M, F, ha⟩ := Atan2.f2d_bits a0 a1
    have h := (Atan2.fast_spec hb.bits ha.bits l).2
    have t := angle_le hb.bits.pos ha.bits.pos l
    have s : (1:ℝ)/2^895 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    refine within_of ?_ (by decide)
    rw [point16]
    have := abs_sub_abs_le_abs_sub (real64 (asif_m64_atan2_fast (f2d b) (f2d a) (bit l)))
      (angleOf l (real64 (f2d b)) (real64 (f2d a)))
    have := le_abs_self (angleOf l (real64 (f2d b)) (real64 (f2d a)))
    linarith

end AsIfReal.Machine
