import AsIfReal.Math64.Sinpi
import AsIfReal.Math64.TanCore
import AsIf.Math64.Source.Tanpi

/-!
**`as_if_tanpi_cr` rounds `tan(π x)` correctly for every binary64 `x`**: `tanpi_correct` for the
finite ones, with the zeros of the integers and the infinities at the poles, and `tanpi_special` for
the infinities and NaNs.
-/

namespace AsIfReal.Math64.Tanpi
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineSign Turn

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {g : W64}

/-! The guess -/

/-- The high word of `π d` for `d > 0`. -/
theorem high_ge {h l d : ℝ} (d0 : 1/2^62 ≤ d) (near : |h + l - π * d| ≤ d/2^100)
    (low : |l| ≤ |h| /2^51) : 1/2^64 ≤ h := by
  have p0 := pi_gt_three
  have a := abs_le.mp near
  have b := abs_le.mp low
  have : 3 * d ≤ π * d := by gcongr
  rcases abs_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at b <;> norm_num at a b d0 ⊢ <;>
    linarith [a.1, b.2]

/-- `g = N/512 + d`, and `π d` is small against the distance from both ends of the quarter turn. -/
theorem split_ends (fg : finite g) (lo : 1/2^60 ≤ real64 g) (hi : real64 g < 1/2) :
    let n := drint (dmul g 0x4080000000000000#64)
    let d := dfma n (dneg 0x3f60000000000000#64) g
    ∃ N : ℕ, N ≤ 256 ∧ (d2i32 n).toNat = N ∧ finite d ∧ real64 g = N/512 + real64 d ∧
      |real64 d| ≤ 1/1024 ∧ (real64 d = 0 ∨ 1/2^62 ≤ |real64 d|) ∧
      (N = 0 → 1/2^62 ≤ real64 d) ∧ (N = 256 → 1/2^62 ≤ -real64 d) ∧
      |real64 d| ≤ real64 g ∧ |real64 d| ≤ 1/2 - real64 g := by
  intro n d
  obtain ⟨N, N1, i, fr, er, r1, r0⟩ := split_spec fg lo hi.le
  change finite d at fr
  change real64 d = _ at er
  change |real64 d| ≤ _ at r1
  change real64 d = 0 ∨ _ ≤ |real64 d| at r0
  have g0 : 0 < real64 g := lt_of_lt_of_le (by positivity) lo
  have e : real64 g = N/512 + real64 d := by rw [er]; ring
  have b := abs_le.mp r1
  refine ⟨N, N1, i, fr, e, r1, r0, fun z => ?_, fun z => ?_, ?_, ?_⟩
  · rw [z, Nat.cast_zero, zero_div, zero_add] at e
    rw [← e] at r0 ⊢
    rw [abs_of_pos g0] at r0
    exact r0.resolve_left g0.ne'
  · rw [z] at e
    push_cast at e
    have neg : real64 d < 0 := by linarith
    rw [abs_of_neg neg] at r0
    exact r0.resolve_left neg.ne
  · rcases Nat.eq_zero_or_pos N with z | z
    · rw [z, Nat.cast_zero, zero_div, zero_add] at e
      rw [← e, abs_of_pos g0]
    · have : (1:ℝ) ≤ N := by exact_mod_cast z
      linarith
  · rcases N1.eq_or_lt with z | z
    · rw [z] at e
      push_cast at e
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (N:ℝ) ≤ 255 := by exact_mod_cast (show N ≤ 255 by omega)
      linarith

/-- **The first guess** from `2^-60` to `1/2`. -/
theorem guess_spec (fg : finite g) (lo : 1/2^60 ≤ real64 g) (hi : real64 g < 1/2) :
    DdRound.Right (tan (π * real64 g)) (asif_m64_tanpi_guess g) := by
  obtain ⟨N, N1, i, fd, e, d1, d0, z0, z1, a0, a1⟩ := split_ends fg lo hi
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  unfold asif_m64_tanpi_guess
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
  obtain ⟨⟨f1, f2⟩, near, high, low⟩ := pair_spec fd
    (d1.trans (by have : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num); linarith))
    (d0.imp_right small.trans)
  change DdRound.Right _ (asif_m64_tan_guess (pair d).hi (pair d).lo (d2i32 n))
  clear_value p d n
  generalize d2i32 n = j at *
  generalize pair d = q at *
  have g0 : 0 < real64 g := lt_of_lt_of_le (by positivity) lo
  have form : π * j.toNat/512 + real64 q.hi + real64 q.lo - π * real64 g =
      realDD q - π * real64 d := by
    unfold realDD; rw [e, i]; ring
  unfold realDD at near form
  have a0 : |real64 d| ≤ π * real64 g := a0.trans (by nlinarith)
  have a1 : |real64 d| ≤ π/2 - π * real64 g := a1.trans (by nlinarith)
  refine TanCore.tan_right (by omega) f1 f2 (high.trans (by norm_num at d1 ⊢; linarith)) low
    ?_ ?_ (by positivity) (by nlinarith) ?_ ?_
  · intro z
    have z0 := z0 (by omega)
    rw [abs_of_nonneg (le_trans (by positivity) z0)] at near
    exact high_ge z0 near low
  · intro z
    have z1 := z1 (by omega)
    rw [abs_of_nonpos (a := real64 d) (by linarith [show (0:ℝ) < 1/2^62 by positivity])] at near
    have := high_ge (h := -real64 q.hi) (l := -real64 q.lo) z1 (by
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

/-- **The guess below `2^-60`**: the tangent is as close to its argument as the sine. -/
theorem tiny_right (fg : finite g) (g0 : 0 < real64 g) (g1 : real64 g < 1/2^60) :
    DdRound.Right (tan (π * real64 g)) (asif_m64_sinpi_tiny g) := by
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  have z0 : 0 < π * real64 g := by positivity
  have z1 : π * real64 g ≤ 1/2^58 := by
    calc π * real64 g ≤ 4 * (1/2^60) := by gcongr; linarith
      _ = _ := by norm_num
  have lo := (lt_tan z0 (by norm_num at z1 ⊢; linarith)).le
  have hi : tan (π * real64 g) ≤ π * real64 g * (1 + 1/2^110) := by
    refine (TanCore.tan_upper z0 (by norm_num at z1 ⊢; linarith)).trans ?_
    have : (π * real64 g)^2 ≤ (1/2^58)^2 := by gcongr
    gcongr
    exact this.trans (by norm_num)
  obtain ⟨sure, unsure⟩ := tiny_near fg g0 g1
    ((mul_le_of_le_one_right z0.le (by norm_num)).trans lo) hi
    (hi.trans (by norm_num at z1 ⊢; linarith))
  exact ⟨sure, fun h => ⟨lt_trans (unsure h).1 (by norm_num), (unsure h).2⟩⟩

/-! The exact step -/

/-- The value is no midpoint. For `g = 1/4` it is 1, and else it is irrational. -/
theorem no_midpoint {c : W64} {m s : ℕ} (m0 : 0 < m) (ms : 2 * m < 2^s)
    (lo : point .binary64 c.toNat < tan (π * (m/2^s)))
    (hi : tan (π * (m/2^s)) < point .binary64 (c.toNat + 1)) (a b : ℤ)
    (h : cut .binary64 c.toNat = a * 2^b) : tan (π * (m/2^s)) ≠ cut .binary64 c.toNat := by
  have p : (0:ℝ) < 2^s := by positivity
  have m1 : (0:ℝ) < m := by exact_mod_cast m0
  have ms : (2:ℝ) * m < 2^s := by exact_mod_cast ms
  by_cases q : (m:ℝ)/2^s = 1/4
  · rw [q, mul_one_div, tan_pi_div_four] at lo hi
    obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
      (by norm_num) (by norm_num)
    rw [real64_pos (by decide), show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
      show (2:ℝ)^(((1023:ℕ):ℤ) - 1023) = 1 by norm_num] at o
    rw [← o] at lo hi
    have lo := not_le.mp fun h => absurd (point_le (f := .binary64) h) (not_le.mpr lo)
    have hi := not_le.mp fun h => absurd (point_le (f := .binary64) h) (not_le.mpr hi)
    omega
  · rw [h, TrigSide.dyadic_nat]
    refine tan_pi_mul_ne_dyadic a b fun j hj => q ?_
    rw [← TrigSide.dyadic_nat] at hj
    have r0 : (0:ℝ) < m/2^s := by positivity
    have r1 : (m:ℝ)/2^s < 1/2 := by rw [div_lt_iff₀ p]; linarith
    have j0 : (0:ℝ) < j := by linarith
    have j1 : (j:ℝ) < 2 := by linarith
    have j0 : 0 < j := by exact_mod_cast j0
    have j1 : j < 2 := by exact_mod_cast j1
    obtain rfl : j = 1 := by omega
    push_cast at hj
    linarith

/-- **The exact step** rounds a value between two neighbors, from some amount of fuel on. -/
theorem near_spec {r : Sguess} {T : ℝ} (sg : g.toNat < 2^63) (g0 : 0 < real64 g)
    (g1 : real64 g < 1/2) (hT : T = tan (π * real64 g)) (T1 : T < 2^64) (h : DdRound.Right T r)
    (u : r.sure = 0#32) :
    ∃ n y, Nearest64 T y ∧ ∀ fuel ≥ n, asif_m64_tanpi_near fuel g r.c = some y := by
  obtain ⟨hc, l, l'⟩ := h.2 u
  obtain ⟨m54, cut⟩ := TanCore.mid_args hc (l.trans T1)
  have hg := Sinpi.small_word sg g1.le
  have parts := fields hg
  have en : (BitVec.setWidth 32 (g >>> 52)).toNat = g.toNat/2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have form (fuel : ℕ) : asif_m64_tanpi_near fuel g r.c =
      match asif_m64_tanpi_above fuel (cond (BitVec.setWidth 32 (g >>> 52) == 0#32)
          (g &&& 0xfffffffffffff#64) ((g &&& 0xfffffffffffff#64) ||| 0x10000000000000#64))
        ((cond (BitVec.setWidth 32 (g >>> 52) == 0#32) 0x432#32
          (0x433#32 - BitVec.setWidth 32 (g >>> 52))) &&& 2047#32)
        ((asif_m64_mid r.c).m >>> 10) ((0#32 - (asif_m64_mid r.c).e) &&& 2047#32) with
      | none => none
      | some side => some (r.c + BitVec.setWidth 64 side) := rfl
  simp only [form]
  dsimp only at parts
  have mask : (cond (BitVec.setWidth 32 (g >>> 52) == 0#32) 0x432#32
      (0x433#32 - BitVec.setWidth 32 (g >>> 52))) &&& 2047#32 =
      cond (BitVec.setWidth 32 (g >>> 52) == 0#32) 0x432#32
        (0x433#32 - BitVec.setWidth 32 (g >>> 52)) := by
    generalize BitVec.setWidth 32 (g >>> 52) = e at *
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (2047#32).toNat = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    refine Nat.mod_eq_of_lt ?_
    cases e == 0#32
    · rw [Bool.cond_false, BitVec.toNat_sub, show (0x433#32).toNat = 1075 from rfl]; omega
    · rw [Bool.cond_true]; decide
  rw [mask]
  generalize cond (BitVec.setWidth 32 (g >>> 52) == 0#32)
    (g &&& 0xfffffffffffff#64) ((g &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) = m at *
  generalize cond (BitVec.setWidth 32 (g >>> 52) == 0#32) 0x432#32
    (0x433#32 - BitVec.setWidth 32 (g >>> 52)) = s at *
  obtain ⟨m53, eg⟩ := parts
  have p : (0:ℝ) < 2^s.toNat := by positivity
  rw [← eg] at g0 g1 hT
  have m0 : 0 < m.toNat := by exact_mod_cast (div_pos_iff_of_pos_right p).mp g0
  have ms : 2 * m.toNat < 2^s.toNat := by
    rw [div_lt_iff₀ p] at g1
    have : (2:ℝ) * m.toNat < 2^s.toNat := by linarith
    exact_mod_cast this
  have ne : T ≠ AsIfReal.Math64.cut .binary64 r.c.toNat := by
    rw [hT] at l l' ⊢
    refine no_midpoint m0 ms l l' ((value Format.binary64.n r.c.toNat +
      value Format.binary64.n (r.c.toNat+1) : ℕ) : ℤ) (-((Format.binary64.q+1 : ℕ):ℤ)) ?_
    unfold AsIfReal.Math64.cut
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, Int.cast_natCast]
  obtain ⟨n, all⟩ := tanpi_above_ends m s ((asif_m64_mid r.c).m >>> 10)
    ((0#32 - (asif_m64_mid r.c).e) &&& 2047#32) m0 ms (by omega) m54 (by rwa [cut, ← hT])
  rw [cut, ← hT] at all
  exact ⟨n, _, h.side u ne rfl, fun fuel hf => by rw [all fuel hf]⟩

/-! The program -/

/-- The guess for `0 < g < 1/2`. -/
def guess (g : W64) : Sguess :=
  cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_tanpi_guess g)

/-- The program after the reduction, for any guess and any exact step. -/
def body (G : W64 → Sguess) (N : ℕ → W64 → W64 → Option W64) (fuel : ℕ) (x : W64) (t : Sturn) :
    Option W64 :=
  cond (deq t.f 0#64) (some ((x ^^^ (t.odd <<< 63)) &&& 0x8000000000000000#64)) <|
  let sign : W64 := (x ^^^ t.f) &&& 0x8000000000000000#64
  let g : W64 := dabs t.f
  cond (deq g 0x3fe0000000000000#64) (some (sign ||| 0x7ff0000000000000#64)) <|
  let r : Sguess := G g
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel g r.c with
  | none => none
  | some c => some (sign ||| c)

variable {x : W64}

theorem function_eq (fuel : ℕ) (fx : finite x) : as_if_tanpi_cr fuel x =
    body guess asif_m64_tanpi_near fuel x (asif_m64_half_turns (dabs x)) := by
  have form : as_if_tanpi_cr fuel x = cond (BitVec.ule 0x7ff0000000000000#64 (dabs x))
    (some (dsub x x)) (body guess asif_m64_tanpi_near fuel x (asif_m64_half_turns (dabs x))) := rfl
  rw [form, finite_test fx, Bool.cond_false]

theorem half_word : finite 0x3fe0000000000000#64 ∧ real64 0x3fe0000000000000#64 = 1/2 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3fe0000000000000#64) (b := 1022) (by decide)
    (by norm_num) (by norm_num)
  exact ⟨f, by rw [e]; norm_num⟩

/-- **`as_if_tanpi_cr` returns the rounding of `tan(π x)`** for every finite `x` but the integers
and their halves, for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.tanpi_correct (fx : finite x)
    (h : ∀ j : ℤ, 2 * real64 x ≠ j) :
    ∃ n y, Rounds64 (tan (π * real64 x)) y ∧ ∀ fuel ≥ n, as_if_tanpi_cr fuel x = some y := by
  obtain ⟨k, ft, ek, f1, odd, -⟩ := half_turns (finite_dabs.mpr fx)
    (by rw [real64_dabs]; exact abs_nonneg _)
  simp only [function_eq _ fx]
  generalize asif_m64_half_turns (dabs x) = t at *
  rw [real64_dabs] at ek
  have no (j : ℤ) : 2 * |real64 x| ≠ j := by
    rcases abs_choice (real64 x) with a | a <;> rw [a]
    · exact h j
    · intro c; exact h (-j) (by push_cast; linarith)
  have z : real64 t.f ≠ 0 := by
    intro z
    exact no (2*k) (by rw [ek, z]; push_cast; ring)
  have half : |real64 t.f| ≠ 1/2 := by
    intro c
    rcases abs_choice (real64 t.f) with a | a <;> rw [a] at c
    · exact no (2*k+1) (by rw [ek, c]; push_cast; ring)
    · exact no (2*k-1) (by rw [ek, show real64 t.f = -(1/2) by linarith]; push_cast; ring)
  have g1 : |real64 t.f| < 1/2 := lt_of_le_of_ne f1 half
  have fg := finite_dabs.mpr ft
  have zero : deq t.f 0#64 = false := Bool.eq_false_iff.mpr (by
    rw [Ne, deq_iff ft finite_zero, real64_zero]; exact z)
  have pole : deq (dabs t.f) 0x3fe0000000000000#64 = false := Bool.eq_false_iff.mpr (by
    rw [Ne, deq_iff fg half_word.1, half_word.2, real64_dabs]; exact half)
  have sg := dabs_small t.f
  unfold body
  simp only [zero, pole, Bool.cond_false]
  have inner : tan (π * real64 t.f) = cond (isNeg t.f) (-tan (π * real64 (dabs t.f)))
      (tan (π * real64 (dabs t.f))) := by
    rw [real64_dabs]
    conv_lhs => rw [real_sign t.f]
    cases isNeg t.f
    · rfl
    · rw [Bool.cond_true, Bool.cond_true, mul_neg, tan_neg]
  have value : tan (π * real64 x) = cond (isNeg x) (-tan (π * real64 t.f))
      (tan (π * real64 t.f)) := by
    have e : tan (π * |real64 x|) = tan (π * real64 t.f) := by
      rw [ek, show π * (k + real64 t.f) = π * real64 t.f + k * π by ring, tan_add_nat_mul_pi]
    conv_lhs => rw [real_sign x]
    cases isNeg x
    · exact e
    · rw [Bool.cond_true, Bool.cond_true, mul_neg, tan_neg, e]
  have g0 : 0 < real64 (dabs t.f) := by rw [real64_dabs]; exact abs_pos.mpr z
  rw [← real64_dabs] at g1
  generalize dabs t.f = g at *
  obtain ⟨f60, e60⟩ := real64_power (w := 0x3c30000000000000#64) (b := 963) (by decide)
    (by norm_num) (by norm_num)
  have c60 := dlt_iff fg f60
  rw [e60, show (2:ℝ)^(((963:ℕ):ℤ) - 1023) = 1/2^60 by norm_num] at c60
  have p0 := pi_gt_three
  have p1 := pi_lt_d2
  have pos : 0 < tan (π * real64 g) :=
    tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)
  -- The value is below `2^64`, and the guess is right.
  have both : tan (π * real64 g) < 2^64 ∧ DdRound.Right (tan (π * real64 g)) (guess g) := by
    unfold guess
    by_cases c : real64 g < 1/2^60
    · rw [c60.mpr c, Bool.cond_true]
      refine ⟨TanCore.tan_below (by positivity) ?_, tiny_right fg g0 c⟩
      norm_num at c ⊢; nlinarith
    · rw [Bool.eq_false_iff.mpr (mt c60.mp c), Bool.cond_false]
      refine ⟨TanCore.tan_below (by positivity) ?_, guess_spec fg (not_lt.mp c) g1⟩
      obtain ⟨N, N1, -, -, e, d1, -, -, z1, -⟩ := split_ends fg (not_lt.mp c) g1
      have : real64 g ≤ 1/2 - 1/2^62 := by
        rcases N1.eq_or_lt with a | a
        · have z1 := z1 a
          rw [a] at e
          push_cast at e
          linarith
        · have : (N:ℝ) ≤ 255 := by exact_mod_cast (show N ≤ 255 by omega)
          have := (abs_le.mp d1).2
          norm_num; linarith
      norm_num at this ⊢; nlinarith
  obtain ⟨T1, right⟩ := both
  generalize guess g = r at *
  obtain ⟨n, y, near, all⟩ : ∃ n y, Nearest64 (tan (π * real64 g)) y ∧ ∀ fuel ≥ n,
      (cond (r.sure != 0#32) (some (((x ^^^ t.f) &&& 0x8000000000000000#64) ||| r.c))
        (match asif_m64_tanpi_near fuel g r.c with
        | none => none
        | some c => some (((x ^^^ t.f) &&& 0x8000000000000000#64) ||| c))) =
          some (((x ^^^ t.f) &&& 0x8000000000000000#64) ||| y) := by
    by_cases c : r.sure = 0#32
    · obtain ⟨n, y, near, all⟩ := near_spec sg g0 g1 rfl T1 right c
      refine ⟨n, y, near, fun fuel hf => ?_⟩
      rw [c, all fuel hf]; rfl
    · refine ⟨0, r.c, right.1 c, fun fuel _ => ?_⟩
      rw [bne_iff_ne.mpr c, Bool.cond_true]
  have result := signed pos near (isNeg (x ^^^ t.f))
  have total : tan (π * real64 x) = cond (isNeg (x ^^^ t.f)) (-tan (π * real64 g))
      (tan (π * real64 g)) := by
    rw [value, inner, neg_xor]
    cases isNeg x <;> cases isNeg t.f <;> simp
  rw [← sign_word, ← total] at result
  exact ⟨n, _, result, all⟩

/-- **An integer gives a zero**, with the sign of `x` for an even one and the other sign for an odd
one: `+0` for a positive even or a negative odd integer, and `-0` for the others. -/
theorem _root_.AsIfReal.Math64.tanpi_zeros (fuel : ℕ) (fx : finite x) {j : ℤ}
    (h : real64 x = j) : as_if_tanpi_cr fuel x =
      some (if x.toNat < 2^63 ↔ j % 2 = 0 then 0#64 else 0x8000000000000000#64) := by
  obtain ⟨k, ft, ek, f1, odd, -⟩ := half_turns (finite_dabs.mpr fx)
    (by rw [real64_dabs]; exact abs_nonneg _)
  rw [function_eq _ fx]
  generalize asif_m64_half_turns (dabs x) = t at *
  rw [real64_dabs, h, ← Int.cast_abs] at ek
  have f1 := abs_le.mp f1
  have e : (|j| : ℤ) = k := by
    have a : ((|j| - k : ℤ) : ℝ) < 1 := by push_cast at ek ⊢; linarith
    have b : (-1:ℝ) < ((|j| - k : ℤ) : ℝ) := by push_cast at ek ⊢; linarith
    have a : |j| - k < 1 := by exact_mod_cast a
    have b : -1 < |j| - k := by exact_mod_cast b
    omega
  have z : real64 t.f = 0 := by
    rw [e] at ek; push_cast at ek; linarith
  have parity : decide (k % 2 = 1) = !decide (j % 2 = 0) := by
    rw [← decide_not]
    exact decide_eq_decide.mpr (by rcases abs_choice j with a | a <;> omega)
  unfold body
  rw [(deq_iff ft finite_zero).mpr (by rw [z, real64_zero]), Bool.cond_true, sign_word, neg_xor,
    Sinpi.neg_shift, odd, Nat.mod_mod, parity, isNeg]
  have code : decide (2^63 ≤ x.toNat) = !decide (x.toNat < 2^63) := by
    rw [← decide_not]
    exact decide_eq_decide.mpr not_lt.symm
  rw [code]
  by_cases a : x.toNat < 2^63 <;> by_cases b : j % 2 = 0
  · rw [decide_eq_true a, decide_eq_true b, ite_eq_left (iff_of_true a b)]; rfl
  · rw [decide_eq_true a, decide_eq_false b, ite_eq_right fun h => b (h.mp a)]; rfl
  · rw [decide_eq_false a, decide_eq_true b, ite_eq_right fun h => a (h.mpr b)]; rfl
  · rw [decide_eq_false a, decide_eq_false b, ite_eq_left (iff_of_false a b)]; rfl

/-- **A pole gives an infinity**: `+∞` for `j + 1/2` with an even `j`, and `-∞` with an odd one. -/
theorem _root_.AsIfReal.Math64.tanpi_poles (fuel : ℕ) (fx : finite x) {j : ℤ}
    (h : real64 x = j + 1/2) : as_if_tanpi_cr fuel x =
      some (if j % 2 = 0 then 0x7ff0000000000000#64 else 0xfff0000000000000#64) := by
  obtain ⟨k, ft, ek, f1, -, tie⟩ := half_turns (finite_dabs.mpr fx)
    (by rw [real64_dabs]; exact abs_nonneg _)
  rw [function_eq _ fx]
  generalize asif_m64_half_turns (dabs x) = t at *
  rw [real64_dabs] at ek
  -- Two times the number is odd, so the rest is 1/2 or -1/2.
  obtain ⟨i, i1, ei⟩ : ∃ i : ℤ, i % 2 = 1 ∧ 2 * real64 t.f = i := by
    rcases abs_choice (real64 x) with a | a <;> rw [a, h] at ek
    · exact ⟨2*j + 1 - 2*k, by omega, by push_cast; linarith⟩
    · exact ⟨-(2*j + 1) - 2*k, by omega, by push_cast; linarith⟩
  have f2 := abs_le.mp f1
  have i2 : i = 1 ∨ i = -1 := by
    have a : (i:ℝ) ≤ 1 := by linarith
    have b : (-1:ℝ) ≤ i := by linarith
    have a : i ≤ 1 := by exact_mod_cast a
    have b : -1 ≤ i := by exact_mod_cast b
    omega
  have size : |real64 t.f| = 1/2 := by
    rcases i2 with rfl | rfl <;> push_cast at ei
    · rw [show real64 t.f = 1/2 by linarith]; norm_num
    · rw [show real64 t.f = -(1/2) by linarith]; norm_num
  have even := tie size
  have sf := real_sign t.f
  have sx := real_sign x
  have sign : isNeg (x ^^^ t.f) = !decide (j % 2 = 0) := by
    rw [neg_xor]
    have int (c : ℤ) (e : (j:ℝ) = c) : j = c := by exact_mod_cast e
    rw [size] at sf
    cases a : isNeg x <;> cases b : isNeg t.f <;> rw [a] at sx <;> rw [b] at sf <;>
      simp only [Bool.cond_true, Bool.cond_false] at sx sf
    · have := int k (by push_cast; linarith)
      rw [decide_eq_true (by omega)]; rfl
    · have := int (k-1) (by push_cast; linarith)
      rw [decide_eq_false (by omega)]; rfl
    · have := int (-k-1) (by push_cast; linarith)
      rw [decide_eq_false (by omega)]; rfl
    · have := int (-k) (by push_cast; linarith)
      rw [decide_eq_true (by omega)]; rfl
  have zero : deq t.f 0#64 = false := Bool.eq_false_iff.mpr (by
    rw [Ne, deq_iff ft finite_zero, real64_zero]
    intro c; rw [c, abs_zero] at size; norm_num at size)
  have pole : deq (dabs t.f) 0x3fe0000000000000#64 = true :=
    (deq_iff (finite_dabs.mpr ft) half_word.1).mpr (by rw [half_word.2, real64_dabs, size])
  unfold body
  simp only [zero, pole, Bool.cond_false, Bool.cond_true]
  rw [sign_word, sign]
  by_cases a : j % 2 = 0
  · rw [ite_eq_left a, decide_eq_true a]; rfl
  · rw [ite_eq_right a, decide_eq_false a]; rfl

/-- An infinity or a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.tanpi_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_tanpi_cr fuel x = some 0x7ff8000000000000#64 := by
  unfold as_if_tanpi_cr
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, special_test h, Bool.cond_true,
    dsub_self_special h]

end AsIfReal.Math64.Tanpi
