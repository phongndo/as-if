import AsIf.MathCore.ErfInvRuns
import AsIf.MathCore.ErffTiny

/-!
Arguments below `2^-25`: `erfinvf` rounds `√π/2*x`. With `x = M/2^(23+K)` one sweep of `M` covers every `K`, as for
`erff`: the product has to stay away from all multiples of `2^-25` below 1 and of `2^-24` from 1 on. The units are `2^-161`.
-/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Alg Packed Sweep Poly
open Cell (forceInts forceInts_eq)
open Erf (Band tinyInside tinyInside_sound TinySide)

set_option maxRecDepth 100000
set_option exponentiation.threshold 6000
set_option Elab.async false

/-- `√π/2` in units of `2^-98`. -/
def rho : Nat := 280856523497151752110853891099
/-- `M*iRate` is `√π/2*M/2^23`. -/
def iRate : Nat := rho*2^40

/-- The product of the stored constant with the significand `M/2^23`. -/
def iProd (M : Nat) : DF := asif_df_mul_f halfSpi (BitVec.ofNat 32 (0x3f800000 + (M - 2^23)))

/-- The product reaches 1 at this significand. -/
def iCross : Nat := 9465531

/-- The multiples of `2^-h` are the odd multiples and, after a shift, the even ones. -/
def iTinies : List (Band × Bool) := [
  (⟨8388608, 1076923, 25, 15, 4, 141, 1264421949062283265, 50537934963169958019416981505, [8905321, 9233984]⟩, false),
  (⟨8388608, 1076923, 25, 15, 4, 141, 1264421949062283265, 50537934963169958019416981505, []⟩, true),
  (⟨9465531, 7311685, 24, 15, 4, 141, 395452129956225613825, 50537934963169958019416981505, []⟩, false),
  (⟨9465531, 7311685, 24, 15, 4, 141, 395452129956225613825, 50537934963169958019416981505,
    [12092870, 12421533, 12750196, 13078859]⟩, true)]

def iLine (h : Nat) (even : Bool) : List Int := [cond even (2^(161-h)) 0, iRate, 0, 0]

noncomputable def iTinyClear (u : Band × Bool) : Bool :=
  Nat.beq u.1.e 141 && Nat.beq u.1.D (20902*2^81+1) && forceInts (iLine u.1.h u.2) fun L => u.1.clear L 161 0

noncomputable def iTinyRun (u : Band × Bool) (M : Nat) : Bool :=
  Nat.ble (u.1.lo+u.1.n) M || dfMulWordF halfSpi (BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) fun r =>
  forceInt ((val r.hi + val r.lo)*2^12) fun V => forceInt (iRate*M : Nat) fun P => tinyInside V P (2^(161-u.1.h))

theorem iTiny_clear : (iTinies.all iTinyClear) = true := by decide +kernel
theorem iTiny_runs : (iTinies.all fun u => u.1.skip.all (iTinyRun u)) = true := by decide +kernel

/-- Every boundary is on the same side of the unrounded product and of the exact value. -/
theorem iTiny_side {M : Nat} (lo : 2^23 ≤ M) (hi : M < 2^24)
    (near : ((val (iProd M).hi + val (iProd M).lo)*2^12 - (iRate*M : Nat)).natAbs ≤ 20902*2^101) {s : Nat} (hs : s < 160)
    {z : Int} (hz : z % 2 = 1) :
    TinySide ((val (iProd M).hi + val (iProd M).lo)*2^12) (iRate*M : Nat) (if M < iCross then 2^136 else 2^137) s z := by
  -- The band for the parity of the multiple.
  obtain ⟨u, hu, h1, h2, h3, h4⟩ : ∃ u ∈ iTinies, u.1.lo ≤ M ∧ M < u.1.lo+u.1.n ∧
      (2:Int)^(161-u.1.h) = (if M < iCross then 2^136 else 2^137) ∧ u.2 = decide (0 < s) := by
    unfold iCross
    rcases Nat.lt_or_ge M 9465531 with c | c <;> rcases Nat.eq_zero_or_pos s with d | d
    · exact ⟨_, .head _, by change 8388608 ≤ M; omega, by change M < 8388608+1076923; omega,
        (ite_eq_left c).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.head _), by change 8388608 ≤ M; omega, by change M < 8388608+1076923; omega,
        (ite_eq_left c).symm, (decide_eq_true d).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), by change 9465531 ≤ M; omega, by change M < 9465531+7311685; omega,
        (ite_eq_right (by omega)).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by change 9465531 ≤ M; omega, by change M < 9465531+7311685; omega,
        (ite_eq_right (by omega)).symm, (decide_eq_true d).symm⟩
  rw [← h3]
  have H0 : (0:Int) < 2^(161-u.1.h) := by exact_mod_cast Nat.pow_pos (n := 161-u.1.h) (show 0 < 2 by decide)
  by_cases mem : M ∈ u.1.skip
  · have r := List.all_eq_true.mp (List.all_eq_true.mp iTiny_runs u hu) M mem
    unfold iTinyRun at r
    rw [show Nat.ble (u.1.lo+u.1.n) M = false by rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega,
      Bool.false_or, dfMulWordF_eq, forceInt_eq, forceInt_eq] at r
    exact tinyInside_sound H0 r hs hz
  · have c := List.all_eq_true.mp iTiny_clear u hu
    simp only [iTinyClear, forceInts_eq, Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨⟨e, d⟩, c⟩ := c
    obtain ⟨y, y1, y2⟩ : ∃ y : Int, y%2 = 1 ∧ y = z*2^s + (if u.2 then 1 else 0) := by
      refine ⟨_, ?_, rfl⟩
      rw [h4]
      rcases Nat.eq_zero_or_pos s with rfl | p
      · simpa using hz
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' p
        rw [decide_eq_true p, ite_eq_left rfl, Int.pow_succ, ← Int.mul_assoc]
        omega
    have far := Band.clear_sound c h1 h2 mem y1
    have ev : eval (iLine u.1.h u.2) ((M:Int)-0) = (iRate*M : Nat) + (if u.2 then (2:Int)^(161-u.1.h) else 0) := by
      unfold iLine
      simp only [eval]
      cases u.2 <;> simp <;> grind
    rw [ev, e, d, show 161-141 = 20 by decide, y2] at far
    generalize (val (iProd M).hi + val (iProd M).lo)*2^12 = V at *
    generalize ((iRate*M : Nat) : Int) = P at *
    generalize (2:Int)^(161-u.1.h) = H at *
    unfold TinySide
    generalize z*2^s = n at *
    have far : (20902*2^81+1)*2^20 ≤ (P - n*H).natAbs := by
      cases hb : u.2
      · simpa [hb] using far
      · simp only [hb, ↓reduceIte] at far
        rwa [show P + H - (n+1)*H = P - n*H by grind] at far
    generalize n*H = B at *
    omega

end AsIf.ErfInv
