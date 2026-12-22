import AsIf.Float.Exact32
import AsIf.MathCore.Scale

/-!
The argument reduction of the base-2 exponentials: `n` is the integer nearest to `64*x`
and `r = x - n/64`. Both are exact.
-/

namespace AsIf.MathCore
open Grid Fused EFT EFT.Lane

theorem nearestInt_bounds (x : Int) {d : Nat} (hd : 0 < d) :
    2*x - d ≤ 2*(nearestInt x d*d) ∧ 2*(nearestInt x d*d) ≤ 2*x + d := by
  have a := Int.mul_ediv_add_emod x d
  have b := Int.emod_nonneg x (show (d:Int) ≠ 0 by omega)
  have c := Int.emod_lt_of_pos x (show (0:Int) < d by omega)
  unfold nearestInt
  dsimp only
  rw [Int.mul_comm] at a
  generalize x % (d:Int) = r at *
  split
  · rw [Int.add_mul, Int.one_mul]; omega
  · omega

/-- `rintf` of a word of moderate size. -/
theorem rint_spec {a : W} (fa : finite a) (small : (val a).natAbs ≤ 2^170) :
    ∃ n : Int, finite (rintf a) ∧ val (rintf a) = n*2^149 ∧ toInt (rintf a) = BitVec.ofInt 32 n ∧
      2*val a - 2^149 ≤ 2*(n*2^149) ∧ 2*(n*2^149) ≤ 2*val a + 2^149 := by
  have b := nearestInt_bounds (val a) (d := 2^149) (Nat.pow_pos (by decide))
  have shape : rintf a = store (nearestInt (val a) (2^149)*2^149) (decide (F.sign ≤ a.toNat)) := by
    unfold rintf integral ofInteger
    exact ite_eq_left fa
  refine ⟨nearestInt (val a) (2^149), ?_⟩
  generalize nearestInt (val a) (2^149) = n at *
  have cast : ((2^149 : Nat) : Int) = 2^149 := by decide +kernel
  rw [cast] at b
  have fit : Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ a.toNat))).exact fit
  rw [← shape] at r
  refine ⟨r.1, r.2, ?_, b.1, b.2⟩
  unfold toInt
  rw [r.2, Int.mul_tdiv_cancel _ (by decide)]

/-- What the first three C statements compute. `n/64` is nearest to `x`, and `r` is the rest. -/
structure Reduced (x : W) (n : Int) (r : W) : Prop where
  int : toInt (rintf (fmul x 0x42800000#32)) = BitVec.ofInt 32 n
  fin : finite r
  rest : val r = val x - n*2^143
  small : 2*(val r).natAbs ≤ 2^143
  bound : n.natAbs ≤ 2^15

theorem reduce {x : W} (fx : finite x) (hx : (val x).natAbs ≤ 2^157) :
    ∃ n : Int, Reduced x n (fmaf (rintf (fmul x 0x42800000#32)) (fneg 0x3c800000#32) x) := by
  obtain ⟨m, s, e, hm, norm, hs⟩ := mantissa fx
  have top : m*2^s ≤ 2^157 := by omega
  have s157 : m ≠ 0 → s ≤ 157 := fun h => by
    have := Nat.le_mul_of_pos_left (2^s) (Nat.pos_of_ne_zero h)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_trans this top)
  have s134 : s ≤ 134 := by
    rcases norm with z | big
    · omega
    · have := Nat.mul_le_mul_right (2^s) big
      rw [← Nat.pow_add] at this
      have := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (Nat.le_trans this top)
      omega
  have six : val 0x42800000#32 = 2^155 := by decide +kernel
  have f6 : finite (0x42800000#32 : W) := by unfold finite; decide
  have y : finite (fmul x 0x42800000#32) ∧ val (fmul x 0x42800000#32) = 64*val x := by
    refine mul_exact fx f6 (by rw [six]; omega) (fits_of m (s+6) ?_ (Nat.le_of_lt hm) (by omega))
    rw [Int.natAbs_mul, e, Nat.pow_add]
    change 64*(m*2^s) = m*(2^s*64)
    rw [← Nat.mul_assoc m, Nat.mul_comm]
  obtain ⟨n, fk, vk, ik, lo, hi⟩ := rint_spec y.1 (by rw [y.2]; omega)
  rw [y.2] at lo hi
  generalize hkf : rintf (fmul x 0x42800000#32) = kf at *
  have c : val (fneg 0x3c800000#32) = -2^143 := by decide +kernel
  have fc : finite (fneg 0x3c800000#32) := by unfold finite; decide
  refine ⟨n, ?_⟩
  have fit : Fits F (val x - n*2^143) := by
    by_cases z : n = 0
    · subst z
      exact fits_of m s (by omega) (Nat.le_of_lt hm) (by omega)
    -- `x` is large enough for `2^119` to divide it, and the rest is at most `2^142`.
    have big : 2^142 ≤ (val x).natAbs := by omega
    have s119 : 119 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show s ≤ 118 by omega))
      have : (2:Nat)^24*2^118 = 2^142 := by decide +kernel
      have : m*2^s ≠ 2^24*2^118 := by
        intro eq
        have := Nat.mul_lt_mul_of_lt_of_le hm (Nat.pow_le_pow_right (show 0 < 2 by decide)
          (show s ≤ 118 by omega)) (Nat.pow_pos (by decide))
        omega
      omega
    have div : (2^s : Nat) ∣ (val x - n*2^143).natAbs := by
      rw [← Int.natAbs_natCast (2^s), Int.natAbs_dvd_natAbs]
      apply Int.dvd_sub
      · rw [← Int.dvd_natAbs, e]
        exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)
      · apply Int.dvd_mul_of_dvd_right
        have : (2^s : Nat) ∣ 2^143 := Nat.pow_dvd_pow 2 (by omega)
        exact_mod_cast this
    obtain ⟨k, hk⟩ := div
    refine fits_of k s (by rw [hk, Nat.mul_comm]) ?_ (by omega)
    have le : 2^s*k ≤ 2^142 := by rw [← hk]; omega
    have le := Nat.le_trans
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right (show 0 < 2 by decide) s119)) le
    rw [show (2:Nat)^142 = 2^119*2^23 by decide +kernel] at le
    have := Nat.le_of_mul_le_mul_left le (show 0 < 2^119 by decide +kernel)
    omega
  have r := fused_exact (y := val x - n*2^143) fk fc fx (by rw [vk, c]; omega) fit
  exact ⟨by rw [hkf]; exact ik, r.1, r.2, by rw [show val (fmaf kf _ x) = _ from r.2]; omega, by omega⟩

/-! The two parts of `n`. -/

theorem low_part {n : Int} : (BitVec.ofInt 32 n &&& 63#32).toNat = (n % 64).toNat := by
  rw [and_low _ (k := 6) rfl, BitVec.toNat_ofInt]
  omega

theorem low_word {n : Int} : BitVec.ofInt 32 n &&& 63#32 = BitVec.ofInt 32 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [low_part, BitVec.toNat_ofInt]
  omega

theorem high_part {n : Int} (h : n.natAbs ≤ 2^20) :
    ((BitVec.ofInt 32 n - (BitVec.ofInt 32 n &&& 63#32)).sshiftRight 6).toInt = n / 64 := by
  rw [low_word, ofInt_sub, BitVec.toInt_sshiftRight, toInt_ofInt (by omega) (by omega),
    Int.shiftRight_eq_div_pow]
  omega

end AsIf.MathCore
