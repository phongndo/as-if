import AsIfReal.E1eTail
import Mathlib.Tactic.NormNum.Prime

/-!
`as_if_e1ef_cr` from `2^126` on: the two inputs whose reciprocal lies `2^-47` from a cut, and the factorizations that leave
no other such input.
-/

namespace AsIfReal.E1e
open AsIf AsIf.E1e AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign AsIfReal.E1 Real

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-- `2^47+1` is no product of two numbers of 24 bits. -/
theorem no_factors {m n : ℕ} (h : n*m = 2^47+1) (m1 : m < 2^24) (n1 : n ≤ 2^24) : False := by
  have check : ((List.range 59300).all fun i => Nat.ble i 1 || !Nat.beq (165768537521 % i) 0) = true := by decide +kernel
  have prime {a b : ℕ} (e : a*b = 165768537521) (ha : a < 59300) (hb : b < 165768537521) : False := by
    have := List.all_eq_true.mp check a (List.mem_range.mpr ha)
    rw [Bool.or_eq_true, Nat.ble_eq] at this
    rcases this with c | c
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> omega
    · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at c
      exact c (Nat.mod_eq_zero_of_dvd ⟨b, e.symm⟩)
  have three : Nat.Prime 3 := by norm_num
  have big : Nat.Prime 283 := by norm_num
  have d3 : 3 ∣ n*m := ⟨46912496118443, by rw [h]; norm_num⟩
  have d283 : 283 ∣ n*m := ⟨497305612563, by rw [h]; norm_num⟩
  rcases three.dvd_mul.mp d3 with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases big.dvd_mul.mp d283 with d | ⟨b, rfl⟩
    · obtain ⟨b, rfl⟩ := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 283 3)).mp d
      exact prime (a := b) (b := m) (by linarith) (by omega) (by omega)
    · exact prime (a := b) (b := a) (by linarith) (by omega) (by omega)
  · rcases big.dvd_mul.mp d283 with ⟨b, rfl⟩ | d
    · exact prime (a := b) (b := a) (by linarith) (by omega) (by omega)
    · obtain ⟨b, rfl⟩ := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 283 3)).mp d
      exact prime (a := b) (b := n) (by linarith) (by omega) (by omega)

/-- The two factors of `2^47-1` with 24 bits. -/
theorem two_factors {m n : ℕ} (h : n*m = 2^47-1) (m0 : 2^23 ≤ m) (m1 : m < 2^24) : m = 13264529 ∨ m = 10610063 := by
  have p : Nat.Prime 13264529 := by norm_num
  have d : 13264529 ∣ n*m := ⟨10610063, by rw [h]; norm_num⟩
  rcases p.dvd_mul.mp d with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · right
    have : a*m = 10610063 := by
      refine Nat.eq_of_mul_eq_mul_left (show 0 < 13264529 by norm_num) ?_
      rw [← Nat.mul_assoc, h]; norm_num
    have : a < 2 := by
      by_contra c
      have : 2*2^23 ≤ a*m := Nat.mul_le_mul (by omega) m0
      omega
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> omega
  · left; omega

/-- The two inputs whose reciprocal is `2^-47` above a cut. -/
theorem last_hard {x : W} (h : x = 0x7ea1e58f#32 ∨ x = 0x7eca6691#32) : Nearest (G (real x)) (AsIf.E1e.last x) := by
  have one {m w N : ℕ} (hx : x = BitVec.ofNat 32 (253*2^23 + (m-2^23))) (m0 : 2^23 ≤ m) (m1 : m < 2^24)
      (hw : AsIf.E1e.last x = BitVec.ofNat 32 w) (w0 : 0 < w) (w1 : w < 0x7f800000) (N1 : mid (w-1) = N) (N2 : mid w = N+2)
      (e : N*m = 2^47-1) : Nearest (G (real x)) (AsIf.E1e.last x) := by
    have wn : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
    have xn : x.toNat = 253*2^23 + (m-2^23) := by rw [hx, BitVec.toNat_ofNat]; omega
    obtain ⟨m', f, hm, hf, -, -, -, -, -, -, rx, low⟩ := parts (x := x) (by omega) (by omega)
    rw [show m' = m by omega, show f = 253 by omega, show 253-150 = 103 by norm_num] at rx
    have t0 : 0 < real x := lt_of_lt_of_le (by positivity) (low 0 (by omega))
    have M : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have M1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
    have e : (N:ℝ)*m = 2^47-1 := by
      have : N*m + 1 = 2^47 := by omega
      have : (N:ℝ)*m + 1 = 2^47 := by exact_mod_cast this
      linarith
    rw [hw]
    refine AsIfReal.nearest_between (by rw [wn]; omega) (by rw [wn]; exact w0) ?_ ?_
    · rw [wn]; unfold cut; rw [N1]
      refine lt_of_lt_of_le ?_ (G_lower t0)
      rw [div_lt_div_iff₀ (by positivity) (by linarith), one_mul]
      have a : (N:ℝ)*(real x) = 2^150 - 2^103 := by
        rw [rx, ← mul_assoc, e]; norm_num
      have b : (N:ℝ) ≤ 2^24 := by
        have h2 : (N:ℝ)*2^23 ≤ 2^24*2^23 := by
          calc (N:ℝ)*2^23 ≤ N*m := by gcongr
            _ ≤ _ := by rw [e]; norm_num
        exact le_of_mul_le_mul_right h2 (by positivity)
      rw [mul_add, a]
      linarith [show (2:ℝ)^24 < 2^103 by norm_num]
    · rw [wn]; unfold cut; rw [N2]
      refine lt_of_le_of_lt (G_upper t0) ?_
      rw [div_lt_div_iff₀ t0 (by positivity), one_mul]
      have a : ((N+2 : ℕ) : ℝ)*real x = (2^47 - 1 + 2*m)*2^103 := by
        rw [rx, ← e]; push_cast; ring
      rw [a]
      calc (2:ℝ)^150 = 2^47*2^103 := by norm_num
        _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)
  rcases h with rfl | rfl
  · exact one (m := 10610063) (w := 6632265) (N := 13264529) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  · exact one (m := 13264529) (w := 5305032) (N := 10610063) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)

end AsIfReal.E1e
