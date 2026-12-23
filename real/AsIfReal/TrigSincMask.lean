import AsIfReal.BesselJPack
import AsIf.MathCore.TrigSincPack

/-!
The mask of a `sincf` block: bit `113` of lane `i` is set unless `t ≤ 14` and `2^t ∣ i` (the integers of the binade).
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Packed
open AsIf.Trig (Fits Fits.append Fits.sub Fits.smul)
open AsIf.TrigSinc (strideF maskF)
open AsIfReal.BesselJ (ones ones_fits)

/-- 1 in the lanes `i` with `2^t ∣ i`. -/
def lattice (t i : ℕ) : ℕ := if i % 2^t = 0 then 1 else 0

theorem pack_first : ∀ n : ℕ, pack 118 (fun i => if i = 0 then 1 else 0) n = if n = 0 then 0 else 1
  | 0 => rfl
  | n+1 => by
    rw [pack, pack_first n]
    by_cases c : n = 0
    · subst c; simp
    · simp [c]

theorem stride_spec {t : ℕ} : ∀ (k g p : ℕ), 2^t ∣ g → Fits 118 g (lattice t) p →
    ∃ p', (∀ {α : Type} (f : ℕ → α), strideF k g p f = f p') ∧ Fits 118 (g*2^k) (lattice t) p'
  | 0, g, p, _, h => ⟨p, fun f => rfl, by simpa using h⟩
  | k+1, g, p, d, h => by
    have a := Fits.append h h
    have e : Fits 118 (g+g) (lattice t) (p + p*2^(118*g)) := by
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Nat.mul_comm p, a.1]
        exact pack_congr fun i hi => by
          by_cases c : i < g
          · simp [c]
          · simp only [c, ↓reduceIte]
            unfold lattice
            obtain ⟨q, hq⟩ := d
            rw [show i = (i-g) + g by omega, Nat.add_mod, hq, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
            simp [show i - 2^t*q + 2^t*q - 2^t*q = i - 2^t*q by omega]
      · unfold lattice; split <;> norm_num
    obtain ⟨p', hp, fp⟩ := stride_spec k (g+g) (p + p*2^(118*g)) (Dvd.dvd.add d d) e
    refine ⟨p', fun f => ?_, ?_⟩
    · simp only [strideF, forceNat_eq]
      exact hp f
    · rw [show g*2^(k+1) = (g+g)*2^k by rw [pow_succ]; ring]; exact fp

/-! The vector of ones stays a variable here: a definitional check against `ones (2^15)` evaluates it (over 6 GiB). -/

theorem mask_low {t : ℕ} (c : t ≤ 14) {p : ℕ} (hp : ∀ {α : Type} (f : ℕ → α), strideF (15-t) (2^t) 1 f = f p)
    (one : ℕ) {α : Type} (f : ℕ → α) : maskF t one f = f (2^113*(one - p)) := by
  simp only [maskF, Nat.ble_eq_true_of_le c, Bool.cond_true]
  rw [hp]; simp only [forceNat_eq, Nat.mul_eq, Nat.sub_eq]

theorem mask_high {t : ℕ} (c : ¬ t ≤ 14) (one : ℕ) {α : Type} (f : ℕ → α) : maskF t one f = f (2^113*one) := by
  simp only [maskF, show Nat.ble t 14 = false from Bool.eq_false_iff.mpr fun h => c (Nat.le_of_ble_eq_true h),
    Bool.cond_false, forceNat_eq, Nat.mul_eq]

theorem maskF_spec (t : ℕ) : ∃ K, (∀ {α : Type} (f : ℕ → α), maskF t (ones (2^15)) f = f K) ∧
    ∀ i < 2^15, (t ≤ 14 → i % 2^t ≠ 0) → K.testBit (118*i+113) = true := by
  by_cases c : t ≤ 14
  · have base : Fits 118 (2^t) (lattice t) 1 := by
      refine ⟨?_, fun i hi => ?_⟩
      · rw [show pack 118 (lattice t) (2^t) = pack 118 (fun i => if i = 0 then 1 else 0) (2^t) from
          pack_congr fun i hi => by unfold lattice; rw [Nat.mod_eq_of_lt hi]]
        rw [pack_first]; simp
      · unfold lattice; split <;> norm_num
    obtain ⟨p, hp, fp⟩ := stride_spec (15-t) (2^t) 1 dvd_rfl base
    rw [← pow_add, show t + (15-t) = 15 by omega] at fp
    have s := (ones_fits (2^15)).sub fp (fun i hi => by unfold lattice; split <;> norm_num)
    have m := s.smul (2^113) (fun i hi => by unfold lattice; split <;> norm_num)
    refine ⟨2^113*(ones (2^15) - p), fun f => mask_low c hp _ f, fun i hi ni => ?_⟩
    · rw [m.1, testBit_pack m.2 (by decide)]
      simp only [hi, decide_true, Bool.true_and]
      unfold lattice
      simp only [ni c, ↓reduceIte]
      decide
  · have m := (ones_fits (2^15)).smul (2^113) (fun i hi => by norm_num)
    refine ⟨2^113*ones (2^15), fun f => mask_high c _ f, fun i hi _ => ?_⟩
    · rw [m.1, testBit_pack m.2 (by decide)]
      simp only [hi, decide_true, Bool.true_and]
      decide

end AsIfReal.TrigSinc
