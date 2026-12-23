import AsIfReal.TrigSincBlocks
import AsIfReal.TrigSincTurn

/-!
A run of `AsIf.TrigSinc.run` that passes: every input `M = 2^23 + 2^15*j + i` of its blocks is `Seen`, except the
integers of the binades `t ≤ 14`, whose lanes are masked.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Packed Complex
open AsIf.Trig (Fits)
open AsIf.TrigSinc (coefF blocks rot bits run)
open AsIf.BesselJ (Vec comb pi80 Tests flags scan leaf mulF)
open AsIfReal.BesselJ (cx rotor Rows ones LComb comb_spec fits_shifted mulP mulF_eq)
open scoped Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- One block that passes. -/
theorem block_ok {t m : ℕ} (hm : 2^23+2^14 ≤ m) (hm' : m + 2^14 ≤ 2^24) {z : ℤ × ℤ}
    (hz : ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ 1/2^60) {vs : List (Vec × Vec)} (hv : Rows 15 (π/2^t) vs) {deep : ℕ → Bool} {K : ℕ}
    (h : coefF m (2^161/(pi80*m)) z vs (fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      scan (leaf 208 (2^63) (2^120) deep (m - 2^14)) 15 y
        (Nat.land (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) K) 0) = true) :
    ∀ i < 2^15, K.testBit (118*i+113) = true → Seen deep t (m-2^14+i) := by
  obtain ⟨l, g, B, eg, hl, hB, hg⟩ := lanes_near hm hm' hz hv
  rw [eg] at h
  obtain ⟨A, ec, hA⟩ := comb_spec hl 0 0 (fun acc bias =>
    forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      scan (leaf 208 (2^63) (2^120) deep (m - 2^14)) 15 y
        (Nat.land (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) K) 0)
  rw [ec, forceNat_eq, Nat.zero_add] at h
  have Kc : (((2^113 - 2^55*B : ℕ)) : ℤ) = 2^113 - 2^55*B := by
    have : 2^55*B ≤ 2^113 := by
      calc 2^55*B ≤ 2^55*2^58 := by gcongr
        _ = _ := by norm_num
    rw [Nat.cast_sub this]; norm_num
  have fit : Fits 118 (2^15) (fun i => (g i + 2^113).toNat) (A + (2^113 - 2^55*B)*ones (2^15)) := by
    have := fits_shifted (n := 2^15) (g := g) (k := 2^113) (A := A + (2^113 - 2^55*B)*ones (2^15))
      (by rw [Nat.cast_add, Nat.cast_mul, Kc, hA]; push_cast; ring)
      (fun i hi => by have := abs_lt.mp (hg i hi).1; push_cast; linarith [show (2:ℤ)^112 < 2^113 by norm_num])
      (fun i hi => by have := abs_lt.mp (hg i hi).1; push_cast; linarith [show (2:ℤ)^112 + 2^113 < 2^118 by norm_num])
    exact_mod_cast this
  have fit' : Fits 118 (2^15) (fun i => (g i + 2^113).toNat)
      (Nat.add A (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) B)) (ones (2^15)))) := fit
  intro i hi hK
  exact ⟨g i, (hg i hi).2, lanes_ok' fit' (fun i hi => (hg i hi).1) h tests.eq_1 rfl rfl rfl rfl rfl rfl rfl i hi hK⟩

theorem comb_some (l : List (ℤ × Vec)) (a b : ℕ) : ∃ a' b', ∀ {α : Type} (f : ℕ → ℕ → α), comb l a b f = f a' b' := by
  induction l generalizing a b with
  | nil => exact ⟨a, b, fun f => rfl⟩
  | cons c l ih =>
    obtain ⟨c, v⟩ := c
    rcases c with c | c
    · obtain ⟨a', b', h⟩ := ih (Nat.add a (Nat.mul c v.1)) (Nat.add b c)
      exact ⟨a', b', fun f => h f⟩
    · obtain ⟨a', b', h⟩ := ih (Nat.add a (Nat.mul (Nat.succ c) v.2)) (Nat.add b (Nat.succ c))
      exact ⟨a', b', fun f => h f⟩

theorem coefF_comb (m s : ℕ) (z : ℤ × ℤ) {vs : List (Vec × Vec)} (hv : vs.length = 5) (G : ℕ → Bool) (R : Bool) :
    coefF m s z vs (fun l => comb l 0 0 fun acc bias => forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias))
      (ones (2^15)))) fun y => and (G y) R) =
    and (coefF m s z vs (fun l => comb l 0 0 fun acc bias => forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias))
      (ones (2^15)))) fun y => G y)) R := by
  obtain ⟨l, el⟩ := coefF_some m s z hv
  obtain ⟨A, B, ec⟩ := comb_some l 0 0
  rw [el, el, ec, ec, forceNat_eq, forceNat_eq]

theorem blocks_ok {t : ℕ} (ht : t ≤ 28) {vs : List (Vec × Vec)} (hv : Rows 15 (π/2^t) vs) {deep : ℕ → Bool} {K : ℕ} :
    ∀ (n m : ℕ) (z : ℤ × ℤ) (k : ℕ), 2^23+2^14 ≤ m → m + 2^15*n ≤ 2^24+2^14 → k+n ≤ 1000 →
    ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ (3+5*k)/2^80 →
    blocks deep (ones (2^15)) K (rot t 15) vs tests n m z = true →
    ∀ i < 2^15*n, K.testBit (118*(i % 2^15)+113) = true → Seen deep t (m-2^14+i)
  | 0, m, z, k, _, _, _, _, _ => fun i hi => by omega
  | n+1, m, z, k, hm, hn, hk, hz, h => by
    have c1 : 2^23+2^14 ≤ m+2^15 := Nat.le_trans hm (Nat.le_add_right m _)
    have c2 : m+2^15 + 2^15*n ≤ 2^24+2^14 := by
      rw [Nat.mul_succ] at hn; rw [Nat.add_assoc, Nat.add_comm (2^15)]; exact hn
    have c3 : k+1+n ≤ 1000 := by omega
    have c4 : m + 2^14 ≤ 2^24 := by
      have a : m + 2^15 ≤ 2^24+2^14 := Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) m) hn
      have b : m + 2^14 + 2^14 ≤ 2^24 + 2^14 := by
        rw [Nat.add_assoc, show (2:ℕ)^14 + 2^14 = 2^15 by norm_num]; exact a
      exact Nat.le_of_add_le_add_right b
    have c5 : k ≤ 1000 := by omega
    change forceNat (Nat.div (2^161) (Nat.mul pi80 m)) (fun s =>
      coefF m s z vs fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      and (scan (leaf 208 (2^63) (2^120) deep (m - 2^14)) 15 y
          (Nat.land (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) K) 0)
        (forceNat (Nat.add m (2^15)) fun m => mulF 80 z (rot t 15) fun z =>
          blocks deep (ones (2^15)) K (rot t 15) vs tests n m z)) = true at h
    rw [forceNat_eq, coefF_comb _ _ _ hv.1, Bool.and_eq_true] at h
    have z60 : ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ 1/2^60 := hz.trans (by
      have : (k:ℝ) ≤ 1000 := by exact_mod_cast c5
      calc (3+5*(k:ℝ))/2^80 ≤ (3+5*1000)/2^80 := by gcongr
        _ ≤ _ := by norm_num)
    have first' := block_ok hm c4 z60 hv h.1
    have tn := turn_near c5 hz ((rot_near (j := 15) ht).trans (by norm_num))
    rw [show (m:ℝ)*(π/2^t) + 2^15*(π/2^t) = ((m+2^15 : ℕ) : ℝ)*(π/2^t) by push_cast; ring] at tn
    have h2 := h.2
    rw [forceNat_eq, mulF_eq] at h2
    have rest := blocks_ok ht hv n (m+2^15) (mulP 80 z (rot t 15)) (k+1) c1 c2 c3 tn h2
    intro i hi hK
    by_cases c : i < 2^15
    · rw [Nat.mod_eq_of_lt c] at hK
      exact first' i c hK
    · have e : (i - 2^15) % 2^15 = i % 2^15 := by
        have := Nat.add_mod_right (i - 2^15) (2^15)
        rw [Nat.sub_add_cancel (not_lt.mp c)] at this
        exact this.symm
      have := rest (i-2^15) (by omega) (by rw [e]; exact hK)
      have key : ∀ a b x y : ℕ, b ≤ a → b ≤ x → a ≤ y → x + a - b + (y - a) = x - b + y := by
        intro a b x y h1 h2 h3; omega
      rwa [key (2^15) (2^14) m i (by norm_num) (le_trans (by norm_num) hm) (not_lt.mp c)] at this

/-- **A run that passes**: `n` blocks of the binade `t` from the block `j` on. -/
theorem run_ok {deep : ℕ → Bool} {t j n : ℕ} (ht : t ≤ 28) (hjn : j + n ≤ 256) (h : run deep t j n = true) :
    ∀ i < 2^15*n, (t ≤ 14 → (2^23 + 2^15*j + i) % 2^t ≠ 0) → Seen deep t (2^23 + 2^15*j + i) := by
  obtain ⟨vs, hvs, ev⟩ := vectors ht
  obtain ⟨K, eK, hK⟩ := maskF_spec t
  unfold run at h
  rw [ev, testsF_of, testsOf_eq, eK, forceNat_eq] at h
  obtain ⟨z, ez, hz⟩ := center_near ht (2^23 + 2^14 + 2^15*j) (fun z => blocks deep (ones (2^15)) K (rot t 15) vs tests n
    (2^23 + 2^14 + 2^15*j) z)
  rw [ez] at h
  have := blocks_ok ht hvs n (2^23 + 2^14 + 2^15*j) z 29 (by omega) (by omega) (by omega) (by push_cast at hz ⊢; linarith) h
  intro i hi nz
  have mk : t ≤ 14 → (i % 2^15) % 2^t ≠ 0 := fun c => by
    have d : 2^t ∣ 2^23 + 2^15*j :=
      Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) j)
    obtain ⟨q, hq⟩ := d
    have e : (2^23 + 2^15*j + i) % 2^t = i % 2^t := by rw [hq, Nat.add_comm, Nat.add_mul_mod_self_left]
    rw [Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (by omega : t ≤ 15)), ← e]
    exact nz c
  have q := this i hi (hK (i % 2^15) (Nat.mod_lt _ (by norm_num)) mk)
  have key : ∀ a b c y : ℕ, a + b + c - b + y = a + c + y := by intro a b c y; omega
  rwa [key] at q

end AsIfReal.TrigSinc
