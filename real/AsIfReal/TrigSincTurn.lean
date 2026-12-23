import AsIfReal.BesselJRows
import AsIfReal.TrigCis
import AsIf.MathCore.TrigSincPack

/-!
The rotors of the `sincf` sweep: the 29 constants `e^(iπ/2^j)` against `cisOk`, the rotors `rot t j` of the angle
`2^j*π/2^t`, the turn to the center of a block from the bits of `m`, and the seed of the vectors.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Packed Complex
open AsIf.Trig (pi330 cisOk ipack)
open AsIf.TrigSinc (rotors rot turnsF bits low)
open AsIf.BesselJ (mulF Vec seedF)
open AsIfReal.BesselJ (cx rotor rotor_norm rotor_add rotor_eq mulP mulF_eq mul_near cut_near Rows Row point rowErr lane VOk ones
  lane_small norm_le_parts)
open scoped Real
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The constants -/

theorem rotors_cis : ∀ j < 29, cisOk (pi330 >>> j) 0 (rotors.getD j (0, 0)).1 (rotors.getD j (0, 0)).2 = true := by
  decide +kernel

theorem rotor_move (a b : ℝ) : ‖rotor a - rotor b‖ ≤ 2*|a - b| := by
  rw [rotor_eq, rotor_eq, show (Real.cos a : ℂ) + (Real.sin a : ℂ)*I - ((Real.cos b : ℂ) + (Real.sin b : ℂ)*I) =
    ((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ)*I by push_cast; ring]
  refine (norm_le_parts _ _).trans ?_
  have := Real.abs_cos_sub_cos_le a b
  have := Real.abs_sin_sub_sin_le a b
  linarith

theorem rotor_near {j : ℕ} (hj : j < 29) : ‖cx 80 (rotors.getD j (0, 0)) - rotor (π/2^j)‖ ≤ 2/2^80 := by
  have c := AsIfReal.Trig.cis_close (rotors_cis j hj)
  unfold AsIfReal.Trig.Close AsIfReal.Trig.U AsIfReal.Trig.cx at c
  generalize rotors.getD j (0, 0) = z at c ⊢
  have e : cx 80 z - rotor (((pi330 >>> j : ℕ) : ℝ)/2^330) =
      ((⟨(z.1:ℝ), (z.2:ℝ)⟩ : ℂ) - (2:ℂ)^80*exp ((((pi330 >>> j : ℕ) : ℝ)/2^330 : ℝ)*I))/2^80 := by
    unfold cx rotor
    rw [show (⟨(z.1:ℝ), (z.2:ℝ)⟩ : ℂ) = (z.1:ℂ) + (z.2:ℂ)*I by apply Complex.ext <;> simp]
    field_simp
  have n1 : ‖cx 80 z - rotor (((pi330 >>> j : ℕ) : ℝ)/2^330)‖ ≤ 3/2/2^80 := by
    rw [e, norm_div, norm_pow, Complex.norm_ofNat]
    gcongr
  -- the angle
  have p := AsIfReal.Trig.pi_near
  have f1 : ((pi330 >>> j : ℕ) : ℝ)*2^j ≤ pi330 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact_mod_cast Nat.div_mul_le_self _ _
  have f2 : (pi330 : ℝ) < ((pi330 >>> j : ℕ) : ℝ)*2^j + 2^j := by
    rw [Nat.shiftRight_eq_div_pow]
    have := Nat.lt_div_mul_add (a := pi330) (b := 2^j) (by positivity)
    exact_mod_cast this
  have J : (0:ℝ) < 2^j := by positivity
  have a1 : |((pi330 >>> j : ℕ) : ℝ)/2^330 - π/2^j| ≤ 1/2^319 := by
    have q : |((pi330 >>> j : ℕ) : ℝ)/2^330 - (AsIfReal.Trig.piT : ℝ)/2^j| ≤ 1/2^330 := by
      have e : ((pi330 >>> j : ℕ) : ℝ)/2^330 - (AsIfReal.Trig.piT : ℝ)/2^j =
          (((pi330 >>> j : ℕ) : ℝ)*2^j - pi330)/2^330/2^j := by
        unfold AsIfReal.Trig.piT; push_cast; field_simp
      have X : |((pi330 >>> j : ℕ) : ℝ)*2^j - pi330| ≤ 2^j := by rw [abs_le]; constructor <;> linarith
      rw [e, abs_div, abs_div, abs_of_pos J, abs_of_pos (by positivity : (0:ℝ) < 2^330), div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right X (by positivity : (0:ℝ) ≤ 2^330)
      linarith
    have r : |(AsIfReal.Trig.piT : ℝ)/2^j - π/2^j| ≤ 1/2^320 := by
      rw [← sub_div, abs_div, abs_of_pos J, abs_sub_comm, div_le_iff₀ J]
      have : (1:ℝ)/2^320 ≤ 1/2^320*2^j := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      linarith
    have := abs_sub_le (((pi330 >>> j : ℕ) : ℝ)/2^330) ((AsIfReal.Trig.piT : ℝ)/2^j) (π/2^j)
    linarith [show (1:ℝ)/2^330 + 1/2^320 ≤ 1/2^319 by norm_num]
  have m := rotor_move (((pi330 >>> j : ℕ) : ℝ)/2^330) (π/2^j)
  have := norm_sub_le_norm_sub_add_norm_sub (cx 80 z) (rotor (((pi330 >>> j : ℕ) : ℝ)/2^330)) (rotor (π/2^j))
  have : 2*|((pi330 >>> j : ℕ) : ℝ)/2^330 - π/2^j| ≤ 2/2^319 := by linarith
  have : (3/2/2^80 : ℝ) + 2/2^319 ≤ 2/2^80 := by norm_num
  linarith

theorem one_near (n : ℕ) : cx 80 (2^80, 0) = rotor ((n:ℝ)*(2*π)) := by
  rw [rotor_eq, Real.cos_nat_mul_two_pi, show (n:ℝ)*(2*π) = ((2*n : ℕ) : ℝ)*π by push_cast; ring, Real.sin_nat_mul_pi]
  unfold cx; push_cast; norm_num

/-- The rotor of the angle `2^j*π/2^t`. -/
theorem rot_near {t j : ℕ} (ht : t ≤ 28) : ‖cx 80 (rot t j) - rotor (2^j*(π/2^t))‖ ≤ 2/2^80 := by
  unfold rot
  by_cases c : j < t
  · rw [Nat.blt_eq.mpr c, Bool.cond_true]
    have := rotor_near (j := t-j) (by omega)
    rwa [show π/2^(t-j) = 2^j*(π/2^t) by
      rw [show (2:ℝ)^t = 2^(t-j)*2^j by rw [← pow_add]; congr 1; omega]; field_simp] at this
  · rw [show Nat.blt j t = false from Bool.eq_false_iff.mpr fun h => c (Nat.blt_eq.mp h), Bool.cond_false]
    by_cases d : j = t
    · subst d
      rw [show Nat.beq j j = true from Nat.beq_refl j, Bool.cond_true,
        show (2:ℝ)^j*(π/2^j) = π by field_simp, rotor_eq, Real.cos_pi, Real.sin_pi]
      unfold cx; push_cast; norm_num
    · rw [show Nat.beq j t = false from Bool.eq_false_iff.mpr fun h => d (Nat.eq_of_beq_eq_true h), Bool.cond_false]
      rw [show (2:ℝ)^j*(π/2^t) = ((2^(j-t-1) : ℕ) : ℝ)*(2*π) by
        push_cast
        rw [show (2:ℝ)^j = 2^t*2^(j-t-1)*2 by rw [← pow_add, ← pow_succ]; congr 1; omega]; field_simp,
        ← one_near, sub_self, norm_zero]
      positivity

/-! ### Turns -/

theorem turn_near {z w : ℤ × ℤ} {a b : ℝ} {k : ℕ} (hk : k ≤ 1000) (hz : ‖cx 80 z - rotor a‖ ≤ (3+5*k)/2^80)
    (hw : ‖cx 80 w - rotor b‖ ≤ 9/4/2^80) : ‖cx 80 (mulP 80 z w) - rotor (a+b)‖ ≤ (3+5*(k+1:ℕ))/2^80 := by
  have m := mul_near (rotor_norm a).le (rotor_norm b).le hz hw
  rw [← rotor_add] at m
  refine m.trans ?_
  have k' : (k:ℝ) ≤ 1000 := by exact_mod_cast hk
  have : (3+5*(k:ℝ))/2^80*(9/4/2^80) ≤ 1/2/2^80 := by
    calc (3+5*(k:ℝ))/2^80*(9/4/2^80) ≤ (3+5*1000)/2^80*(9/4/2^80) := by gcongr
      _ ≤ _ := by norm_num
  push_cast
  refine (add_le_add_left (add_le_add_right this _) _).trans (le_of_eq_of_le (b := (3+5*(k:ℝ)+9/4+1/2+2)/2^80) (by ring) ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem mod_split (m n : ℕ) : m % 2^(n+1) = m % 2 + 2*((m/2) % 2^n) := by
  rw [pow_succ', Nat.mod_mul]

/-- The turn by the bits of `m`, one rotor per bit. -/
theorem turnsF_spec {K : ℤ × ℤ → Bool} : ∀ (l : List (ℤ × ℤ)) (H : ℝ) (m : ℕ) (z : ℤ × ℤ) (a : ℝ) (k : ℕ),
    (∀ j (hj : j < l.length), ‖cx 80 l[j] - rotor (2^j*H)‖ ≤ 9/4/2^80) → k + l.length ≤ 1000 →
    ‖cx 80 z - rotor a‖ ≤ (3+5*k)/2^80 →
    ∃ z', turnsF K l m z = K z' ∧ ‖cx 80 z' - rotor (a + (m % 2^l.length : ℕ)*H)‖ ≤ (3+5*(k + l.length))/2^80
  | [], H, m, z, a, k, _, _, hz => ⟨z, rfl, by
      simp only [List.length_nil, pow_zero, Nat.mod_one, Nat.cast_zero, zero_mul, add_zero]; exact hz⟩
  | r::l, H, m, z, a, k, hl, hk, hz => by
    have h0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero, pow_zero, one_mul] at h0
    have hl' : ∀ j (hj : j < l.length), ‖cx 80 l[j] - rotor (2^j*(2*H))‖ ≤ 9/4/2^80 := fun j hj => by
      have := hl (j+1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at this
      rwa [show (2:ℝ)^(j+1)*H = 2^j*(2*H) by rw [pow_succ]; ring] at this
    simp only [List.length_cons] at hk ⊢
    have ms := mod_split m l.length
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · have e : turnsF K (r::l) m z = turnsF K l (m/2) z := by
        show cond (Nat.beq (m % 2) 1) (mulF 80 z r fun z => forceNat (m / 2) fun m => turnsF K l m z)
          (forceNat (m / 2) fun m => turnsF K l m z) = _
        rw [p, show Nat.beq 0 1 = false from rfl, Bool.cond_false, forceNat_eq]
      obtain ⟨z', e', h'⟩ := turnsF_spec l (2*H) (m/2) z a k hl' (by omega) hz
      refine ⟨z', e.trans e', ?_⟩
      rw [ms, p]
      refine le_of_eq_of_le (by push_cast; ring_nf) (h'.trans ?_)
      gcongr; linarith
    · have e : turnsF K (r::l) m z = turnsF K l (m/2) (mulP 80 z r) := by
        show cond (Nat.beq (m % 2) 1) (mulF 80 z r fun z => forceNat (m / 2) fun m => turnsF K l m z)
          (forceNat (m / 2) fun m => turnsF K l m z) = _
        rw [p, show Nat.beq 1 1 = true from rfl, Bool.cond_true, mulF_eq, forceNat_eq]
      have t := turn_near (by omega) hz (h0.trans (by norm_num))
      obtain ⟨z', e', h'⟩ := turnsF_spec l (2*H) (m/2) (mulP 80 z r) (a+H) (k+1) hl' (by omega) t
      refine ⟨z', e.trans e', ?_⟩
      rw [ms, p]
      refine le_of_eq_of_le (by push_cast; ring_nf) (h'.trans (le_of_eq ?_))
      push_cast; ring

/-- The rotor of the center `m` of a block. -/
theorem center_near {t : ℕ} (ht : t ≤ 28) (m : ℕ) (K : ℤ × ℤ → Bool) :
    ∃ z, turnsF K (bits t) m (2^80, 0) = K z ∧ ‖cx 80 z - rotor (m*(π/2^t))‖ ≤ (3+5*29)/2^80 := by
  have len : (bits t).length = t+1 := by simp [bits]
  have c1 : cx 80 (2^80, 0) = 1 := by unfold cx; push_cast; norm_num
  have r0 : cx 80 (2^80, 0) = rotor 0 := by
    rw [show (0:ℝ) = ((0:ℕ):ℝ)*(2*π) by simp]; exact one_near 0
  obtain ⟨z, e, h⟩ := turnsF_spec (K := K) (bits t) (π/2^t) m (2^80, 0) 0 0 (fun j hj => by
      simp only [bits, List.getElem_map, List.getElem_range]
      exact (rot_near ht).trans (by norm_num)) (by simp [bits]; omega)
    (by rw [r0, sub_self, norm_zero]; positivity)
  refine ⟨z, e, ?_⟩
  rw [len] at h
  have q : (m:ℝ)*(π/2^t) = 0 + (m % 2^(t+1) : ℕ)*(π/2^t) + ((m/2^(t+1) : ℕ) : ℝ)*(2*π) := by
    have := Nat.div_add_mod m (2^(t+1))
    have c : (m:ℝ) = 2^(t+1)*((m/2^(t+1) : ℕ) : ℝ) + (m % 2^(t+1) : ℕ) := by exact_mod_cast this.symm
    rw [c, pow_succ]; field_simp; ring
  rw [q, rotor_add, ← one_near, c1, mul_one]
  refine h.trans ?_
  have : (t:ℝ) ≤ 28 := by exact_mod_cast ht
  gcongr; push_cast; linarith

/-! ### The seed and the doublings -/

theorem ones_one : ones 1 = 1 := by simp [ones, pack]

/-- `BesselJChunk.seed_ok`. -/
theorem seed_ok {z : ℤ × ℤ} {h : ℝ} (hz : ‖cx 80 z - rotor (2^14*h)‖ ≤ 1/2^70) :
    ∃ vs, Rows 0 h vs ∧ ∀ {α : Type} (f : List (Vec × Vec) → α), seedF z f = f vs := by
  have c := cut_near 54 26 z.1 z.2
  rw [show 54+26 = 80 by rfl] at c
  have n : ‖cx 54 (z.1 >>> 26, z.2 >>> 26) - rotor (2^14*h)‖ ≤ 17/2/2^56 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (cx 80 z) _).trans ((add_le_add c hz).trans (by norm_num))
  refine ⟨_, ?_, fun f => by simp only [seedF, forceNat_eq]; rfl⟩
  generalize z.1 >>> 26 = x at *
  generalize z.2 >>> 26 = y at *
  have sm := lane_small (rotor_norm (2^14*h)).le (by norm_num) n
  obtain ⟨x1, x2⟩ := abs_le.mp sm.1
  obtain ⟨y1, y2⟩ := abs_le.mp sm.2
  have ok (u : ℤ) (h1 : -2^55 ≤ u) (h2 : u ≤ 2^55) : VOk 1 (fun _ => u) ((u + 2^55).toNat, (2^55 - u).toNat) := by
    refine ⟨?_, ?_, fun i _ => abs_le.mpr ⟨h1, h2⟩⟩
    · dsimp only; rw [Int.toNat_of_nonneg (by linarith), ones_one]; simp [ipack]
    · dsimp only; rw [Int.toNat_of_nonneg (by linarith), ones_one]; simp [ipack]
  have neg (u : ℤ) (h1 : -2^55 ≤ u) (h2 : u ≤ 2^55) : VOk 1 (fun _ => -u) ((2^55 - u).toNat, (u + 2^55).toNat) := by
    have := ok (-u) (by linarith) (by linarith)
    rwa [show -u + 2^55 = 2^55 - u by ring, show 2^55 - -u = u + 2^55 by ring] at this
  have conj : ‖((x:ℂ) + ((-y : ℤ) : ℂ)*I)/2^54 - rotor (((0:ℕ)-2^14)*h)‖ ≤ 17/2/2^56 := by
    have e : ((x:ℂ) + ((-y : ℤ) : ℂ)*I)/2^54 - rotor (((0:ℕ)-2^14)*h) = (starRingEnd ℂ) (cx 54 (x, y) - rotor (2^14*h)) := by
      rw [show (((0:ℕ):ℝ)-2^14)*h = -(2^14*h) by push_cast; ring, rotor_eq, rotor_eq, Real.cos_neg, Real.sin_neg]
      unfold cx
      simp only [map_sub, map_div₀, map_add, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
      push_cast; ring
    rw [e, Complex.norm_conj]; exact n
  have er (k : ℕ) : 17/2/2^56 ≤ rowErr 0 k := by
    unfold rowErr
    have : (1:ℝ) ≤ (1+2^0/2^14)^k := one_le_pow₀ (by norm_num)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    calc (17/2/2^56 : ℝ) ≤ ((0:ℕ)+1)*(9+2*k)/2^56*1 := by
          rw [mul_one]; gcongr; push_cast; linarith
      _ ≤ _ := by gcongr
  have even (k : ℕ) (hk : (-1:ℝ)^k = 1) : Row (2^0) (point h k) (rowErr 0 k)
      (((x + 2^55).toNat, (2^55 - x).toNat), ((2^55 - y).toNat, (y + 2^55).toNat)) := by
    refine ⟨_, _, ok x x1 x2, neg y y1 y2, fun i hi => ?_⟩
    have i0 : i = 0 := by simpa using hi
    subst i0
    refine le_trans (le_of_eq ?_) (conj.trans (er k))
    unfold lane point
    rw [show ((((0:ℕ):ℝ)-2^14)/2^14)^k = 1 by rw [show (((0:ℕ):ℝ)-2^14)/2^14 = -1 by norm_num, hk]]
    simp
  have odd (k : ℕ) (hk : (-1:ℝ)^k = -1) : Row (2^0) (point h k) (rowErr 0 k)
      (((2^55 - x).toNat, (x + 2^55).toNat), ((y + 2^55).toNat, (2^55 - y).toNat)) := by
    refine ⟨_, _, neg x x1 x2, ok y y1 y2, fun i hi => ?_⟩
    have i0 : i = 0 := by simpa using hi
    subst i0
    refine le_trans (le_of_eq ?_) (conj.trans (er k))
    unfold lane point
    rw [show ((((0:ℕ):ℝ)-2^14)/2^14)^k = -1 by rw [show (((0:ℕ):ℝ)-2^14)/2^14 = -1 by norm_num, hk], ← norm_neg]
    congr 1
    push_cast; ring
  refine ⟨rfl, fun j hj => ?_⟩
  have hj : j < 5 := by simpa using hj
  interval_cases j
  · exact even 0 (by norm_num)
  · exact odd 1 (by norm_num)
  · exact even 2 (by norm_num)
  · exact odd 3 (by norm_num)
  · exact even 4 (by norm_num)

/-- The vectors of the binade `t`: the numbers `(c/2^14)^k*e^(icπ/2^t)`. -/
theorem vectors {t : ℕ} (ht : t ≤ 28) :
    ∃ vs, Rows 15 (π/2^t) vs ∧ ∀ {α : Type} (f : ℕ → List (Vec × Vec) → α),
      seedF (rot t 14) (fun vs => AsIf.BesselJ.buildF (low t) 1 1 vs f) = f (ones (2^15)) vs := by
  obtain ⟨sv, hsv, es⟩ := seed_ok (h := π/2^t) ((rot_near ht).trans (by norm_num))
  have zs : ∀ j (hj : j < (low t).length), ‖cx 56 (low t)[j] - rotor (2^(0+j)*(π/2^t))‖ ≤ 9/4/2^56 := by
    intro j hj
    simp only [low, List.getElem_map, List.getElem_range, Nat.zero_add]
    have := cut_near 56 24 (rot t j).1 (rot t j).2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (cx 80 (rot t j)) _).trans ((add_le_add this (rot_near ht)).trans (by norm_num))
  obtain ⟨vs, hvs, ev⟩ := AsIfReal.BesselJ.buildF_spec _ 0 sv (by simp [low]) zs hsv
  rw [show (2:ℕ)^0 = 1 by rfl, ones_one] at ev
  exact ⟨vs, hvs, fun f => by rw [es]; exact ev f⟩

end AsIfReal.TrigSinc
