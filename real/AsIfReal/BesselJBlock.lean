import AsIfReal.BesselJTaylor
import AsIfReal.BesselJScan

/-!
The coefficients of a block. The amplitude `Σ_j d_j*(8/x)^j` with the factor `1/√(π*x)` has at the center `m*h`
the Taylor coefficients that the kernel computes in fixed point; the lanes then hold the scaled function values
with an error below `21/8*2^-48`.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex

open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The amplitude -/

def _root_.AsIf.BesselJ.Five.get (B : Five) : ℕ → ℤ
  | 0 => B.a
  | 1 => B.b
  | 2 => B.c
  | 3 => B.d
  | _ => B.e

theorem five_bin (j : ℕ) {k : ℕ} (hk : k < 5) : ((Five.get (five j) k : ℤ) : ℝ) = (-4)^k*bin ((j:ℝ)+1/2) k := by
  have m3 : 3 ∣ (2*j+1)*(2*j+3)*(2*j+5) := by
    have : ((2*j+1)*(2*j+3)*(2*j+5)) % 3 = 0 := by
      have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases h with h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨q, hq⟩ := m3
  have hq' : ((2*j+1)*(2*j+3)*(2*j+5) : ℝ) = 3*q := by exact_mod_cast hq
  have h3 : 4*(2*(j:ℤ)+1)*(2*j+3)*(2*j+5)/3 = 4*q := by
    have : (2*(j:ℤ)+1)*(2*j+3)*(2*j+5) = 3*q := by exact_mod_cast hq
    rw [show 4*(2*(j:ℤ)+1)*(2*j+3)*(2*j+5) = 4*((2*(j:ℤ)+1)*(2*j+3)*(2*j+5)) by ring, this]; omega
  have h4 : 2*(2*(j:ℤ)+1)*(2*j+3)*(2*j+5)*(2*j+7)/3 = 2*q*(2*j+7) := by
    have : (2*(j:ℤ)+1)*(2*j+3)*(2*j+5) = 3*q := by exact_mod_cast hq
    rw [show 2*(2*(j:ℤ)+1)*(2*j+3)*(2*j+5)*(2*j+7) = 3*(2*q*(2*j+7)) by
      linear_combination 2*(2*(j:ℤ)+7)*this]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  interval_cases k <;> simp only [five, Five.get, bin]
  · norm_num
  · push_cast; ring
  · push_cast; ring
  · rw [h3]; push_cast; linear_combination -(4/3:ℝ)*hq'
  · rw [h4]; push_cast; linear_combination -(2/3*(2*(j:ℝ)+7))*hq'

/-- The sums over the even and over the odd places of a list, from the power `j` on. -/
noncomputable def evens (w : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | [d], j => d/2^80*w j
  | d::_::ds, j => d/2^80*w j + evens w ds (j+2)

noncomputable def odds (w : ℕ → ℝ) : List ℤ → ℕ → ℝ
  | [], _ => 0
  | [_], _ => 0
  | _::d::ds, j => d/2^80*w (j+1) + odds w ds (j+2)

/-- What the sweep needs from the table. -/
structure TableOk (ds : List ℤ) : Prop where
  even : ds.length % 2 = 0
  short : ds.length ≤ 24
  small : ∀ d ∈ ds, |d| ≤ 2^80

theorem gather_step {d p v : ℤ} {V P : ℝ} {j : ℕ} (hj : j ≤ 23) (hd : |d| ≤ 2^80) (hV0 : 0 ≤ V) (hV : V ≤ 1)
    (hv : |(v:ℝ)/2^80 - V| ≤ 2/2^80) (hv0 : 0 ≤ v) (hv1 : v ≤ 2^80) (hP : P = V^j)
    (hp : |(p:ℝ)/2^80 - P| ≤ 3*(j:ℝ)/2^80) :
    |(((d*p) >>> 80 : ℤ) : ℝ)/2^80 - d/2^80*P| ≤ 70/2^80 ∧ |(((p*v) >>> 80 : ℤ) : ℝ)/2^80 - V^(j+1)| ≤ 3*((j+1:ℕ):ℝ)/2^80 := by
  have j' : (j:ℝ) ≤ 23 := by exact_mod_cast hj
  have P1 : |P| ≤ 1 := by rw [hP, abs_pow, abs_of_nonneg hV0]; exact pow_le_one₀ hV0 hV
  have one (a b : ℤ) : |(((a*b) >>> 80 : ℤ) : ℝ)/2^80 - (a/2^80)*(b/2^80)| ≤ 1/2^80 := by
    have := floor_shift (a*b) 80
    push_cast at this
    have e : (((a*b) >>> 80 : ℤ) : ℝ)/(2:ℝ)^80 - ((a:ℝ)/(2:ℝ)^80)*((b:ℝ)/(2:ℝ)^80) =
        ((((a*b) >>> 80 : ℤ) : ℝ) - (a:ℝ)*(b:ℝ)/(2:ℝ)^80)/(2:ℝ)^80 := by ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    exact div_le_div_of_nonneg_right this (by positivity)
  constructor
  · have d1 : |(d:ℝ)/2^80| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity), div_le_one (by positivity)]; exact_mod_cast hd
    have := mul_le_mul d1 hp (abs_nonneg _) (by norm_num)
    rw [← abs_mul, mul_sub] at this
    refine (abs_sub_le _ _ _).trans ((add_le_add (one d p) this).trans ?_)
    rw [one_mul, ← add_div]; gcongr; linarith
  · have v1 : |(v:ℝ)/2^80| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity), div_le_one (by positivity), abs_of_nonneg (by exact_mod_cast hv0)]
      exact_mod_cast hv1
    have a := mul_le_mul hp v1 (abs_nonneg _) (by positivity)
    have b := mul_le_mul P1 hv (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at a b
    have e : (((p*v) >>> 80 : ℤ) : ℝ)/(2:ℝ)^80 - V^(j+1) = ((((p*v) >>> 80 : ℤ) : ℝ)/(2:ℝ)^80 - ((p:ℝ)/(2:ℝ)^80)*((v:ℝ)/(2:ℝ)^80)) +
        (((p:ℝ)/(2:ℝ)^80 - P)*((v:ℝ)/(2:ℝ)^80) + P*((v:ℝ)/(2:ℝ)^80 - V)) := by rw [pow_succ V j, ← hP]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (one p v) ((abs_add_le _ _).trans (add_le_add a b))).trans (le_of_eq ?_))
    push_cast; ring

theorem five_size {j k : ℕ} (hj : j ≤ 23) (hk : k < 5) : |((Five.get (five j) k : ℤ) : ℝ)| ≤ 2^(7*k) := by
  have : ∀ j ≤ 23, ∀ k < 5, |Five.get (five j) k| ≤ 2^(7*k) := by decide +kernel
  exact_mod_cast this j hj k hk

theorem gatherF_spec {v : ℕ} {V : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ 1) (hv : |(v:ℝ)/2^80 - V| ≤ 2/2^80) (hv1 : v ≤ 2^80) :
    ∀ (ds : List ℤ) (j p : ℕ) (x y : Five), ds.length % 2 = 0 → j + ds.length ≤ 24 → (∀ d ∈ ds, |d| ≤ 2^80) →
    |(p:ℝ)/2^80 - V^j| ≤ 3*(j:ℝ)/2^80 → ∃ x' y' : Five,
      (∀ {α : Type} (f : Five → Five → α), gatherF v (rows j ds) p x y f = f x' y') ∧ ∀ k < 5,
        |((x'.get k : ℤ) : ℝ)/2^80 - (x.get k/2^80 + evens (fun j => V^j*(five j).get k) ds j)| ≤ (ds.length:ℝ)*(70*2^(7*k))/2^80 ∧
        |((y'.get k : ℤ) : ℝ)/2^80 - (y.get k/2^80 + odds (fun j => V^j*(five j).get k) ds j)| ≤ (ds.length:ℝ)*(70*2^(7*k))/2^80
  | [], j, p, x, y, _, _, _, _ => ⟨x, y, fun f => rfl, fun k _ => by simp [evens, odds]⟩
  | [_], j, p, x, y, h, _, _, _ => by simp at h
  | d::d'::ds, j, p, x, y, h, hl, hd, hp => by
    simp only [List.length_cons] at h hl
    have hvz : |(((v:ℤ):ℝ))/2^80 - V| ≤ 2/2^80 := by rw [Int.cast_natCast]; exact hv
    have hpz : |(((p:ℤ):ℝ))/2^80 - V^j| ≤ 3*(j:ℝ)/2^80 := by rw [Int.cast_natCast]; exact hp
    have s1 := gather_step (p := p) (v := v) (by omega : j ≤ 23) (hd d (by simp)) hV0 hV hvz
      (by positivity) (by exact_mod_cast hv1) rfl hpz
    have e1 : (((p:ℤ)*v) >>> 80 : ℤ) = (((p*v) >>> 80 : ℕ) : ℤ) := by
      rw [Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; norm_cast
    have p1 := s1.2
    rw [e1] at p1
    have s2 := gather_step (p := (((p*v) >>> 80 : ℕ) : ℤ)) (v := v) (by omega : j+1 ≤ 23) (hd d' (by simp)) hV0 hV hvz
      (by positivity) (by exact_mod_cast hv1) rfl p1
    have e2 : (((((p*v) >>> 80 : ℕ) : ℤ)*v) >>> 80 : ℤ) = (((((p*v) >>> 80)*v) >>> 80 : ℕ) : ℤ) := by
      rw [Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; norm_cast
    have p2 := s2.2
    rw [e2, Int.cast_natCast] at p2
    generalize ht : ((d*(p:ℤ)) >>> 80 : ℤ) = t at s1
    generalize ht' : ((d'*(((p*v) >>> 80 : ℕ) : ℤ)) >>> 80 : ℤ) = t' at s2
    obtain ⟨x', y', ef, near⟩ := gatherF_spec hV0 hV hv hv1 ds (j+2) ((((p*v) >>> 80)*v) >>> 80)
      ⟨x.a + t*(five j).a, x.b + t*(five j).b, x.c + t*(five j).c, x.d + t*(five j).d, x.e + t*(five j).e⟩
      ⟨y.a + t'*(five (j+1)).a, y.b + t'*(five (j+1)).b, y.c + t'*(five (j+1)).c, y.d + t'*(five (j+1)).d, y.e + t'*(five (j+1)).e⟩
      (by omega) (by omega) (fun d hd' => hd d (by simp [hd'])) p2
    refine ⟨x', y', fun f => ?_, fun k hk => ?_⟩
    · rw [← ef f]
      simp only [rows, gatherF, forceInt_eq, forceNat_eq, Five.force, ht]
      rw [← ht']
      rfl
    · obtain ⟨n1, n2⟩ := near k hk
      have g1 : ∀ (x : Five) (t : ℤ) (B : Five), Five.get ⟨x.a + t*B.a, x.b + t*B.b, x.c + t*B.c, x.d + t*B.d, x.e + t*B.e⟩ k =
          x.get k + t*B.get k := by intro x t B; interval_cases k <;> rfl
      rw [g1] at n1 n2
      have b1 := five_size (by omega : j ≤ 23) hk
      have b2 := five_size (by omega : j+1 ≤ 23) hk
      have m1 := mul_le_mul s1.1 b1 (abs_nonneg _) (by positivity)
      have m2 := mul_le_mul s2.1 b2 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at m1 m2
      have q : (0:ℝ) < 2^(7*k) := by positivity
      simp only [evens, odds, List.length_cons]
      push_cast at n1 n2 ⊢
      constructor
      · rw [show ((x'.get k : ℤ) : ℝ)/2^80 - (x.get k/2^80 + (d/2^80*(V^j*(five j).get k) + evens (fun j => V^j*(five j).get k) ds (j+2))) =
          (((x'.get k : ℤ) : ℝ)/2^80 - ((x.get k + t*(five j).get k)/2^80 + evens (fun j => V^j*(five j).get k) ds (j+2))) +
          (t/2^80 - d/2^80*V^j)*(five j).get k by ring]
        refine (abs_add_le _ _).trans ((add_le_add n1 m1).trans ?_)
        rw [show (ds.length:ℝ)*(70*2^(7*k))/2^80 + 70/2^80*2^(7*k) = (ds.length+1)*(70*2^(7*k))/2^80 by ring]
        gcongr; linarith
      · rw [show ((y'.get k : ℤ) : ℝ)/2^80 - (y.get k/2^80 + (d'/2^80*(V^(j+1)*(five (j+1)).get k) + odds (fun j => V^j*(five j).get k) ds (j+2))) =
          (((y'.get k : ℤ) : ℝ)/2^80 - ((y.get k + t'*(five (j+1)).get k)/2^80 + odds (fun j => V^j*(five j).get k) ds (j+2))) +
          (t'/2^80 - d'/2^80*V^(j+1))*(five (j+1)).get k by ring]
        refine (abs_add_le _ _).trans ((add_le_add n2 m2).trans ?_)
        rw [show (ds.length:ℝ)*(70*2^(7*k))/2^80 + 70/2^80*2^(7*k) = (ds.length+1)*(70*2^(7*k))/2^80 by ring]
        gcongr; linarith

end AsIfReal.BesselJ
