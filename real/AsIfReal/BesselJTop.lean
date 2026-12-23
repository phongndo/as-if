import AsIfReal.BesselJNearCode
import AsIfReal.BesselJDeep
import AsIfReal.BesselINear
import AsIf.MathCore.BesselJNear

/-!
From the checks of the sweeps to correct rounding for every input from 8 on, for the functions of both kinds, and the
places of the inputs below 8 in their zones.
-/

namespace AsIfReal.BesselJ
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.BesselJ.Run Softsign AsIfReal.Erf AsIfReal.BesselI
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### From 8 on -/

theorem sums0 : ∀ e ≤ 124, Sums (AsIf.BesselJ.cut e ds0) := by
  intro e he
  have h : ∀ e < 125, Sums (AsIf.BesselJ.cut e ds0) := by
    have : ∀ e < 125, (((AsIf.BesselJ.cut e ds0).length % 2 = 0 ∧ (AsIf.BesselJ.cut e ds0).length ≤ 24 ∧ ∀ d ∈ AsIf.BesselJ.cut e ds0, |d| ≤ 2^80) ∧ (∀ k < 5, qsum (fun j => (five j).get k) (AsIf.BesselJ.cut e ds0) 0 ≤ 2^(2*k+1)) ∧
        qsum (fun _ => 1) (AsIf.BesselJ.cut e ds0) 0 ≤ 21/20 ∧ qsum (fun j => bin5 j*(1+1/2^8)^(j+6)) (AsIf.BesselJ.cut e ds0) 0 ≤ 11/25) := by decide +kernel
    intro e he
    obtain ⟨a, b, c, d⟩ := this e he
    exact ⟨⟨a.1, a.2.1, a.2.2⟩, b, c, d⟩
  exact h e (by omega)

theorem sums1 : ∀ e ≤ 124, Sums (AsIf.BesselJ.cut e ds1) := by
  intro e he
  have h : ∀ e < 125, Sums (AsIf.BesselJ.cut e ds1) := by
    have : ∀ e < 125, (((AsIf.BesselJ.cut e ds1).length % 2 = 0 ∧ (AsIf.BesselJ.cut e ds1).length ≤ 24 ∧ ∀ d ∈ AsIf.BesselJ.cut e ds1, |d| ≤ 2^80) ∧ (∀ k < 5, qsum (fun j => (five j).get k) (AsIf.BesselJ.cut e ds1) 0 ≤ 2^(2*k+1)) ∧
        qsum (fun _ => 1) (AsIf.BesselJ.cut e ds1) 0 ≤ 21/20 ∧ qsum (fun j => bin5 j*(1+1/2^8)^(j+6)) (AsIf.BesselJ.cut e ds1) 0 ≤ 11/25) := by decide +kernel
    intro e he
    obtain ⟨a, b, c, d⟩ := this e he
    exact ⟨⟨a.1, a.2.1, a.2.2⟩, b, c, d⟩
  exact h e (by omega)

/-- `change` between the two sides runs out of memory; these rewrites do not. -/
theorem farN_zero (second : Bool) (x : W) : farN second 0 x = farOf second false (evalJ TP0) (evalJ TQ0) (fneg 0x3e000000#32) x := by
  unfold farN; rw [show Nat.beq 0 0 = true from Nat.beq_refl 0, Bool.cond_true]

theorem farN_one (second : Bool) (x : W) : farN second 1 x = farOf second true (evalJ TP1) (evalJ TQ1) 0x3ec00000#32 x := by
  unfold farN; rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false]

/-- **From 8 on**, order 0, from the checks of the sweeps in any form. -/
theorem far_zero {second : Bool} {f : ℝ → ℝ} {hard : List (List W)}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second false*lin (second == false) (amps p0A p0B x) (amps q0A q0B x) (cos x) (sin x)| ≤ 1/2^76)
    (S : ∀ e ≤ 124, ∀ M, 2^23 ≤ M → M < 2^24 → Seen (second == false) (AsIf.BesselJ.cut e ds0) (deepN second 0 hard e) e M)
    {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : ∀ l ∈ hard, l.getD 0 0 ≠ x) : Rounds (f (real x)) (farN second 0 x) := by
  obtain ⟨e, M, he, h0, h1, rfl⟩ := inp_all lo hi
  rw [inp_real he h0 h1, farN_zero]
  rcases swept tables0 dsOk0 hf he h0 h1 (S e he M h0 h1) with r | d
  · exact r
  · rcases deepN_or he h0 h1 d with d | ⟨l, hl, p⟩
    · rw [show Nat.beq 0 0 = true from Nat.beq_refl 0, Bool.cond_true] at d
      exact deep_rounds coefs_ok.1 coefs_ok.2.1 exact_ok0 hf he h0 h1 d
    · exact absurd p (tab l hl)

/-- **From 8 on**, order 1, from the checks of the sweeps in any form. -/
theorem far_one {second : Bool} {f : ℝ → ℝ} {hard : List (List W)}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second true*lin (second == true) (amps p1A p1B x) (amps q1A q1B x) (cos x) (sin x)| ≤ 1/2^76)
    (S : ∀ e ≤ 124, ∀ M, 2^23 ≤ M → M < 2^24 → Seen (second == true) (AsIf.BesselJ.cut e ds1) (deepN second 1 hard e) e M)
    {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : ∀ l ∈ hard, l.getD 0 0 ≠ x) : Rounds (f (real x)) (farN second 1 x) := by
  obtain ⟨e, M, he, h0, h1, rfl⟩ := inp_all lo hi
  rw [inp_real he h0 h1, farN_one]
  rcases swept tables1 dsOk1 hf he h0 h1 (S e he M h0 h1) with r | d
  · exact r
  · rcases deepN_or he h0 h1 d with d | ⟨l, hl, p⟩
    · rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false] at d
      exact deep_rounds coefs_ok.2.2.1 coefs_ok.2.2.2 exact_ok1 hf he h0 h1 d
    · exact absurd p (tab l hl)

theorem hardOk_rounds {second shift : Bool} {X : Exact} {pA qA pB qB : List ℤ} (ok : ExactOk X pA qA pB qB) {f : ℝ → ℝ}
    (hf : ∀ x, 8 ≤ x → |√(π*x)*f x - sgn second shift*lin (second == shift) (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76)
    {hard : List (List W)} (H : hardOk second shift X hard) {l : List W} (hl : l ∈ hard) (lo : 0x41000000 ≤ (l.getD 0 0).toNat) :
    Rounds (f (real (l.getD 0 0))) (l.getD 1 0) := by
  obtain ⟨hi, h⟩ := H l hl lo
  obtain ⟨e, M, he, h0, h1, p⟩ := inp_all lo hi
  obtain ⟨n, -, -⟩ := inp_nat he h0 h1
  rw [p, n, show ((e+129)*2^23+M)/2^23 - 130 = e by omega, show 2^23 + ((e+129)*2^23+M)%2^23 = M by omega] at h
  rw [p, inp_real he h0 h1]
  exact hard_rounds ok hf he h0 h1 h

/-! ### Below 8 -/

/-- The zone of an input, with the value of the input. -/
theorem zone_place {cuts : List ℕ} {l : List Zone} {a e : ℕ} (h : zonesOk cuts l a e = true) {x : W} (lo : a ≤ x.toNat) (hi : x.toNat < e)
    (a0 : 2^23 ≤ a) (e1 : e ≤ 0x41000000) : ∃ i : ℕ, ∃ z : Zone, l[i]? = some z ∧ ∃ m : ℕ, z.lo ≤ m ∧ m < z.hi ∧ real x = (m:ℝ)/2^z.g ∧ finite x ∧
      x = AsIf.BesselI.wordOf z.g m ∧
      cuts.getD z.seg (2^32) ≤ x.toNat ∧ x.toNat < cuts.getD (z.seg+1) 0 := by
  obtain ⟨i, z, hz, m, m1, m2, w, m3, m4, g, c1, c2⟩ := zones_spec h lo hi
  obtain ⟨g', m', g1, g2, m5, m6, e, -, -, r, fx⟩ := code_parts (a := x) (by omega) (by omega)
  unfold Zone.at at w
  have hg : g' = z.g := by omega
  subst hg
  have hm : m' = m := by omega
  subst hm
  exact ⟨i, z, hz, m', m1, m2, r, fx, (AsIfReal.BesselI.wordOf_eq w).symm, c1, c2⟩

theorem lowOk_rounds {D : Local} {f : ℝ → ℝ} (N : Near D f) (s21 : D.s ≤ 21) (range : ∀ x : ℝ, 0 ≤ x → x ≤ 8 → |2^D.s*x - D.c| ≤ 2^D.b)
    {hard : List (List W)} (H : lowOk D hard) {l : List W} (hl : l ∈ hard) (hi : (l.getD 0 0).toNat < 0x41000000) :
    Rounds (f (real (l.getD 0 0))) (l.getD 1 0) := by
  obtain ⟨lo, h⟩ := H l hl hi
  obtain ⟨g, m, g1, g2, m1, m2, e, eg, em, r, -⟩ := code_parts (a := l.getD 0 0) (by omega) (by omega)
  rw [← eg, ← em] at h
  have g4 : 21 ≤ g := by omega
  have x8 : (m:ℝ)/2^g ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have a : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
    have b : (2:ℝ)^21 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g4
    calc (m:ℝ) ≤ 8*2^21 := by norm_num [-abs_nonneg] at *; linarith
      _ ≤ _ := by gcongr
  rw [r]
  exact entry_rounds N (by omega) (range _ (by positivity) x8) h

theorem jLocal_range (n : ℕ) (x : ℝ) (x0 : 0 ≤ x) (x8 : x ≤ 8) : |2^(jLocal n).s*x - (jLocal n).c| ≤ 2^(jLocal n).b := by
  change |2^4*x - ((0:ℕ):ℝ)| ≤ 2^7
  rw [Nat.cast_zero, _root_.sub_zero, abs_of_nonneg (by positivity)]
  linarith

end AsIfReal.BesselJ
