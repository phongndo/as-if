import AsIfReal.SinfTurns
import AsIfReal.TanfBoxes

/-!
The test of a box: every value is far from the midpoints of its binade, or the check of single inputs accepts it.
-/

namespace AsIfReal.Sinf
open AsIf AsIf.Sinf AsIf.Sweep AsIf.Trig AsIf.Packed AsIfReal AsIfReal.BesselJ AsIfReal.Tanf Real
open AsIf.Tanf (P roundF lanesF topE)
open AsIf.BesselJ (Level levelF bad)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The error of the C code -/

noncomputable def errW (r : Bound) (y : ℝ) : ℝ :=
  (if y + 1/2^100 ≤ 1/42 then r.c0*y else if y + 1/2^100 ≤ 7/10 then r.c1*y + r.d else r.e)/(10000*2^48) + r.ext/2^120

/-- In units of `2^-120`, the value `y` is farther than its error and one unit from the midpoints of its binade,
and half the distance of two midpoints is at least twice the error. -/
def FarW (r : Bound) (y : ℝ) : Prop := ∀ h q : ℕ, (2:ℝ)^(h+24) ≤ 2^120*y → 2^120*y < 2^(h+25) →
  2^120*errW r y + 1 ≤ |2^120*y - (2*q+1)*2^h| ∧ 2*(2^120*errW r y + 1) ≤ 2^h

/-- The size of the numbers of a bound. -/
structure Usual (r : Bound) : Prop where
  c0 : r.c0 ≤ 910000
  c1 : r.c1 ≤ 405000
  d : r.d ≤ 34000
  e : r.e ≤ 350000
  ext : r.ext ≤ 2^63
  low : r.c0 ≤ r.c1 + 42*r.d
  high : 7*r.c1 + 10*r.d ≤ 10*r.e

theorem usual (t : ℕ) : Usual (boundOf t) := by
  unfold boundOf
  by_cases h : t < 27
  · rw [Nat.blt_eq.mpr h, Bool.cond_true]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, Nat.pow_le_pow_right (by norm_num) (by omega), by norm_num,
        by norm_num⟩
  · rw [show Nat.blt t 27 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h, Bool.cond_false]
    exact ⟨by decide, by decide, by decide, by decide, Nat.pow_le_pow_right (by decide) (by decide), by decide, by decide⟩

/-- The error is at most `150` times `2^-48` times the end of the binade, unless the value is very small. -/
theorem err_top {r : Bound} (hr : Usual r) {y : ℝ} {h : ℕ} (hh : 80 ≤ h) (y0 : 0 < y) (hi : 2^120*y < 2^(h+25)) :
    2^120*errW r y ≤ 160*(2^(h+25)/2^48) ∧ (81 ≤ h → 2^120*errW r y ≤ 150*(2^(h+25)/2^48)) := by
  have c0 : (r.c0:ℝ) ≤ 910000 := by exact_mod_cast hr.c0
  have c1 : (r.c1:ℝ) ≤ 405000 := by exact_mod_cast hr.c1
  have d : (r.d:ℝ) ≤ 34000 := by exact_mod_cast hr.d
  have e : (r.e:ℝ) ≤ 350000 := by exact_mod_cast hr.e
  have ext : (r.ext:ℝ) ≤ 2^63 := by exact_mod_cast hr.ext
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2^(h+25)/2^48 := ⟨_, rfl⟩
  have T0 : 2^57 ≤ T := by
    rw [hT, le_div_iff₀ (by positivity), ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have T1 : 81 ≤ h → 2^58 ≤ T := fun h1 => by
    rw [hT, le_div_iff₀ (by positivity), ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have eT : (2:ℝ)^(h+25) = T*2^48 := by rw [hT]; field_simp
  rw [← hT]
  rw [eT] at hi
  have two : (1:ℝ) < 2 := by norm_num
  have E : 2^120*errW r y = (if y + 1/2^100 ≤ 1/42 then (r.c0:ℝ)*(2^120*y) else if y + 1/2^100 ≤
      7/10 then (r.c1:ℝ)*(2^120*y) + (r.d:ℝ)*2^120 else (r.e:ℝ)*2^120)/(10000*2^48) + r.ext := by
    unfold errW; split_ifs <;> field_simp
  rw [E]
  have V0 : 0 < 2^120*y := by positivity
  by_cases a : y + 1/2^100 ≤ 1/42
  · rw [ite_eq_left a]
    have : (r.c0:ℝ)*(2^120*y)/(10000*2^48) ≤ 91*T := by
      rw [div_le_iff₀ (by positivity)]
      calc (r.c0:ℝ)*(2^120*y) ≤ 910000*(T*2^48) := by gcongr
        _ = _ := by ring
    constructor
    · linarith
    · intro h1; have := T1 h1; linarith
  · rw [ite_eq_right a]
    have big : (2:ℝ)^120 ≤ 32*(T*2^48) := by
      have : (2:ℝ)^120 < 2^(h+31) := by
        rw [show h+31 = h+25+6 by omega, pow_add, eT]; linarith
      have := (pow_lt_pow_iff_right₀ two).mp this
      have : (2:ℝ)^120 ≤ 2^(h+30) := pow_le_pow_right₀ (by norm_num) (by omega)
      rwa [show h+30 = h+25+5 by omega, pow_add, eT, mul_comm, show (2:ℝ)^5 = 32 by norm_num] at this
    have x1 : (r.ext:ℝ) ≤ 1/16*T := by linarith [show (2:ℝ)^63 = 1/16/32/2^48*2^120 by norm_num]
    have main : (if y + 1/2^100 ≤ 7/10 then r.c1*(2^120*y) + r.d*2^120 else (r.e:ℝ)*2^120)/(10000*2^48) ≤ 149.5*T := by
      rw [div_le_iff₀ (by positivity)]
      split_ifs with b
      · have h1 : (r.c1:ℝ)*(2^120*y) ≤ 405000*(T*2^48) := by gcongr
        have h2 : (r.d:ℝ)*2^120 ≤ 34000*(32*(T*2^48)) := by gcongr
        linarith
      · have big : (2:ℝ)^120 ≤ T*2^48 := by
          have : (2:ℝ)^120 < 2^(h+26) := by
            rw [show h+26 = h+25+1 by omega, pow_add, eT]; linarith
          have := (pow_lt_pow_iff_right₀ two).mp this
          rw [← eT]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (r.e:ℝ)*2^120 ≤ 350000*(T*2^48) := by gcongr
        linarith
    constructor
    · linarith
    · intro _; linarith

/-! ### The lanes -/

/-- What the test shows for a lane with the scaled value `V`. -/
theorem lanes_far {w : Waves} {n acc bias t R : ℕ} {G : ℕ → ℤ} {body : ℤ → ℤ →
    Bool} {i j : ℤ} (hn : n = 2^w.v.a*2^w.v.b) (one : w.v.one = ones n)
    (l1 : w.v.l1 = lvl n thr 87) (l2 : w.v.l2 = lvl n (2*thr) 85) (tp : w.v.tp = 2^113*ones n) (hg : Lanes n G acc bias)
        (hG : ∀ l < n, |(G l:ℝ)| ≤ (R:ℝ) - 2^67)
    (hR : R ≤ 2^109) (hb : bias ≤ 2^58) (t0 : 2^110 ≤ t) (t1 : t < 2^111)
    (ok : cond (and (Nat.ble (Nat.add (Nat.pow 2 110) R) t) (Nat.ble (Nat.add t R) (Nat.pow 2 111)))
      (lanesF body w.v w.v.l1 acc (Nat.sub (Nat.add t (Nat.add (Nat.pow 2 113) (Nat.pow 2 86))) (Nat.mul (Nat.pow 2 55)
          bias)) i j)
      (lanesF body w.v w.v.l2 acc (Nat.sub (Nat.add t (Nat.pow 2 113)) (Nat.mul (Nat.pow 2 55) bias)) i j) = true)
    {l : ℕ} (hl : l < n) {V : ℝ} (hV : |V - (t + G l)| ≤ 2^66) : body (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)) = true ∨
      (2^110 < V ∧ V < 2^111 ∧ ∀ q : ℕ, 19*2^66 ≤ |V - (2*q+1)*2^86|) ∨ (2^109 < V ∧ V < 2^112 ∧ ∀ q : ℕ, 39*2^66 ≤
          |V - q*2^85|) := by
  subst hn
  have Gs : ∀ l < 2^w.v.a*2^w.v.b, |G l| ≤ 2^109 := fun l hl => by
    have a := hG l hl
    have b : (R:ℝ) ≤ 2^109 := by exact_mod_cast hR
    have : |(G l:ℝ)| ≤ 2^109 := by linarith [show (0:ℝ) < 2^67 by positivity]
    exact_mod_cast this
  have fits : ∀ A0 : ℕ, 2^113 ≤ A0 → A0 + 2^110 ≤ 2^114 → Fits 118 (2^w.v.a*2^w.v.b) (fun i => (G i + A0).toNat)
      (acc + (A0 - 2^55*bias)*ones (2^w.v.a*2^w.v.b)) ∧
      (∀ i < 2^w.v.a*2^w.v.b, 0 ≤ G i + A0) ∧ ∀ i < 2^w.v.a*2^w.v.b, G i + A0 < 2^114 := fun A0 h1 h2 => by
    have lo : ∀ i < 2^w.v.a*2^w.v.b, 0 ≤ G i + A0 := fun i hi => by have := abs_le.mp (Gs i hi); omega
    have hi : ∀ i < 2^w.v.a*2^w.v.b, G i + A0 < 2^114 := fun i hi => by have := abs_le.mp (Gs i hi); omega
    refine ⟨fits_shifted ?_ lo (fun i h => (hi i h).trans (by norm_num)), lo, hi⟩
    have bb : 2^55*bias ≤ A0 := by
      have : 2^55*bias ≤ 2^55*2^58 := Nat.mul_le_mul_left _ hb
      omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub bb, hg.val]; push_cast; ring
  have hV' := abs_le.mp hV
  have hGl := abs_le.mp (hG l hl)
  have t0' : (2:ℝ)^110 ≤ t := by exact_mod_cast t0
  have t1' : (t:ℝ) < 2^111 := by exact_mod_cast t1
  have hR' : (R:ℝ) ≤ 2^109 := by exact_mod_cast hR
  have thr2 : (2:ℕ)*(2*thr) ≤ 2^112 := by decide
  cases o : (and (Nat.ble (Nat.add (Nat.pow 2 110) R) t) (Nat.ble (Nat.add t R) (Nat.pow 2 111))) with
  | true =>
    rw [o, Bool.cond_true, l1] at ok
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at o
    have o1 : (2:ℝ)^110 + R ≤ t := by exact_mod_cast o.1
    have o2 : (t:ℝ) + R ≤ 2^111 := by exact_mod_cast o.2
    rcases lanesF_spec one tp ok hl with h | h
    · exact .inl h
    refine .inr (.inl ⟨by linarith, by linarith, fun q => ?_⟩)
    obtain ⟨F, f0, f1⟩ := fits (t + (2^113+2^86)) (by omega) (by omega)
    have far := unmarked (A0 := t + (2^113+2^86)) (thr := thr) (by decide) (by decide) F f0 f1 hl h (q+1+2^26)
    have far := (Int.cast_le (R := ℝ)).mpr far
    rw [Int.cast_abs, Int.cast_natCast] at far
    have e : ((G l + ((t + (2^113+2^86) : ℕ):ℤ) - ((q:ℤ)+1+2^26)*2^87 : ℤ) : ℝ) = (V - (2*q+1)*2^86) - (V - (t+G l)) :=
        by push_cast; ring
    rw [e] at far
    have := abs_sub (V - (2*q+1)*2^86) (V - (t+G l))
    have k : ((thr:ℕ):ℝ) = 20*2^66 := by unfold thr; push_cast; norm_num
    rw [k] at far
    linarith
  | false =>
    rw [o, Bool.cond_false, l2] at ok
    rcases lanesF_spec one tp ok hl with h | h
    · exact .inl h
    refine .inr (.inr ⟨by linarith, by linarith, fun q => ?_⟩)
    obtain ⟨F, f0, f1⟩ := fits (t + 2^113) (by omega) (by omega)
    have far := unmarked (A0 := t + 2^113) (thr := 2*thr) thr2 (by decide) F f0 f1 hl h (q+2^28)
    have far := (Int.cast_le (R := ℝ)).mpr far
    rw [Int.cast_abs, Int.cast_natCast] at far
    have e : ((G l + ((t + 2^113 : ℕ):ℤ) - ((q:ℤ)+2^28)*2^85 : ℤ) : ℝ) = (V - q*2^85) - (V - (t+G l)) := by push_cast; ring
    rw [e] at far
    have := abs_sub (V - q*2^85) (V - (t+G l))
    have k : ((2*thr:ℕ):ℝ) = 40*2^66 := by unfold thr; push_cast; norm_num
    rw [k] at far
    linarith

/-- From the scaled value to the value. -/
theorem far_scaled {r : Bound} (hr : Usual r) {v V : ℝ} {m : ℕ} (hm : 105 ≤ m) (eV : V = 2^120*v*2^110/2^m)
    (h : (2^110 < V ∧ V < 2^111 ∧ ∀ q : ℕ, 19*2^66 ≤ |V - (2*q+1)*2^86|) ∨ (2^109 < V ∧ V < 2^112 ∧ ∀ q : ℕ, 39*2^66 ≤
        |V - q*2^85|)) : FarW r v := by
  intro h' q lo hi
  have M : (0:ℝ) < 2^m := by positivity
  have two : (1:ℝ) < 2 := by norm_num
  have V0 : 0 < V := by rcases h with h | h <;> exact lt_trans (by positivity) h.1
  have e1 : 2^120*v = V*2^m/2^110 := by rw [eV]; field_simp
  have v0 : 0 < v := by
    have : 0 < 2^120*v := by rw [e1]; positivity
    by_contra c
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^120 by positivity) (not_lt.mp c)]
  have half {k : ℕ} (hk : 80 ≤ k) (hi : 2^120*v < 2^(k+25)) : 2*(2^120*errW r v + 1) ≤ 2^k := by
    have a := (err_top hr hk v0 hi).1
    have : 160*((2:ℝ)^(k+25)/2^48) = 640/2^25*2^k := by rw [pow_add]; field_simp; norm_num
    rw [this] at a
    have p : (2:ℝ)^80 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  -- the distance in both units
  have dist (c : ℝ) : |V - c*(2^110/2^m)| = abs (2^120*v - c) * (2^110/2^m) := by
    rw [← abs_of_pos (show (0:ℝ) < 2^110/2^m by positivity), ← abs_mul, abs_of_pos (show (0:ℝ) < 2^110/2^m by positivity), eV]
    congr 1; ring
  rcases h with ⟨lo', hi', far⟩ | ⟨lo', hi', far⟩
  · have b1 : (2:ℝ)^m < 2^120*v := by
      rw [e1, lt_div_iff₀ (by positivity)]; nlinarith
    have b2 : 2^120*v < 2^(m+1) := by
      rw [e1, div_lt_iff₀ (by positivity), pow_succ]; nlinarith [show (2:ℝ)^111 = 2*2^110 by norm_num]
    have c1 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo b2)
    have c2 := (pow_lt_pow_iff_right₀ two).mp (b1.trans hi)
    obtain rfl : m = h'+24 := by omega
    refine ⟨?_, half (by omega) hi⟩
    have a := (err_top hr (h := h') (by omega) v0 hi).2 (by omega)
    have f := far q
    have g : (2*(q:ℝ)+1)*2^86 = (2*q+1)*2^h'*(2^110/2^(h'+24)) := by rw [pow_add]; field_simp
    rw [g, dist, mul_div_assoc', le_div_iff₀ (by positivity)] at f
    have k : 150*((2:ℝ)^(h'+25)/2^48) + 1 ≤ 19*2^66*2^(h'+24)/2^110 := by
      rw [pow_add, pow_add]
      have : (2:ℝ)^81 ≤ 2^h' := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine (show 2^120*errW r v + 1 ≤ 19*2^66*2^(h'+24)/2^110 by linarith).trans ?_
    rw [div_le_iff₀ (by positivity)]; exact f
  · have b1 : (2:ℝ)^m < 2^120*v*2 := by
      rw [e1, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith [show (2:ℝ)^110 = 2*2^109 by norm_num]
    have b2 : 2^120*v < 2^(m+2) := by
      rw [e1, div_lt_iff₀ (by positivity), pow_add]; nlinarith [show (2:ℝ)^112 = 2^2*2^110 by norm_num]
    have c1 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo b2)
    have c2 := (pow_lt_pow_iff_right₀ two).mp (show (2:ℝ)^m < 2^(h'+26) by rw [show h'+26 = h'+25+1 by omega, pow_succ]; linarith)
    refine ⟨?_, half (by omega) hi⟩
    obtain ⟨k, hk, k2⟩ : ∃ k, h' + 25 = m + k ∧ k ≤ 2 := ⟨h'+25-m, by omega, by omega⟩
    have a := err_top hr (h := h') (by omega) v0 hi
    have g : (((2*q+1)*2^k : ℕ):ℝ)*2^85 = (2*q+1)*2^h'*(2^110/2^m) := by
      have : (2:ℝ)^h'*2^25 = 2^m*2^k := by rw [← pow_add, ← pow_add, hk]
      push_cast
      rw [mul_div_assoc', eq_div_iff (by positivity)]
      calc _ = (2*(q:ℝ)+1)*(2^m*2^k)*2^85 := by ring
        _ = (2*(q:ℝ)+1)*(2^h'*2^25)*2^85 := by rw [this]
        _ = _ := by ring
    have f := far ((2*q+1)*2^k)
    rw [g, dist, mul_div_assoc', le_div_iff₀ (by positivity)] at f
    have M' : (2:ℝ)^(h'+25) = 2^m*2^k := by rw [← pow_add, hk]
    have M1 : (2:ℝ)^105 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
    have kk : 2^120*errW r v + 1 ≤ 39*2^66*2^m/2^110 := by
      have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · have := a.1; rw [M'] at this; linarith
      · have := a.1; rw [M'] at this; linarith
      · have := a.2 (by omega); rw [M'] at this; linarith
    refine kk.trans ?_
    rw [div_le_iff₀ (by positivity)]; exact f
/-! ### One function on a box -/

/-- A factor, rounded down. -/
theorem factor {X s a : ℕ} {x : ℝ} (hX : |(X:ℝ)/2^120 - x| ≤ x/2^60) (ha : a = X/2^s) (a1 : a ≤ 2^58) (x0 : 0 ≤ x)
    : |(a:ℝ) - x*2^120/2^s| ≤ 2 := by
  have f := floor_two X s
  rw [← ha] at f
  have S : (0:ℝ) < 2^s := by positivity
  have a1 : (a:ℝ) ≤ 2^58 := by exact_mod_cast a1
  obtain ⟨α, hα⟩ : ∃ α, α = x*2^120/2^s := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have e : (X:ℝ)/2^s - α = ((X:ℝ)/2^120 - x)*(2^120/2^s) := by rw [hα]; field_simp
  have d : |(X:ℝ)/2^s - α| ≤ α/2^60 := by
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^120/2^s by positivity)]
    calc _ ≤ x/2^60*(2^120/2^s) := by gcongr
      _ = _ := by rw [hα]; ring
  rw [← hα]
  have d := abs_le.mp d
  rw [abs_le]; constructor <;> linarith [f.1, f.2, d.1, d.2]

/-- One product of the sum in a lane. -/
theorem product_near {a : ℕ} {u : ℤ} {α F : ℝ} (ha : |(a:ℝ) - α| ≤ 2) (hu : |(u:ℝ) - 2^54*F| ≤ 80) (hF : |F| ≤ 1/4) :
    |(a:ℝ)*u - α*(2^54*F)| ≤ (a:ℝ)*80 + 2^53 := by
  have e : (a:ℝ)*u - α*(2^54*F) = a*((u:ℝ) - 2^54*F) + ((a:ℝ) - α)*(2^54*F) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]; gcongr
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)]
    calc _ ≤ 2*((2:ℝ)^54*(1/4)) := by gcongr
      _ = _ := by norm_num

theorem test_spec {E1 E2 : ℕ} {w : Waves} (hw : WavesOk E1 E2 w) {r : Bound} (hr : Usual r) {body : ℤ → ℤ → Bool} {Y X u : ℕ}
    {U V : ℕ → ℤ} {F C : ℕ → ℝ} {y x : ℝ}
    (hU : Holds (2^w.v.a*2^w.v.b) U u) (hV : Holds (2^w.v.a*2^w.v.b) V w.cs) (nU : ∀ l < 2^w.v.a*2^w.v.b, |(U l:ℝ)
        - 2^54*F l| ≤ 80)
    (nV : ∀ l < 2^w.v.a*2^w.v.b, |(V l:ℝ) - 2^54*C l| ≤ 80) (hF : ∀ l < 2^w.v.a*2^w.v.b, |F l| ≤
        scaled w.v.eta (reach E1 E2 w.v.a w.v.b))
    (hC : ∀ l < 2^w.v.a*2^w.v.b, |C l| ≤ scaled w.v.eta (reach E1 E2 w.v.a w.v.b))
    (hY : |(Y:ℝ)/2^120 - y| ≤ y/2^60) (hX : |(X:ℝ)/2^120 - x| ≤ x/2^60) (y0 : 1/2^33 ≤ y) (y1 : y ≤ 1) (x0 : 0 ≤ x) {i j : ℤ}
    (ok : test body w Y X u i j = true) {l : ℕ} (hl : l < 2^w.v.a*2^w.v.b) :
    body (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)) = true ∨ FarW r (y + (x*F l + y*C l)/2^w.v.eta) := by
  unfold test at ok
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have hY' := abs_le.mp hY
  have Y0 : 0 < Y := by
    have : (0:ℝ) < Y/2^120 := by linarith
    have : (0:ℝ) < Y := by rwa [div_pos_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  have Y1 : Y < 2^121 := by
    have : (Y:ℝ)/2^120 < 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    have : (Y:ℝ) < 2^121 := by linarith [show (2:ℝ)^121 = 2*2^120 by norm_num]
    exact_mod_cast this
  have tY := topE_spec Y0 Y1
  generalize topE Y 121 = m at *
  have hs (x n : ℕ) : Nat.shiftRight x n = x/2^n := Nat.shiftRight_eq_div_pow _ _
  have hl4 : Nat.div (Nat.shiftLeft Y 110) (Nat.pow 2 m) = Y*2^110/2^m := by
    change Nat.shiftLeft Y 110/2^m = _; rw [show Nat.shiftLeft Y 110 = Y*2^110 from Nat.shiftLeft_eq _ _]
  simp only [forceNat_eq, hs] at ok
  rw [hl4, Bool.and_eq_true] at ok
  obtain ⟨g, ok⟩ := ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at g
  obtain ⟨m105, hR, hb⟩ := g
  obtain ⟨s, hse⟩ : ∃ s, s = m + w.v.eta - 56 := ⟨_, rfl⟩
  have hs' : Nat.sub (Nat.add m w.v.eta) 56 = s := hse.symm
  rw [hs'] at ok hR hb
  obtain ⟨a, ha⟩ : ∃ a, a = X/2^s := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = Y/2^s := ⟨_, rfl⟩
  rw [← ha, ← hb'] at ok hR hb
  change (a + b)*w.v.w1 + 2^67 ≤ 2^109 at hR
  change a + b ≤ 2^58 at hb
  have lan := ((Tanf.Lanes.zero (2^w.v.a*2^w.v.b)).add hU a).add hV b
  have e1 : 0 + a*u + b*w.cs = a*u + b*w.cs := by ring
  have e2 : 0 + a + b = a + b := by ring
  rw [e1, e2] at lan
  obtain ⟨t, ht⟩ : ∃ t, t = Y*2^110/2^m := ⟨_, rfl⟩
  rw [← ht] at ok
  have tb : 2^110 ≤ t ∧ t < 2^111 := by
    rw [ht]; constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]; exact Nat.mul_le_mul_right _ tY.1
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc Y*2^110 < 2^(m+1)*2^110 := Nat.mul_lt_mul_of_pos_right tY.2 (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have M : (0:ℝ) < 2^m := by positivity
  have fa := factor hX ha (by omega) x0
  have fb := factor hY hb' (by omega) yp.le
  have rq := hw.reach
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have ab : (a:ℝ) + b ≤ 2^58 := by exact_mod_cast hb
  -- the size of the sum
  have size : ∀ l < 2^w.v.a*2^w.v.b, |((0 + (a:ℤ)*U l + b*V l : ℤ):ℝ)| ≤ (((a+b)*w.v.w1 + 2^67 : ℕ):ℝ) - 2^67 := fun l hl => by
    have one {z : ℤ} {Z : ℝ} (h : |(z:ℝ) - 2^54*Z| ≤ 80) (hZ : |Z| ≤ scaled w.v.eta (reach E1 E2 w.v.a w.v.b)) : |(z:ℝ)| ≤
        w.v.w1 := by
      have := abs_sub_abs_le_abs_sub (z:ℝ) (2^54*Z)
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)] at this
      have : (2:ℝ)^54*|Z| ≤ 2^54*scaled w.v.eta (reach E1 E2 w.v.a w.v.b) := by gcongr
      linarith [hw.w1]
    have h1 := mul_le_mul_of_nonneg_left (one (nU l hl) (hF l hl)) a0
    have h2 := mul_le_mul_of_nonneg_left (one (nV l hl) (hC l hl)) b0
    push_cast
    rw [zero_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    linarith
  -- the scaled value
  obtain ⟨v, hv⟩ : ∃ v, v = y + (x*F l + y*C l)/2^w.v.eta := ⟨_, rfl⟩
  have near : |2^120*v*2^110/2^m - (t + ((0 + (a:ℤ)*U l + b*V l : ℤ):ℝ))| ≤ 2^66 := by
    have pw : (2:ℝ)^s*2^56 = 2^m*2^w.v.eta := by
      rw [← pow_add, ← pow_add]; congr 1; have := hw.eta3; change 105 ≤ m at m105; omega
    have S : (0:ℝ) < 2^s := by positivity
    have N : (0:ℝ) < 2^w.v.eta := by positivity
    have q1 (x F : ℝ) : 2^120*(x*F/2^w.v.eta)*2^110/2^m = x*2^120/2^s*(2^54*F) := by
      rw [show 2^120*(x*F/2^w.v.eta)*2^110/2^m = x*F*2^230/(2^m*2^w.v.eta) by field_simp, ← pw]
      field_simp
    have e : 2^120*v*2^110/2^m = 2^120*y*2^110/2^m + x*2^120/2^s*(2^54*F l) + y*2^120/2^s*(2^54*C l) := by
      rw [← q1, ← q1, hv]; ring
    have p1 := abs_le.mp (product_near fa (nU l hl) ((hF l hl).trans rq))
    have p2 := abs_le.mp (product_near fb (nV l hl) ((hC l hl).trans rq))
    have t1 := floor_two (Y*2^110) m
    rw [← ht] at t1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at t1
    have t2 : |(Y:ℝ)*2^110/2^m - 2^120*y*2^110/2^m| ≤ 2^52 := by
      have : (Y:ℝ)*2^110/2^m - 2^120*y*2^110/2^m = ((Y:ℝ)/2^120 - y)*(2^230/2^m) := by field_simp
      rw [this, abs_mul, abs_of_pos (show (0:ℝ) < 2^230/2^m by positivity)]
      have yy : y ≤ 1.001*((Y:ℝ)/2^120) := by linarith
      have Ym : (Y:ℝ) ≤ 2*2^m := by
        have : (Y:ℝ) < 2^(m+1) := by exact_mod_cast tY.2
        rw [pow_succ] at this; linarith
      calc |(Y:ℝ)/2^120 - y| * (2^230/2^m) ≤ 1.001*(2*2^m/2^120)/2^60*(2^230/2^m) := by
            refine mul_le_mul_of_nonneg_right (hY.trans ?_) (by positivity)
            gcongr
            refine yy.trans ?_
            gcongr
        _ = 1.001*2^51 := by field_simp
        _ ≤ _ := by norm_num
    have t2 := abs_le.mp t2
    rw [e]; push_cast; rw [zero_add]
    generalize 2^120*y*2^110/2^m = Q at *
    generalize (Y:ℝ)*2^110/2^m = Q' at *
    generalize x*2^120/2^s*(2^54*F l) = A at *
    generalize y*2^120/2^s*(2^54*C l) = B at *
    generalize (a:ℝ)*U l = A' at *
    generalize (b:ℝ)*V l = B' at *
    rw [abs_le]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, t1.1, t1.2, t2.1, t2.2]
  rw [← hv]
  rcases lanes_far rfl hw.one hw.l1 hw.l2 hw.tp lan size hR hb tb.1 tb.2 ok hl near with h | h
  · exact .inl h
  · exact .inr (far_scaled hr m105 rfl h)

end AsIfReal.Sinf
