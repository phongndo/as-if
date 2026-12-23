import AsIfReal.Log10p1Tiny
import AsIfReal.Log2p1Target
import AsIfReal.Log1pWalk
import AsIf.MathCore.Log10p1Walks1
import AsIf.MathCore.Log10p1Walks2

/-! `log10p1f` beyond 1/8: the error of the arithmetic, and the walks. An input with `log10(1 + x)` close to a midpoint of two results is
in the lists. -/

namespace AsIfReal.Log10p1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log AsIfReal.Softsign
open AsIf.Log10 (lg2)
open AsIf.Log10p1 (target sumC margin mainPair lg2DF grain sum_near pair_hi)
open AsIf.Log1p (fineA shiftS gridValue)
open AsIf.Log2p1 (clearAt clearAt_sound inMain hiOf pairOf downWord mainTarget main_split)
open AsIfReal.Log1p (main_range one_plus)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The arithmetic -/

/-- `log10 2` times the polynomial of `log2p1f` is close to `log10 (1 + x)`. -/
theorem target_near {x : W} (hx : inMain x) (big : |logb 2 (1 + real x)| ≤ 150) :
    |log (1 + real x)/log 10*2^448 - ((mainTarget x*lg2/2^100 : ℤ) : ℝ)| ≤ 2^368 := by
  have h := Log2p1.target_near hx
  have r := Log10.lg2_near
  obtain ⟨-, l0, l1⟩ := Log10.lg2_ratio
  have l0 := (Rat.cast_le (K := ℝ)).mpr l0
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  push_cast at l0 l1
  generalize mainTarget x = T at *
  have fl : |((T*lg2/2^100 : ℤ) : ℝ) - T*((lg2 : ℝ)/2^100)| ≤ 1 := by
    have a := Int.emod_add_mul_ediv (T*lg2) (2^100)
    have b := Int.emod_nonneg (T*lg2) (show (2^100 : ℤ) ≠ 0 by positivity)
    have c := Int.emod_lt_of_pos (T*lg2) (show (0:ℤ) < 2^100 by positivity)
    generalize T*lg2 % 2^100 = u at *
    generalize T*lg2/2^100 = v at *
    have a : (u:ℝ) + 2^100*v = T*lg2 := by exact_mod_cast a
    have b : (0:ℝ) ≤ u := by exact_mod_cast b
    have c : (u:ℝ) ≤ 2^100 := by exact_mod_cast c.le
    have e : (v:ℝ) - T*((lg2 : ℝ)/2^100) = -(u/2^100) := by
      rw [← mul_div_assoc, ← a]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_nonneg b, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ c (by positivity)
  generalize ((T*lg2/2^100 : ℤ) : ℝ) = F at *
  generalize (lg2 : ℝ)/2^100 = L at *
  have l2 : log 2 ≠ 0 := by have := Log2.log2_low; intro h; rw [h] at this; norm_num at this
  have v : log (1 + real x)/log 10 = logb 2 (1 + real x)*(log 2/log 10) := by unfold logb; field_simp
  rw [v]
  generalize logb 2 (1 + real x) = A at *
  generalize log 2/log 10 = R at *
  have e : A*R*2^448 - F = A*(R - L)*2^448 + (A*2^448 - T)*L - (F - T*L) := by ring
  have a1 : |A*(R - L)*2^448| ≤ 150*(1/2^96)*2^448 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)]; gcongr
  have a2 : |(A*2^448 - T)*L| ≤ 2^368*(2/5) := by
    rw [abs_mul, abs_of_nonneg l0]; gcongr
  rw [e]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) fl)).trans ?_
  norm_num

/-- The pair before the last addition, on the fields of `1 + x`. -/
theorem pair_fields {x : W} (hx : inMain x) : mainPair x = sumC (((hiOf x).toNat % 2^23 + 2^16)/2^17) ((hiOf x).toNat % 2^23)
    (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127))) (AsIf.Log2.expWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127)) := by
  have sp := main_split hx
  have h1 := sp.lo
  have h2 := sp.hi
  unfold mainPair
  rw [AsIf.Log2p1.log2_main (y := pairOf x) (E := (((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127) (m := (hiOf x).toNat % 2^23)
    (by rw [pair_hi hx]; omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega)]
  rfl

/-- `y.hi` has the exponent `e`, `e+1` or `e+2` when `2^e ≤ 1 + x < 2^(e+2)`. -/
theorem exp_class {x : W} (hx : inMain x) {e : ℤ} (lo : (2:ℝ)^e ≤ 1 + real x) (hi : 1 + real x < 2^(e+2)) :
    e ≤ (((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 ∧
      (((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 ≤ e + 2 := by
  obtain ⟨-, -, k1, k2, vh, dist⟩ := Log2p1.pair_value hx
  obtain ⟨r1, r2, r3⟩ := main_range hx
  have T : (0:ℝ) < 2^149 := by positivity
  rw [one_plus, le_div_iff₀ T] at lo
  rw [one_plus, div_lt_iff₀ T] at hi
  have join (a : ℤ) : (2:ℝ)^a*2^149 = 2^(a+149) := by rw [zpow_add₀ (by norm_num)]; norm_cast
  rw [join] at lo hi
  have e1 : -26 < e := by
    have a : ((2^125 : ℤ) : ℝ) ≤ ((2^149 + val x : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    have b := a.trans_lt hi
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = e + 149 := ⟨(e+149).toNat, by omega⟩
  rw [← hn, zpow_natCast] at lo
  rw [show e + 2 + 149 = ((n+2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast] at hi
  have lo : (2:ℤ)^n ≤ 2^149 + val x := by exact_mod_cast lo
  have hi : 2^149 + val x < (2:ℤ)^(n+2) := by exact_mod_cast hi
  generalize hm : (hiOf x).toNat % 2^23 = m at vh
  generalize (hiOf x).toNat/2^23 = k at *
  have m23 : m < 2^23 := by
    have := Nat.mod_lt (hiOf x).toNat (show 0 < 2^23 by norm_num)
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = 2^(k-2) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have v1 : (2:ℤ)^(k-1) = 2*P := by rw [hP, ← pow_succ']; congr 1; omega
  rw [v1] at vh
  rw [← hP] at dist
  have hm1 : ((2^23 + m : ℕ) : ℤ)*(2*P) ≤ (2^24 - 1)*(2*P) :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by omega)
  have hm2 : (2^23)*(2*P) ≤ ((2^23 + m : ℕ) : ℤ)*(2*P) :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by omega)
  have d := abs_le.mp dist
  constructor
  · by_contra z
    have : (2:ℤ)^(k+23) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2:ℤ)^(k+23) = 2^25*P := by rw [hP, ← pow_add]; congr 1; omega
    omega
  · by_contra z
    have : (2:ℤ)^(n+2) ≤ 2^(k+21) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2:ℤ)^(k+21) = 2^23*P := by rw [hP, ← pow_add]; congr 1; omega
    omega

theorem margin_eq (E : ℤ) : margin E = (3*AsIf.Log10.reach E + 10)*2^400 := by unfold margin AsIf.Log10.gap; omega

/-- **The result of the arithmetic** is `log10 (1 + x)` up to `ε`, which the walks allow for as a natural logarithm. -/
theorem main_real {x : W} (hx : inMain x) (big : |logb 2 (1 + real x)| ≤ 150) : finite (mainPair x).hi ∧ finite (mainPair x).lo ∧
    ∃ ε : ℝ, |dv (mainPair x) - log (1 + real x)/log 10| ≤ ε ∧ 0 ≤ ε ∧ ε ≤ 400/2^48 ∧
      ∀ e : ℤ, (2:ℝ)^e ≤ 1 + real x → 1 + real x < 2^(e+2) → grain e ≤ 2^23 ∧ ε*2.3026 + 400/2^60 ≤ grain e/2^60 := by
  have sp := main_split hx
  have tn := target_near hx big
  have ec := fun e => exp_class (e := e) hx
  have fl := sp.fl
  have hl := sp.small
  have k1 := sp.lo
  have k2 := sp.hi
  rw [pair_fields hx]
  unfold mainTarget at tn
  generalize fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127)) = l at *
  have m23 : (hiOf x).toNat % 2^23 < 2^23 := Nat.mod_lt _ (by norm_num)
  generalize (hiOf x).toNat % 2^23 = m at *
  obtain ⟨E, hE⟩ : ∃ E, E = (((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 := ⟨_, rfl⟩
  rw [← hE] at tn ec ⊢
  have E1 : -126 ≤ E := by omega
  have E2 : E < 128 := by omega
  obtain ⟨fw, vw⟩ := AsIf.Log2.exp_word (e := E) (by omega) (by omega)
  have j65 : (m + 2^16)/2^17 < 65 := by omega
  obtain ⟨fh, fl', near⟩ := sum_near (j := (m+2^16)/2^17) (m := m) j65
    (by unfold AsIf.Log2.cellLo; omega) (by unfold AsIf.Log2.cellHi; omega) fl hl (by omega) E2 fw vw
  refine ⟨fh, fl', ?_⟩
  generalize sumC ((m+2^16)/2^17) m l (AsIf.Log2.expWord E) = s at *
  change |_ - ((target ((m+2^16)/2^17) m (val l) E : ℤ) : ℝ)| ≤ _ at tn
  generalize target ((m+2^16)/2^17) m (val l) E = P at *
  rw [margin_eq] at near
  have r129 : AsIf.Log10.reach E ≤ 129 := by unfold AsIf.Log10.reach; split <;> omega
  have grow (e : ℤ) (h1 : e ≤ E) (h2 : E ≤ e + 2) : AsIf.Log10.reach E*28295 + 94800 ≤ grain e := by
    unfold AsIf.Log10.reach grain; split <;> split <;> omega
  have top (e : ℤ) (h1 : e ≤ E) (h2 : E ≤ e + 2) : grain e ≤ 2^23 := by unfold grain; split <;> omega
  generalize AsIf.Log10.reach E = r at *
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have r129 : (r:ℝ) ≤ 129 := by exact_mod_cast r129
  have near : (((val s.hi + val s.lo)*((2^299 : ℕ) : ℤ) - P).natAbs : ℝ) + 2^368 < (3*r + 10)*2^400 := by exact_mod_cast near
  rw [← abs_int] at near
  refine ⟨(3*r + 10)/2^48, ?_, by positivity, ?_, fun e lo hi => ?_⟩
  · have t := abs_sub_le ((((val s.hi + val s.lo)*((2^299 : ℕ) : ℤ) : ℤ) : ℝ)) (P:ℝ) (log (1 + real x)/log 10*2^448)
    rw [abs_sub_comm (P:ℝ), ← Int.cast_sub] at t
    have e : (((val s.hi + val s.lo)*((2^299 : ℕ) : ℤ) : ℤ) : ℝ) - log (1 + real x)/log 10*2^448 =
        (dv s - log (1 + real x)/log 10)*2^448 := by
      generalize log (1 + real x)/log 10 = L
      unfold dv real; push_cast; ring
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)] at t
    rw [le_div_iff₀ (by positivity)]
    have q : |dv s - log (1 + real x)/log 10| * 2^448 ≤ (3*r + 10)*2^400 := (t.trans (add_le_add le_rfl tn)).trans near.le
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^400 by positivity)
    calc |dv s - log (1 + real x)/log 10| * 2^48*2^400 = |dv s - log (1 + real x)/log 10| * 2^448 := by rw [mul_assoc]; norm_num
      _ ≤ _ := q
  · gcongr; linarith
  · obtain ⟨h1, h2⟩ := ec e lo hi
    refine ⟨top e h1 h2, ?_⟩
    have g : (r:ℝ)*28295 + 94800 ≤ grain e := by exact_mod_cast grow e h1 h2
    rw [div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num; linarith

/-! ### The walks -/

/-- **An entry for every close midpoint.** `Y` is `1 + x`, and `t` the midpoint `(2^24 + 2*t + 1)*2^h*s`. -/
theorem cross {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) (cl : clearAt grain fineA shiftS u = true)
    {s : ℝ} (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (few : u.blocks ≤ 256) {t : ℕ}
    (ht : t < u.blocks*2^15) {Y ε : ℝ} (Y0 : 0 < Y) (near : |log Y - (2^24 + 2*t + 1)*2^h*s| ≤ ε)
    (room0 : ε + 400/2^60 ≤ 2^23/2^60)
    (room : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → grain e ≤ 2^23 ∧ ε + 400/2^60 ≤ grain e/2^60) {V : ℤ}
    (grid : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → ∃ N : ℕ, gridValue N e = V ∧ ∀ a b : ℕ,
      (a:ℝ) < Y*2^(122-e) → Y*2^(122-e) ≤ b → a < N*2^fineA e + shiftS e ∧ N*2^fineA e + shiftS e ≤ b) :
    ∃ N e, (t, N, e) ∈ u.hits ∧ gridValue N e = V := by
  have hb : t/2^15 < 256 := by omega
  have hb' : t/2^15 < u.blocks := by omega
  have hi : t%2^15 < 2^15 := Nat.mod_lt _ (by positivity)
  have tt : t/2^15*2^15 + t%2^15 = t := by omega
  have snd := fun {N : ℕ} => clearAt_sound (N := N) cl hb' (i := t%2^15) (by rw [ok.size]; exact hi)
  have btw := fun {X δ : ℝ} (X0 : 0 < X) => between ok hP hb hi (δ := δ) X0
  obtain ⟨c1, c2, -⟩ := state_near ok hP (t/2^15)
  rw [ok.size, tt] at snd
  have ct : ((t/2^15 : ℕ) : ℝ)*2^15 + ((t%2^15 : ℕ) : ℝ) = t := by
    have := congrArg (Nat.cast (R := ℝ)) tt
    rwa [Nat.cast_add, Nat.cast_mul, cast_two] at this
  rw [ct] at btw
  clear hb hb' hi tt ct ht few
  generalize u.state (t/2^15) = x at *
  obtain ⟨c, e⟩ := x
  dsimp only at *
  have X0 : (0:ℝ) < Y*2^(23-e) := by positivity
  have hX : |log (Y*2^(23-e)) + ((e:ℝ) - 23)*log 2 - (2^24 + 2*t + 1)*2^h*s| ≤ ε := by
    rw [log_mul Y0.ne' (by positivity), log_zpow]
    push_cast
    rwa [show log Y + (23-(e:ℝ))*log 2 + ((e:ℝ)-23)*log 2 = log Y by ring]
  have scale : Y*2^(23-e)*2^99 = Y*2^(122-e) := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  -- The exponent.
  have r := btw X0 hX (g := 2^23) (le_refl _) (by rw [cast_two]; exact room0)
  rw [scale] at r
  have e1 : (2:ℝ)^122 < Y*2^(122-e) := by
    refine lt_of_le_of_lt ?_ r.1
    rw [← Nat.cast_mul]
    refine cast_pow_le (ok.range1.trans (Nat.mul_le_mul ?_ (bottom_le _ _)))
    have := ok.low1
    unfold shrink
    omega
  have e2 : Y*2^(122-e) < 2^124 := by
    refine lt_of_le_of_lt r.2 ?_
    rw [← Nat.cast_add, ← Nat.cast_mul, ← cast_two]
    refine Nat.cast_lt.mpr (lt_of_lt_of_le ?_ ok.range2)
    refine Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt ?_ c2) ?_ (by omega)
    · unfold shrink; omega
    · have := lane_le u.factors (t%2^15)
      unfold gain
      rw [show 2*2^23*top u.factors/2^60 = top u.factors/2^36 by omega]
      omega
  clear r
  have z (a : ℤ) (n : ℕ) (h : a = n) : (2:ℝ)^a = 2^n := by rw [h, zpow_natCast]
  have Q : (0:ℝ) < 2^(122-e) := by positivity
  have y1 : (2:ℝ)^e ≤ Y := by
    refine le_of_mul_le_mul_right ?_ Q
    rw [← zpow_add₀ (by norm_num), z _ 122 (by ring)]; exact e1.le
  have y2 : Y < 2^(e+2) := by
    refine lt_of_mul_lt_mul_right ?_ Q.le
    rw [← zpow_add₀ (by norm_num), z (e + 2 + (122 - e)) 124 (by ring)]; exact e2
  obtain ⟨N, gv, hN⟩ := grid e y1 y2
  obtain ⟨g1, g2⟩ := room e y1 y2
  have r := btw X0 hX g1 g2
  rw [scale, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul] at r
  obtain ⟨a, b⟩ := hN _ _ r.1 r.2
  exact ⟨N, e, snd a b, gv⟩

end AsIfReal.Log10p1
