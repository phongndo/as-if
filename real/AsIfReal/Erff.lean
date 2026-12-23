import AsIfReal.ErfTools
import AsIfReal.Atanpi
import AsIf.MathCore.ErffAll

/-!
**The C function `as_if_erff_cr` rounds the error function correctly for every binary32 input.** `erf` is
defined in `ErfTools.lean`, where `Erf.erfc_eq` relates it to the Gaussian integral.
-/

namespace AsIfReal.Erff
open AsIf AsIf.Erf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf
open AsIf.Arc (lineFrom)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Words -/

/-- A word from its scale and its 24-bit significand. -/
theorem code_real {a : BitVec 32} {g m : ℕ} (g1 : 1 ≤ g) (g2 : g ≤ 149) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (e : a.toNat = (149-g)*2^23 + m) : real a = m/2^g ∧ finite a := by
  have r := (Atan.real_code (a := a) (b := 150-g) (m := m) (by omega) (by omega) (by omega) (by omega)).2
  refine ⟨?_, by unfold finite; rw [F_sign, F_inf]; omega⟩
  rw [r, show (2:ℝ)^150 = 2^(150-g)*2^g by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The scale and the significand of a word. -/
theorem code_parts {a : BitVec 32} (lo : 2^23 ≤ a.toNat) (hi : a.toNat < 129*2^23) : ∃ g m, 22 ≤ g ∧ g ≤ 149 ∧
    2^23 ≤ m ∧ m < 2^24 ∧ a.toNat = (149-g)*2^23 + m ∧ g = 150 - a.toNat/2^23 ∧ m = 2^23 + a.toNat%2^23 :=
  ⟨150 - a.toNat/2^23, 2^23 + a.toNat%2^23, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩

theorem wordOf_eq {a : BitVec 32} {g m : ℕ} (e : a.toNat = (149-g)*2^23 + m) : AsIf.Erf.wordOf g m = a := by
  apply BitVec.eq_of_toNat_eq
  unfold AsIf.Erf.wordOf
  rw [BitVec.toNat_ofNat, ← e, Nat.mod_eq_of_lt a.isLt]

/-- The last addition rounds a positive pair to the nearest word. -/
theorem sum_nearest {r : DF} (h : finite r.hi) (l : finite r.lo) (pos : 0 < dv r) :
    Nearest (dv r) (fadd r.hi r.lo) := by
  rcases nearest_sum h l (show real r.hi + real r.lo ≠ 0 from pos.ne') with n | n
  · exact n.2
  · exact absurd n.1 (not_lt.mpr pos.le)

/-! ### The exact value -/

theorem exact_near {g m : ℕ} (h : m ≤ 2^(g+2)) :
    |erf ((m:ℝ)/2^g) - ((m*eval (lineFrom (2*(g+2)) 89 erfList) ((m*m : ℕ) : ℤ) : ℤ) : ℝ)/2^(exactT g)| ≤
      (((m*2^(exactT g-g-96) : ℕ) : ℤ) : ℝ)/2^(exactT g) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (m:ℝ)/2^(g+2) := ⟨_, rfl⟩
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by positivity)]; exact_mod_cast h
  have s := erf_series (v := v) (by rw [hv]; positivity) v1
  have e1 : 4*v = (m:ℝ)/2^g := by rw [hv, pow_add]; field_simp; ring
  have e2 : (eval (lineFrom (2*(g+2)) 89 erfList) ((m*m : ℕ) : ℤ) : ℝ) = 2^(2*(g+2)*89)*ev erfList (v^2) := by
    rw [← ev_int, ev_line _ _ _ _ (by rw [erfList, series_length])]
    congr 2
    rw [hv, pow_mul]; push_cast; field_simp; rw [← pow_mul, ← pow_mul, mul_comm (g+2) 2]
  have t : (2:ℝ)^(exactT g) = 2^128*2^(g+2)*2^(2*(g+2)*89) := by
    rw [← pow_add, ← pow_add]; congr 1; unfold exactT; omega
  have t' : (2:ℝ)^(exactT g) = 2^(exactT g-g-96)*(2^(g+2)*2^94) := by
    rw [← pow_add, ← pow_add]; congr 1; unfold exactT; omega
  have a : ((m*eval (lineFrom (2*(g+2)) 89 erfList) ((m*m : ℕ) : ℤ) : ℤ) : ℝ)/2^(exactT g) =
      v*ev erfList (v^2)/2^128 := by
    rw [Int.cast_mul, e2, t, hv]; push_cast; field_simp
  have b : (((m*2^(exactT g-g-96) : ℕ) : ℤ) : ℝ)/2^(exactT g) = v/2^94 := by
    rw [t', hv]; push_cast; field_simp
  rw [a, b, ← e1]
  exact s

theorem exact_nearest {g m : ℕ} {y : BitVec 32} (h : exactOk g m y = true) (le : m ≤ 2^(g+2)) :
    Nearest (erf ((m:ℝ)/2^g)) y := by
  simp only [exactOk, exactI, forceNat_eq, Arc.evalI_eq, forceInt_eq] at h
  exact inside_nearest h (exact_near le)

/-- An entry of the table. -/
theorem table_nearest {l : List (BitVec 32)} (hl : l ∈ ASIF_HARD_ERF) :
    Nearest (erf (real (at1 l 0#32))) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ hl
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at t
  obtain ⟨⟨g1, g2⟩, t⟩ := t
  obtain ⟨g, m, -, h2, m1, m2, e, hg, hm⟩ := code_parts (a := at1 l 0#32) (by omega) (by omega)
  rw [← hg] at g1 g2 t
  rw [← hm] at t
  rw [(code_real (by omega) h2 m1 m2 e).1]
  refine exact_nearest t (le_trans m2.le ?_)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ### Below 1/2 -/

/-- The polynomial for small arguments moves little with its argument. -/
theorem head_sum {a : BitVec 32} (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/2*(1-1/2^24)) :
    finite (headSum a).hi ∧ finite (headSum a).lo ∧
      |dv (headSum a) - real a*Erf.poly headT (real a^2)| ≤ real a*(29446/2^60) := by
  obtain ⟨x, hx⟩ : ∃ x, x = real a := ⟨_, rfl⟩
  rw [← hx] at x0 x1 ⊢
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have sq : x*x ≤ (1/2*(1-1/2^24))^2 := by rw [← pow_two]; gcongr
  have sq0 : 0 ≤ x*x := by positivity
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fa fa (by rw [← hx, abs_of_nonneg sq0]; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 2^99 by norm_num])
  rw [← hx, abs_of_nonneg sq0] at p1 p2
  rw [← hx] at s
  have q : Fit (1/4) (asif_df_2prod a a) := by
    have n := abs_near p1
    rw [abs_of_nonneg sq0] at n
    refine ⟨f1, f2, by norm_num at *; linarith, by norm_num at *; linarith⟩
  unfold headSum
  generalize asif_df_2prod a a = w at *
  have H := horner_near (f := fun p => asif_df_mul p w) (x := x^2) (Q := 1/4) (m := pairErr) (l := headT)
    (by rw [abs_of_nonneg (by positivity), pow_two]; push_cast; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 1/4*(1+1/2^20) by norm_num])
    (fun {r A} F l u => by
      push_cast at l u ⊢
      obtain ⟨G, e⟩ := mul_fit F q l u
      refine ⟨G, ?_⟩
      have A0 : 0 ≤ A := by linarith [show (0:ℝ) < 1/2^60 by positivity]
      have d : |dv r| ≤ 2*A := by
        have := abs_add_le (real r.hi) (real r.lo)
        have h1 := F.big
        have h2 := F.small
        change |real r.hi + real r.lo| ≤ _
        norm_num at *; linarith
      have t := abs_add_le (dv (asif_df_mul r w) - dv r*dv w) (dv r*(dv w - x*x))
      rw [show dv (asif_df_mul r w) - dv r*dv w + dv r*(dv w - x*x) = dv (asif_df_mul r w) - dv r*x^2 by ring] at t
      have k := mul_le_abs d s
      unfold pairErr
      push_cast
      norm_num [-abs_mul] at *; linarith) (by unfold headT; decide) head_reach.1
  obtain ⟨F, e⟩ := H
  obtain ⟨-, r1, r2, r3⟩ := head_reach
  have r1 : ((reach (1/4) pairErr headT).2.1 : ℝ) ≤ 123/100 := ((Rat.cast_le (K := ℝ)).mpr r1).trans_eq (by norm_num)
  have r2 : (1:ℝ) ≤ ((reach (1/4) pairErr headT).2.1 : ℝ) := by exact_mod_cast r2
  have r3 : ((reach (1/4) pairErr headT).2.2 : ℝ) ≤ 19291/2^60 := ((Rat.cast_le (K := ℝ)).mpr r3).trans_eq (by norm_num)
  generalize ((reach (1/4) pairErr headT).2.1 : ℝ) = A at *
  generalize ((reach (1/4) pairErr headT).2.2 : ℝ) = E at *
  generalize horner (fun p => asif_df_mul p w) headT = h at *
  generalize Erf.poly headT (x^2) = P at *
  have Ax : A*x ≤ 123/100*x := by gcongr
  have xA : x ≤ A*x := le_mul_of_one_le_left xp.le r2
  obtain ⟨G, g⟩ := mulf_fit (q := a) F fa (show |real a| ≤ x by rw [← hx, abs_of_pos xp])
    (by linarith [show (1:ℝ)/2^60 ≤ 1/2^26 by norm_num]) (by linarith [show (123:ℝ)/100*1 ≤ 2^60 by norm_num])
  refine ⟨G.hi, G.lo, ?_⟩
  rw [← hx] at g
  have t := abs_add_le (dv (asif_df_mul_f h a) - dv h*x) ((dv h - P)*x)
  rw [show dv (asif_df_mul_f h a) - dv h*x + (dv h - P)*x = dv (asif_df_mul_f h a) - x*P by ring] at t
  have k : |(dv h - P)*x| ≤ 19291/2^60*x := by
    rw [abs_mul, abs_of_pos xp]; exact mul_le_mul_of_nonneg_right (e.trans r3) xp.le
  norm_num [-abs_mul] at *; linarith

/-- The line of a piece below 1/2. -/
theorem head_line (g m : ℕ) : ev (lineFrom g 21 (odd (ints headT))) (((m:ℤ)-0 : ℤ) : ℝ)/2^(149+21*g) =
    (m:ℝ)/2^g*Erf.poly headT (((m:ℝ)/2^g)^2) := by
  rw [ev_line _ _ _ _ (by rw [odd_length, ints_length]; decide), ev_odd, ev_ints, pow_add, mul_comm 21 g]
  push_cast
  rw [_root_.sub_zero]
  field_simp

theorem head_nearest {a : BitVec 32} (lo : 0x33000000 ≤ a.toNat) (hi : a.toNat < 0x3f000000) (tab : a ∉ AsIf.Erf.hardWords) :
    Nearest (erf (real a)) (fadd (headSum a).hi (headSum a).lo) := by
  obtain ⟨g, m, g1, g2, m1, m2, e, hg, hm⟩ := code_parts (a := a) (by omega) (by omega)
  obtain ⟨r, fa⟩ := code_real (by omega) g2 m1 m2 e
  have mem : 150-g ∈ [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
      120, 121, 122, 123, 124, 125] := by
    have : 102 ≤ 150-g ∧ 150-g ≤ 125 := by omega
    generalize 150-g = b at this
    obtain ⟨h1, h2⟩ := this
    interval_cases b <;> decide
  have C := head_clears _ mem
  have R := head_runs _ mem
  have m1R : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2R : (m:ℝ) ≤ 2^24-1 := by
    have : (m:ℝ) + 1 ≤ 2^24 := by exact_mod_cast m2
    linarith
  have g26 : g ≤ 48 := by omega
  have g25 : 25 ≤ g := by omega
  have x0 : 1/2^26 ≤ real a := by
    rw [r]
    calc (1:ℝ)/2^26 ≤ (2:ℝ)^23/2^48 := by norm_num
      _ ≤ (m:ℝ)/2^g := by gcongr; norm_num
  have x1 : real a ≤ 1/2*(1-1/2^24) := by
    rw [r]
    calc (m:ℝ)/2^g ≤ (2^24-1)/2^25 := by gcongr; norm_num
      _ = _ := by norm_num
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  obtain ⟨f1, f2, near⟩ := head_sum fa x0 x1
  simp only [headClear, forceNat_eq, Cell.forceInts_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at C
  rw [show 150-(150-g) = g by omega] at C
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := C u hu
  by_cases skip : m ∈ u.band.skip
  · unfold headRuns at R
    have p := List.all_eq_true.mp (List.all_eq_true.mp R u hu) m skip
    rw [show 150-(150-g) = g by omega, forceWord_eq, wordOf_eq e, headF_eq,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    rw [r]
    exact exact_nearest (p.resolve_left tab) (le_trans m2.le (Nat.pow_le_pow_right (by decide) (by omega)))
  -- The sweep.
  have P : (0:ℝ) < 2^g := by positivity
  have at' (k : ℕ) (k1 : k < u.band.lo+u.band.n) (k2 : u.band.lo+u.band.n ≤ 2^24) :
      |ev (lineFrom g 21 (odd (ints headT))) (((k:ℤ)-0 : ℤ) : ℝ)/2^(149+21*g) - erf ((k:ℝ)/2^g)| ≤
        ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(1189/2^60) := by
    rw [head_line]
    have k3 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
    have k4 : (k:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast k1.le
    have h := head_near head_ok (x := (k:ℝ)/2^g) (by positivity) (by
      calc (k:ℝ)/2^g ≤ 2^24/2^25 := by gcongr; norm_num
        _ = _ := by norm_num)
    refine h.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
    unfold headGap; norm_num
  have top : u.band.lo+u.band.n ≤ 2^24 := by
    have all : ∀ k ∈ [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
      120, 121, 122, 123, 124, 125], ((headPieces k).all fun u => Nat.ble (u.band.lo+u.band.n) (2^24)) = true := by decide +kernel
    exact Nat.ble_eq.mp (List.all_eq_true.mp (all _ mem) u hu)
  have mle : (m:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast uh.le
  have hn := at' m uh top
  rw [head_line, ← r] at hn
  have hV : |dv (headSum a) - erf ((m:ℝ)/2^g)| ≤ ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(30635/2^60) := by
    have t := abs_add_le (dv (headSum a) - real a*Erf.poly headT (real a^2)) (real a*Erf.poly headT (real a^2) - erf (real a))
    rw [show dv (headSum a) - real a*Erf.poly headT (real a^2) + (real a*Erf.poly headT (real a^2) - erf (real a)) =
      dv (headSum a) - erf (real a) by ring] at t
    have k : real a*(29446/2^60) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(29446/2^60) := by
      rw [r]; gcongr
    rw [← r]
    have s : ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(30635/2^60) = ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(29446/2^60) +
      ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(1189/2^60) := by ring
    linarith
  have posV : 0 < dv (headSum a) := by
    -- The polynomial is at least as large as its argument.
    have E := erf_pos xp
    have low : real a*(1/2) ≤ erf (real a) := head_low xp.le (x1.trans (by norm_num))
    have k := abs_le.mp near
    have k' := abs_le.mp (head_near head_ok xp.le (x1.trans (by norm_num)))
    have c : real a*((headGap + 2^38)/2^130) ≤ real a*(1/16) := by refine mul_le_mul_of_nonneg_left ?_ xp.le; unfold headGap; norm_num
    have c' : real a*(29446/2^60) ≤ real a*(1/16) := mul_le_mul_of_nonneg_left (by norm_num) xp.le
    linarith [k.1, k'.1]
  have N := sum_nearest f1 f2 posV
  rw [r]
  have g' := ug
  have need : ((headNeed*(u.band.lo+u.band.n) : ℕ) : ℝ)/2^(60+u.g) =
      ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(1189/2^60) + ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(30635/2^60) + 
        ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(1/2^60) := by
    rw [ug, pow_add]; unfold headNeed; push_cast; field_simp; ring
  have mono {i j : ℕ} (h : i ≤ j) : erf ((i:ℝ)/2^g) ≤ erf ((j:ℝ)/2^g) := by
    apply erf_strictMono.monotone
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have N : Nearest ((2:ℝ)^(0:ℤ)*dv (headSum a)) (fadd (headSum a).hi (headSum a).lo) := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*erf ((m:ℝ)/2^g)) (fadd (headSum a).hi (headSum a).lo) by simpa using h
  exact piece_nearest ok (f := fun k => erf ((k:ℝ)/2^g)) (e2 := ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(30635/2^60)) (fun k _ k2 => at' k k2 top)
    (by rw [need]; have : (0:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g*(1/2^60) := by positivity
        linarith) ul uh skip (.inl ⟨mono ul, mono (by unfold Band.last; omega)⟩) hV N

/-! ### From 1/2 on -/

theorem seg_line {s g m : ℕ} (hs : s ≤ 6) (g2 : 2 ≤ g) :
    ev (lineFrom g 11 (ints (segT s))) (((m:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^(149+11*g) =
      Erf.poly (segT s) ((m:ℝ)/2^g - (2*s+3)/4) := by
  rw [ev_line _ _ _ _ (by rw [ints_length, seg_length s hs]), ev_ints, pow_add, mul_comm 11 g]
  have e : (((m:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^g = (m:ℝ)/2^g - (2*s+3)/4 := by
    rw [show (2:ℝ)^g = 2^(g-2)*4 by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega]
    push_cast; field_simp
  rw [e]
  field_simp

/-- The arithmetic of a segment. -/
theorem seg_sum {a : BitVec 32} {s : ℕ} (hs : s ≤ 6) (fa : finite a) (lo : ((s:ℤ)+1)*2^148 ≤ val a)
    (hi : val a < ((s:ℤ)+2)*2^148) : finite (segSum (segNo a) a).hi ∧ finite (segSum (segNo a) a).lo ∧
      |dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4)| ≤ (segErr.getD s 0 : ℕ)/2^60 := by
  obtain ⟨n, fu, vu⟩ := seg_spec hs fa lo hi
  rw [n]
  unfold segSum
  rw [row_eq hs]
  generalize fsub a (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)) = u at *
  have ru : real u = real a - (2*s+3)/4 := by
    unfold real; rw [vu]; push_cast; rw [show (2:ℝ)^149 = 2^147*4 by norm_num]; field_simp; ring
  have small : |real u| ≤ 1/4 := by
    have b : |val u| ≤ 2^147 := by rw [abs_le]; constructor <;> omega
    have b : |(val u : ℝ)| ≤ 2^147 := by exact_mod_cast b
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    refine b.trans (le_of_eq (by norm_num))
  rw [← ru]
  obtain ⟨r1, r2⟩ := seg_reach s hs
  have r2 : ((reach (1/4) wordErr (segT s)).2.2 : ℝ) ≤ (segErr.getD s 0 : ℕ)/2^60 :=
    ((Rat.cast_le (K := ℝ)).mpr r2).trans_eq (by norm_num)
  have H := horner_near (f := fun p => asif_df_mul_f p u) (x := real u) (Q := 1/4) (m := wordErr) (l := segT s)
    (by push_cast; linarith) (fun {r A} F l u' => by
      push_cast at l u' ⊢
      have := mulf_fit F fu small l u'
      unfold wordErr; push_cast; exact this)
    (by intro z; have := seg_length s hs; rw [z] at this; simp at this) r1
  exact ⟨H.1.hi, H.1.lo, H.2.trans r2⟩

/-- The errors of the approximation in units of `2^-60`. -/
def segGap' : List ℕ := [5058, 2476, 3089, 1533, 291, 461, 81]

theorem seg_room : ∀ s ≤ 6, segGap.getD s 0 + 2^36 ≤ segGap'.getD s 0*2^68 ∧
    2*segGap'.getD s 0 + segErr.getD s 0 ≤ segNeed s ∧ segGap'.getD s 0 + segErr.getD s 0 ≤ 2^20 := by decide +kernel

/-- The place of a segment. -/
theorem seg_place : ∀ s ≤ 6, 22 ≤ segScale s ∧ segScale s ≤ 24 ∧ 2^23 ≤ segFirst s ∧ segEnd s ≤ 2^24 ∧
    segFirst s = (s+1)*2^(segScale s-1) ∧ segEnd s ≤ (s+2)*2^(segScale s-1) ∧
    ((segPieces s).all fun u => Nat.ble (u.band.lo+u.band.n) (segEnd s) && Nat.ble (segFirst s) u.band.lo) = true := by
  decide +kernel

theorem pow_half {g : ℕ} (h : 1 ≤ g) : (2:ℝ)^g = 2^(g-1)*2 := by rw [← pow_succ]; congr 1; omega
theorem pow_split {g : ℕ} (h : g ≤ 149) : (2:ℝ)^149 = 2^g*2^(149-g) := by rw [← pow_add]; congr 1; omega
theorem pow_part {g : ℕ} (h : 1 ≤ g) (h' : g ≤ 149) : (2:ℤ)^(g-1)*2^(149-g) = 2^148 := by rw [← pow_add]; congr 1; omega

theorem seg_nearest {a : BitVec 32} {s m : ℕ} (hs : s ≤ 6) (lo : segFirst s ≤ m) (hi : m < segEnd s)
    (e : a.toNat = (149-segScale s)*2^23 + m) (tab : a ∉ AsIf.Erf.hardWords) :
    Nearest (erf (real a)) (fadd (segSum (segNo a) a).hi (segSum (segNo a) a).lo) := by
  obtain ⟨g1, g2, m1, m2, first, last, inner⟩ := seg_place s hs
  obtain ⟨G, near⟩ := seg_reach s hs
  have C := seg_clears s (by interval_cases s <;> decide)
  have R := seg_runs s (by interval_cases s <;> decide)
  obtain ⟨w1, w2, w3⟩ := seg_room s hs
  have fit := seg_ok s hs
  have len := seg_length s hs
  simp only [segClear, forceNat_eq, Cell.forceInts_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at C
  obtain ⟨cover, C⟩ := C
  unfold segRuns at R
  rw [first] at m1 cover lo
  rw [first] at inner
  generalize segScale s = g at *
  generalize segEnd s = top at *
  obtain ⟨r, fa⟩ := code_real (a := a) (m := m) (by omega) (by omega) (by omega) (by omega) e
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover lo hi
  obtain ⟨ug, ok⟩ := C u hu
  have inn := List.all_eq_true.mp inner u hu
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at inn
  have P : (0:ℝ) < 2^g := by positivity
  have low1 : 1 ≤ g := le_trans (by decide) g1
  have up1 : g ≤ 149 := le_trans g2 (by decide)
  have two := pow_half low1
  have place (k : ℕ) (k1 : (s+1)*2^(g-1) ≤ k) (k2 : k ≤ (s+2)*2^(g-1)) :
      ((s:ℝ)+1)/2 ≤ (k:ℝ)/2^g ∧ (k:ℝ)/2^g ≤ ((s:ℝ)+2)/2 := by
    have k1 : ((s:ℝ)+1)*2^(g-1) ≤ k := by exact_mod_cast k1
    have k2 : (k:ℝ) ≤ ((s:ℝ)+2)*2^(g-1) := by exact_mod_cast k2
    rw [two, div_le_div_iff₀ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> linarith
  have v : val a = m*2^(149-g) := by
    have q : (val a : ℝ) = m*2^(149-g) := by
      have : real a*2^149 = val a := by unfold real; field_simp
      rw [← this, r, pow_split up1]
      field_simp
    exact_mod_cast q
  have v1 : ((s:ℤ)+1)*2^148 ≤ val a := by
    rw [v]
    have := Int.mul_le_mul_of_nonneg_right (show (((s+1)*2^(g-1) : ℕ) : ℤ) ≤ m by exact_mod_cast lo)
      (show (0:ℤ) ≤ 2^(149-g) by positivity)
    refine le_trans (le_of_eq ?_) this
    push_cast
    rw [mul_assoc, pow_part low1 up1]; norm_num
  have v2 : val a < ((s:ℤ)+2)*2^148 := by
    rw [v]
    have := Int.mul_lt_mul_of_pos_right (show (m:ℤ) < (((s+2)*2^(g-1) : ℕ) : ℤ) by exact_mod_cast lt_of_lt_of_le hi last)
      (show (0:ℤ) < 2^(149-g) by positivity)
    refine lt_of_lt_of_le this (le_of_eq ?_)
    push_cast
    rw [mul_assoc, pow_part low1 up1]; norm_num
  by_cases skip : m ∈ u.band.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp R u hu) m skip
    rw [forceWord_eq, wordOf_eq e, segF_eq hs,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    rw [r, (seg_spec hs fa v1 v2).1]
    exact exact_nearest (p.resolve_left tab) (le_trans (show m ≤ 2^24 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  -- The sweep.
  obtain ⟨f1, f2, sum⟩ := seg_sum hs fa v1 v2
  have w1 : ((segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have at' (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :
      |ev (lineFrom g 11 (ints (segT s))) (((k:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^(149+11*g) - erf ((k:ℝ)/2^g)| ≤
        (segGap'.getD s 0 : ℕ)/2^60 := by
    obtain ⟨p1, p2⟩ := place k (by omega) (by omega)
    rw [seg_line hs (by omega)]
    have h := seg_near fit hs len (u := (k:ℝ)/2^g - (2*s+3)/4) (by rw [abs_le]; constructor <;> linarith)
    rw [show ((2*s+3)/4 + ((k:ℝ)/2^g - (2*s+3)/4) : ℝ) = (k:ℝ)/2^g by ring] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have here := at' m ul uh
  rw [seg_line hs (by omega), ← r] at here
  have hV : |dv (segSum (segNo a) a) - erf ((m:ℝ)/2^g)| ≤ ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ)/2^60 := by
    rw [← r, add_div]
    have t := abs_add_le (dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4))
      (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a))
    rw [show dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4) +
      (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a)) = dv (segSum (segNo a) a) - erf (real a) by ring] at t
    linarith
  have mono {i j : ℕ} (h : i ≤ j) : erf ((i:ℝ)/2^g) ≤ erf ((j:ℝ)/2^g) := by
    apply erf_strictMono.monotone
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have w3 : ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ) ≤ 2^20 := by exact_mod_cast w3
  have posV : 0 < dv (segSum (segNo a) a) := by
    have h := head_low (x := 1/2) (by norm_num) le_rfl
    have x1 : 1/2 ≤ (m:ℝ)/2^g := by
      have := (place m lo (by omega)).1
      have : (0:ℝ) ≤ s := Nat.cast_nonneg s
      linarith
    have h' := erf_strictMono.monotone x1
    have k : ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ)/2^60 ≤ 2^20/2^60 := by gcongr
    have := (abs_le.mp hV).1
    norm_num at *; linarith
  have N := sum_nearest f1 f2 posV
  rw [r]
  have w2 : (2*(segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ) ≤ (segNeed s : ℕ) := by exact_mod_cast w2
  have N : Nearest ((2:ℝ)^(0:ℤ)*dv (segSum (segNo a) a)) (fadd (segSum (segNo a) a).hi (segSum (segNo a) a).lo) := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*erf ((m:ℝ)/2^g)) (fadd (segSum (segNo a) a).hi (segSum (segNo a) a).lo) by simpa using h
  refine piece_nearest ok (f := fun k => erf ((k:ℝ)/2^g)) (e1 := (segGap'.getD s 0 : ℕ)/2^60)
    (e2 := ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ)/2^60) at' ?_ ul uh skip
    (.inl ⟨mono ul, mono (by unfold Band.last; omega)⟩) hV N
  rw [ug, ← add_div, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ P.ne']
  gcongr
  linarith

/-! ### Tiny arguments -/

/-- The stored `2/√π`. -/
def stored : DF := DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32)

theorem stored_near : Ok stored ∧ 1.128 ≤ real stored.hi ∧ real stored.hi ≤ 1.1284 ∧ |dv stored - 2/√π| ≤ 1/2^50 := by
  have v : val stored.hi = 9465531*2^126 := by decide +kernel
  have r : real stored.hi = 9465531/2^23 := by
    unfold real; rw [v]; push_cast; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_, ?_, ?_⟩
  · unfold real; exact natAbs_real (by decide +kernel)
  · rw [r]; norm_num
  · rw [r]; norm_num
  · have n : ((val stored.hi + val stored.lo) - (kappa:ℤ)*2^51).natAbs ≤ 3*2^97 := by decide +kernel
    have n : |((val stored.hi + val stored.lo : ℤ) : ℝ) - kappa*2^51| ≤ 3*2^97 := by
      have : |(val stored.hi + val stored.lo) - (kappa:ℤ)*2^51| ≤ 3*2^97 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast n
      exact_mod_cast this
    have k := kappa_near
    have e : dv stored - 2/√π = (((val stored.hi + val stored.lo : ℤ) : ℝ) - kappa*2^51)/2^149 - (2/√π - kappa/2^98) := by
      unfold dv real; push_cast; rw [show (2:ℝ)^149 = 2^98*2^51 by norm_num]; field_simp; ring
    rw [e]
    have t := abs_sub ((((val stored.hi + val stored.lo : ℤ) : ℝ) - kappa*2^51)/2^149) (2/√π - kappa/2^98)
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)] at t
    have : |((val stored.hi + val stored.lo : ℤ) : ℝ) - kappa*2^51|/2^149 ≤ 3*2^97/2^149 := by gcongr
    norm_num at *; linarith

/-- The unrounded product, for a significand `M/2^23` between 1 and 2. -/
theorem tiny_product {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) : Exp.Pair (tinyProd M).hi (tinyProd M).lo ∧
    |dv (tinyProd M) - 2/√π*(M/2^23)| ≤ 20800/2^60 := by
  obtain ⟨fq, vq⟩ := AsIf.Sincos.val_one (x := BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) (M := M)
    (by rw [BitVec.toNat_ofNat]; omega) m1 m2
  change Exp.Pair (asif_df_mul_f stored _).hi (asif_df_mul_f stored _).lo ∧ |dv (asif_df_mul_f stored _) - _| ≤ _
  generalize BitVec.ofNat 32 (0x3f800000 + (M - 2^23)) = q at *
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have rq : real q = M/2^23 := by
    unfold real
    rw [vq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    field_simp
  have q1 : 1 ≤ real q := by rw [rq, le_div_iff₀ (by positivity)]; linarith
  have q2 : real q ≤ 2 := by rw [rq, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ok, h1, h2, h3⟩ := stored_near
  generalize stored = c at *
  have m : |real c.hi*real q| = real c.hi*real q := abs_of_pos (by positivity)
  have b1 : 1.128*1 ≤ real c.hi*real q := by gcongr
  have b2 : real c.hi*real q ≤ 1.1284*2 := by gcongr
  obtain ⟨⟨x, pair⟩, d1, d2⟩ := mulf_real ok fq (by rw [m]; linarith) (by rw [m]; linarith)
  rw [m] at d1 d2
  generalize asif_df_mul_f c q = P at *
  have H : 0 < real P.hi := by linarith [(abs_le.mp d1).1]
  have H0 : 0 < val P.hi := by
    unfold real at H
    have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at H; exact H) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
    exact_mod_cast this
  have sm := pair.small
  have ss := pair.sum
  refine ⟨⟨pair.hi, pair.lo, Atanpi.normal_of_pair pair (by omega) H0⟩, ?_⟩
  rw [← rq]
  have t := abs_add_le (dv P - dv c*real q) ((dv c - 2/√π)*real q)
  rw [show dv P - dv c*real q + (dv c - 2/√π)*real q = dv P - 2/√π*real q by ring, abs_mul (dv c - 2/√π),
    abs_of_pos (show 0 < real q by linarith)] at t
  have k : |dv c - 2/√π| * real q ≤ 1/2^50*2 := by gcongr
  norm_num [-abs_mul] at *; linarith

theorem side_half {V w m : ℝ} {z : ℤ} (h : SameSide V w m z) : SameSide (V/2) (w/2) (m/2) z := by
  unfold SameSide at *
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, ⟨c, b⟩ | ⟨c, b⟩⟩
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by rw [a], .inl ⟨c, by linarith⟩⟩)
  · exact .inr (.inr ⟨by rw [a], .inr ⟨c, by linarith⟩⟩)

/-- **The tiny branch** rounds `2/√π*x`, and a value `Y` that is close enough to it lies on the same side of every midpoint. -/
theorem tiny_nearest_of {a : BitVec 32} (n0 : 0 < a.toNat) (h : a.toNat < 0x33000000) {Y : ℝ}
    (hY : |Y - 2/√π*real a| ≤ 25*real a/2^56) : Nearest Y (tinyOf a) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec n0 h
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [Atan.real_of_code (by omega), div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have e : tinyOf a = asif_mc_scale_df_pow2 (tinyProd M) (AsIf.Sincos.splitOf a).2 := by
    unfold tinyOf tinyProd
    rw [← q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  obtain ⟨pair, near⟩ := tiny_product m1 m2
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  obtain ⟨X, hX⟩ : ∃ X, X = (M:ℝ)/2^23 := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have X2 : X ≤ 2 := by rw [hX, div_le_iff₀ (by positivity)]; linarith
  have xX : real a = X/2^K := by rw [r, hX, pow_add]; field_simp
  -- The exact value, scaled.
  obtain ⟨w, hw⟩ : ∃ w, w = Y*2^K := ⟨_, rfl⟩
  have F2 : Y = (2:ℝ)^(-(K:ℤ))*w := by rw [hw, zpow_neg, zpow_natCast]; field_simp
  have c1 := factor_ge
  have c2 := factor_le
  have series : |w - 2/√π*X| ≤ 50/2^56 := by
    have e : w - 2/√π*X = (Y - 2/√π*real a)*2^K := by rw [hw, xX]; field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^K by positivity)]
    calc |Y - 2/√π*real a| * 2^K ≤ 25*real a/2^56*2^K := by gcongr
      _ = 25*X/2^56 := by rw [xX]; field_simp
      _ ≤ 25*2/2^56 := by gcongr
      _ = _ := by norm_num
  have kap := kappa_near
  have rateR : ((rate*M : ℕ) : ℝ)/2^161 = kappa/2^98*X := by
    unfold rate; push_cast; rw [hX, show (2:ℝ)^161 = 2^98*2^23*2^40 by norm_num]; field_simp; norm_num
  have kX : |2/√π*X - kappa/2^98*X| ≤ 1/2^96 := by
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < X by linarith)]
    calc |2/√π - kappa/2^98| * X ≤ 1/2^97*2 := by gcongr
      _ = _ := by norm_num
  rw [← hX] at near
  -- The integers of the check.
  have VI : dv (tinyProd M) = (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ)/2^161 := by
    unfold dv real; push_cast; rw [show (2:ℝ)^161 = 2^149*2^12 by norm_num]; field_simp; ring
  have side := fun {s : ℕ} (hs : s < 160) {z : ℤ} (hz : z % 2 = 1) => tiny_side m1 m2 (by
    have t := abs_add_le (dv (tinyProd M) - 2/√π*X) (2/√π*X - kappa/2^98*X)
    rw [show dv (tinyProd M) - 2/√π*X + (2/√π*X - kappa/2^98*X) = dv (tinyProd M) - kappa/2^98*X by ring] at t
    have u := (t.trans (add_le_add near kX)).trans (show (20800:ℝ)/2^60 + 1/2^96 ≤ 20902*2^101/2^161 by norm_num)
    rw [← rateR, VI, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^161 by positivity),
      div_le_div_iff_of_pos_right (by positivity)] at u
    have u : |(val (tinyProd M).hi + val (tinyProd M).lo)*2^12 - ((rate*M : ℕ) : ℤ)| ≤ 20902*2^101 := by exact_mod_cast u
    rw [Int.abs_eq_natAbs] at u
    exact_mod_cast u) hs hz
  have n1 := abs_le.mp near
  have n2 := abs_le.mp series
  have n3 := abs_le.mp kX
  have b1 : 1.12*1 ≤ 2/√π*X := by gcongr
  have b2 : 2/√π*X ≤ 1.15*2 := by gcongr
  have sumV : realPair (tinyProd M) = dv (tinyProd M) := rfl
  have V1 : (1.1:ℝ) ≤ dv (tinyProd M) := by norm_num at *; linarith
  have V2 : dv (tinyProd M) ≤ 2.4 := by norm_num at *; linarith
  have N := nearest_scaled (h := (tinyProd M).hi) (l := (tinyProd M).lo) (k := (AsIf.Sincos.splitOf a).2) pair
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
        have : dv (tinyProd M)*2^149 = ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; norm_num at *; linarith
      exact_mod_cast this)
    (by
      have : ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        have : dv (tinyProd M)*2^149 = ((val (tinyProd M).hi + val (tinyProd M).lo : ℤ) : ℝ) := by
          unfold dv real; push_cast; field_simp
        rw [← this]; push_cast; norm_num at *; linarith
      exact_mod_cast this) (by rw [k]; omega) (by rw [k]; omega)
  rw [k] at N
  change Nearest (dv (tinyProd M)*(2:ℝ)^(-(K:ℤ))) (asif_mc_scale_df_pow2 (tinyProd M) _) at N
  -- Both sides of every midpoint.
  have both (H : ℤ) (h : ℕ) (hH : (H:ℝ) = 2^161/2^h) {s : ℕ} {z : ℤ}
      (t : TinySide ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12) (rate*M : ℕ) H s z) :
      SameSide (dv (tinyProd M)) w (z*2^s/2^h) z := by
    have scale (c : ℤ) : (z:ℝ)*2^s/2^h = ((z*2^s*H : ℤ) : ℝ)/2^161 := by
      push_cast; rw [hH]; field_simp
    have P0 : (0:ℝ) < 2^161 := by positivity
    have close : |w - ((rate*M : ℕ) : ℝ)/2^161| < 2^111/2^161 := by
      rw [rateR, abs_lt]; constructor <;> norm_num at * <;> linarith
    have close := abs_lt.mp close
    unfold SameSide
    rw [scale 0, VI]
    rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2, t3⟩
    · left
      have t1 : ((z*2^s*H : ℤ) : ℝ) < (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((z*2^s*H : ℤ) : ℝ) + 2^111 ≤ ((rate*M : ℕ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.1]
    · right; left
      have t1 : (((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 : ℤ) : ℝ) < ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t1
      have t2 : ((rate*M : ℕ) : ℝ) + 2^111 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t2
      refine ⟨div_lt_div_of_pos_right t1 P0, ?_⟩
      have := div_le_div_of_nonneg_right t2 P0.le
      rw [add_div] at this; linarith [close.2]
    · right; right
      have t3 : ((rate*M : ℕ) : ℝ) + 2^111 ≤ ((z*2^s*H : ℤ) : ℝ) := by exact_mod_cast t3
      refine ⟨by rw [t1], .inr ⟨t2, ?_⟩⟩
      have := div_le_div_of_nonneg_right t3 P0.le
      rw [add_div] at this; linarith [close.2]
  have top : (kappa:ℝ)*14868420 ≤ 2^122 := by exact_mod_cast (by decide +kernel : kappa*14868420 ≤ 2^122)
  have low : (2:ℝ)^122 ≤ kappa*14868421 := by exact_mod_cast (by decide +kernel : 2^122 ≤ kappa*14868421)
  have kM : (kappa:ℝ)/2^98*X = kappa*M/2^121 := by rw [hX, show (2:ℝ)^121 = 2^98*2^23 by norm_num]; field_simp
  have K0 : (0:ℝ) < kappa := by exact_mod_cast (by decide +kernel : 0 < kappa)
  rw [F2]
  by_cases c : M < cross
  · have b3 : (kappa:ℝ)/2^98*X ≤ 2 := by
      have : (M:ℝ) ≤ 14868420 := by exact_mod_cast (by unfold cross at c; omega : M ≤ 14868420)
      rw [kM, div_le_iff₀ (by positivity)]
      calc (kappa:ℝ)*M ≤ kappa*14868420 := by gcongr
        _ ≤ 2^122 := top
        _ = _ := by norm_num
    rw [mul_comm] at N
    refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) fun z hz => ?_
    have t := side (s := (-126- -(K:ℤ)).toNat) (by omega) hz
    rw [ite_eq_left c] at t
    have := both (2^137) 24 (by push_cast; norm_num) t
    rwa [Erf.half_eq, ← mul_div_assoc]
  · have b3 : 2 ≤ (kappa:ℝ)/2^98*X := by
      have : (14868421:ℝ) ≤ M := by exact_mod_cast (by unfold cross at c; omega : 14868421 ≤ M)
      rw [kM, le_div_iff₀ (by positivity)]
      calc (2:ℝ)*2^121 = (2:ℝ)^122 := by norm_num
        _ ≤ (kappa:ℝ)*14868421 := low
        _ ≤ (kappa:ℝ)*M := by gcongr
    have shift (v : ℝ) : (2:ℝ)^(-(K:ℤ))*v = 2^(1-(K:ℤ))*(v/2) := by
      rw [show (1-(K:ℤ)) = 1 + -(K:ℤ) by ring, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [mul_comm, shift] at N
    rw [shift]
    refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) fun z hz => ?_
    have t := side (s := (-126- (1-(K:ℤ))).toNat) (by omega) hz
    rw [ite_eq_right c] at t
    have := both (2^138) 23 (by push_cast; norm_num) t
    rw [Erf.half_eq, ← mul_div_assoc]
    generalize (z:ℝ)*2^(-126- (1-(K:ℤ))).toNat = n at *
    have e : n/2^24 = n/2^23/2 := by rw [show (2:ℝ)^24 = 2^23*2 by norm_num]; field_simp
    rw [e]
    exact side_half this

theorem tiny_nearest {a : BitVec 32} (n0 : 0 < a.toNat) (h : a.toNat < 0x33000000) : Nearest (erf (real a)) (tinyOf a) := by
  have T : (value F.n a.toNat : ℝ) ≤ value F.n 0x33000000 := by exact_mod_cast value_le.mpr h.le
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat] at T
  have a1 : real a ≤ 1/2^25 := by
    rw [Atan.real_of_code (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
    calc (value F.n a.toNat : ℝ)*2^25 ≤ 2^124*2^25 := by gcongr
      _ = _ := by norm_num
  have a0 : 0 ≤ real a := by rw [Atan.real_of_code (by omega)]; positivity
  refine tiny_nearest_of n0 h ((erf_linear a0).trans ?_)
  have c2 := factor_le
  calc 2/√π*(real a^3/3) ≤ 1.15*(real a^3/3) := by gcongr
    _ = 1.15/3*real a*real a^2 := by ring
    _ ≤ 1.15/3*real a*(1/2^25)^2 := by gcongr
    _ = real a*(1.15/3/2^50) := by ring
    _ ≤ real a*(25/2^56) := mul_le_mul_of_nonneg_left (by norm_num) a0
    _ = _ := by ring

/-! ### Large arguments, and the assembly -/

theorem one_cuts : cut ((0x3f800000#32 : BitVec 32).toNat - 1) = 1 - 1/2^25 ∧
    1 < cut (0x3f800000#32 : BitVec 32).toNat := by
  unfold cut
  rw [show mid ((0x3f800000#32 : BitVec 32).toNat - 1) = (2^25-1)*2^125 by decide +kernel,
    show mid (0x3f800000#32 : BitVec 32).toNat = (2^24+1)*2^126 by decide +kernel]
  push_cast
  constructor <;> norm_num

theorem low_of_exact {T : ℕ} {B D : ℤ} {E : ℝ} (hT : 25 ≤ T) (e : |E - (B:ℝ)/2^T| ≤ (D:ℝ)/2^T)
    (k : ((33554431*2^(T-25) : ℕ) : ℤ) + D < B) : 1 - 1/2^25 < E := by
  have h := (abs_le.mp e).1
  have k : ((33554431*2^(T-25) : ℕ) : ℝ) + D < B := by exact_mod_cast k
  have k := div_lt_div_of_pos_right k (show (0:ℝ) < 2^T by positivity)
  have u : ((33554431*2^(T-25) : ℕ) : ℝ)/2^T = 1 - 1/2^25 := by
    rw [show (2:ℝ)^T = 2^(T-25)*2^25 by rw [← pow_add]; congr 1; omega, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat, mul_comm, mul_div_mul_left _ _ (by positivity)]
    norm_num
  rw [add_div, u] at k
  linarith

/-- From this input on the result is 1. -/
theorem large_nearest {x : ℝ} (h : real 0x407b3878#32 ≤ x) : Nearest (erf x) 0x3f800000#32 := by
  have r : real 0x407b3878#32 = ((16463992 : ℕ) : ℝ)/2^22 :=
    (code_real (a := 0x407b3878#32) (g := 22) (m := 16463992) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)).1
  have e := exact_near (g := 22) (m := 16463992) (by norm_num)
  rw [← r] at e
  have low : 1 - 1/2^25 < erf (real 0x407b3878#32) := low_of_exact (T := exactT 22) (by decide) e (by decide +kernel)
  have m := erf_strictMono.monotone h
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [one_cuts.1]; linarith
  · exact (erf_lt_one x).trans one_cuts.2

/-- The result for `|x|`, and its sign. -/
theorem parts {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) (z : x.toNat % 2^31 ≠ 0) :
    ∃ y, Nearest (erf (real (AsIf.Atan.mag x))) y ∧ as_if_erff_cr x = AsIf.Atan.sign x ||| y := by
  have m := AsIf.Atan.mag_toNat x
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x407b3878 with t | t
  · rcases eq_main z t with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · exact ⟨_, e ▸ table_nearest hl, r⟩
    refine ⟨_, ?_, r⟩
    unfold Erf.main
    generalize AsIf.Atan.mag x = a at *
    rcases Nat.lt_or_ge a.toNat 0x3f000000 with c | c
    · rw [AsIf.Atan.ult_t (by change a.toNat < 0x3f000000; exact c), cond_t]
      rcases Nat.lt_or_ge a.toNat 0x33000000 with d | d
      · rw [AsIf.Atan.ult_t (by change a.toNat < 0x33000000; exact d), cond_t]
        exact tiny_nearest (by omega) d
      · rw [AsIf.Atan.ult_f (by change 0x33000000 ≤ a.toNat; exact d), cond_f]
        exact head_nearest d c n
    · rw [AsIf.Atan.ult_f (by change 0x3f000000 ≤ a.toNat; exact c), cond_f]
      have all : ∃ s ≤ 6, ∃ m, segFirst s ≤ m ∧ m < segEnd s ∧ a.toNat = (149-segScale s)*2^23 + m := by
        have w (s : ℕ) (m : ℕ) (h : s ≤ 6 ∧ segFirst s ≤ m ∧ m < segEnd s ∧ a.toNat = (149-segScale s)*2^23 + m) :
          ∃ s ≤ 6, ∃ m, segFirst s ≤ m ∧ m < segEnd s ∧ a.toNat = (149-segScale s)*2^23 + m := ⟨s, h.1, m, h.2⟩
        have e0 : segFirst 0 = 2^23 ∧ segEnd 0 = 2^24 ∧ segScale 0 = 24 := by decide
        have e1 : segFirst 1 = 2^23 ∧ segEnd 1 = 3*2^22 ∧ segScale 1 = 23 := by decide
        have e2 : segFirst 2 = 3*2^22 ∧ segEnd 2 = 2^24 ∧ segScale 2 = 23 := by decide
        have e3 : segFirst 3 = 2^23 ∧ segEnd 3 = 5*2^21 ∧ segScale 3 = 22 := by decide
        have e4 : segFirst 4 = 5*2^21 ∧ segEnd 4 = 6*2^21 ∧ segScale 4 = 22 := by decide
        have e5 : segFirst 5 = 6*2^21 ∧ segEnd 5 = 7*2^21 ∧ segScale 5 = 22 := by decide
        have e6 : segFirst 6 = 7*2^21 ∧ segEnd 6 = 16463992 ∧ segScale 6 = 22 := by decide
        rcases (show a.toNat < 0x3f800000 ∨ (0x3f800000 ≤ a.toNat ∧ a.toNat < 0x3fc00000) ∨
            (0x3fc00000 ≤ a.toNat ∧ a.toNat < 0x40000000) ∨ (0x40000000 ≤ a.toNat ∧ a.toNat < 0x40200000) ∨
            (0x40200000 ≤ a.toNat ∧ a.toNat < 0x40400000) ∨ (0x40400000 ≤ a.toNat ∧ a.toNat < 0x40600000) ∨
            0x40600000 ≤ a.toNat by omega) with h | h | h | h | h | h | h
        · exact w 0 (a.toNat - 125*2^23) (by omega)
        · exact w 1 (a.toNat - 126*2^23) (by omega)
        · exact w 2 (a.toNat - 126*2^23) (by omega)
        · exact w 3 (a.toNat - 127*2^23) (by omega)
        · exact w 4 (a.toNat - 127*2^23) (by omega)
        · exact w 5 (a.toNat - 127*2^23) (by omega)
        · exact w 6 (a.toNat - 127*2^23) (by omega)
      obtain ⟨s, hs, k, k1, k2, e⟩ := all
      exact seg_nearest hs k1 k2 e n
  · refine ⟨_, large_nearest ?_, eq_large t f.le⟩
    rw [Atan.real_of_code (a := 0x407b3878#32) (by decide), Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)]
    have : value F.n (0x407b3878#32 : BitVec 32).toNat ≤ value F.n (AsIf.Atan.mag x).toNat := value_le.mpr (by rw [m]; exact t)
    have : (value F.n (0x407b3878#32 : BitVec 32).toNat : ℝ) ≤ value F.n (AsIf.Atan.mag x).toNat := by exact_mod_cast this
    gcongr

end AsIfReal.Erff

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **Every finite input.** A zero is returned with its sign. -/
theorem erff_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_erff_cr x = x) ∨ Rounds (erf (real x)) (as_if_erff_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.Erf.eq_zero z⟩
    rw [m, z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  · right
    obtain ⟨y, n, e⟩ := Erff.parts f z
    have pos : 0 < erf (real (AsIf.Atan.mag x)) := by
      apply Erf.erf_pos
      have : 0 < value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
        have := (value_le (i := (AsIf.Atan.mag x).toNat) (j := 0)).mp c; omega)
      rw [rm]; positivity
    have r := rounds_flip pos n (AsIf.Sincos.neg? x)
    rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
      AsIf.Sincos.or_sign (by have := n.1; omega), sg]
    split at r <;> rename_i c
    · rwa [ite_eq_left c, Erf.erf_neg]
    · rwa [ite_eq_right c]

/-- The infinities give 1 and -1, which are the limits. -/
theorem erff_infinity : as_if_erff_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_erff_cr 0xff800000#32 = 0xbf800000#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem erff_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_erff_cr x = 0x7fc00000#32 := by
  rw [AsIf.Erf.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** The zeros are kept, and the infinities give 1 and -1. A NaN gives the default NaN. -/
theorem erff_special : as_if_erff_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_erff_cr 0x80000000#32 = 0x80000000#32 ∧
    as_if_erff_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_erff_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_erff_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, erff_infinity.1, erff_infinity.2, fun _ h => erff_nan h⟩

end AsIfReal
