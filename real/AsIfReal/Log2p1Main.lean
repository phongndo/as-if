import AsIfReal.Log2p1Walk

/-!
The main branch of `log2p1f`, `1/8 < |x|`: the result is far from every midpoint and the sum rounds to the
right word, or a walk lists `x` and the kernel ran the C function on it.
-/

namespace AsIfReal.Log2p1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log
open AsIf.Log2p1 (inMain hiOf pairOf downWord mainTarget main_split mainC roundC cls margin inputOk hit_sound
  input_sound ups_hits downs_hits ups_clear downs_clear hardWords grain)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- The exponent of `y.hi` has an entry in the classes of `Log2.tail`. -/
theorem cls_mem {E : ℤ} (h : E.natAbs ≤ 256) :
    ∃ y ∈ AsIf.Log2.exponents (cls E), (E*2^160 - y.1).natAbs ≤ y.2 := by
  unfold cls
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · rcases h0 with rfl | rfl
    · exact ⟨(0, 0), by simp [AsIf.Log2.exponents], by norm_num⟩
    · exact ⟨(-2^160, 0), by simp [AsIf.Log2.exponents], by norm_num⟩
  · exact ⟨(0, 2^161), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^162), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^163), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^164), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^165), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^166), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^167), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩
  · exact ⟨(0, 2^168), by simp [AsIf.Log2.exponents], by dsimp only; omega⟩

theorem margin_le : ∀ i < 9, margin i ≤ 2^411 := by decide +kernel

/-- The cell of the table that `m` rounds to. -/
theorem cell_lo {m : ℕ} (m23 : m < 2^23) : AsIf.Log2.cellLo ((m+2^16)/2^17) ≤ m := by
  unfold AsIf.Log2.cellLo; omega
theorem cell_hi {m : ℕ} (m23 : m < 2^23) : m < AsIf.Log2.cellHi ((m+2^16)/2^17) := by
  unfold AsIf.Log2.cellHi; omega

/-- `log2 (1 + x)` beyond 1/8: from `log2 (9/8)` to `128`, or from `-24` to `log2 (7/8)`. -/
theorem log_range {x : W} (hx : inMain x) :
    (1/8 + 1/2^20 ≤ logb 2 (1 + real x) ∧ logb 2 (1 + real x) ≤ 128 - 1/2^30) ∨
      (-24 ≤ logb 2 (1 + real x) ∧ logb 2 (1 + real x) ≤ -(1/8 + 1/2^20)) := by
  obtain ⟨c1, c2, c3⟩ := val_code x
  have l1 := AsIfReal.Log2.log2_low
  have l2 := log2_high
  have L0 : 0 < log 2 := by linarith
  have s1 : value AsIf.EFT.Lane.F.n 0x3e000001 ≤ value AsIf.EFT.Lane.F.n (x.toNat % 2^31) :=
    value_le.mpr (by unfold inMain at hx; omega)
  rw [show value AsIf.EFT.Lane.F.n 0x3e000001 = 2^146 + 2^123 by decide +kernel] at s1
  unfold inMain at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have s2 : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x7f7fffff := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel] at s2
    have v := c2 (by omega)
    have a : ((2^146 + 2^123 : ℤ) : ℝ) ≤ val x := by exact_mod_cast (by omega : (2:ℤ)^146 + 2^123 ≤ val x)
    have b : (val x : ℝ) ≤ ((2^277 - 2^253 : ℤ) : ℝ) := by exact_mod_cast (by omega : val x ≤ (2:ℤ)^277 - 2^253)
    push_cast at a b
    have ra : 1/8 < real x := by unfold real; rw [lt_div_iff₀ (by positivity)]; linarith
    have rb : real x ≤ 2^128 - 2^104 := by unfold real; rw [div_le_iff₀ (by positivity)]; linarith
    have Y0 : 0 < 1 + real x := by linarith
    constructor
    · have g := one_sub_inv_le_log_of_pos Y0
      have : (1 + real x)⁻¹ ≤ (9/8)⁻¹ := by gcongr; linarith
      rw [logb, le_div_iff₀ L0]
      have : (9/8 : ℝ)⁻¹ = 8/9 := by norm_num
      nlinarith
    · have u : 1 + real x ≤ 2^128*(1 - 1/2^25) := by linarith
      have g := log_le_log Y0 u
      rw [log_mul (by positivity) (by norm_num), log_pow] at g
      have g2 := log_le_sub_one_of_pos (show (0:ℝ) < 1 - 1/2^25 by norm_num)
      rw [logb, div_le_iff₀ L0]
      push_cast at g
      nlinarith
  · right
    have s2 : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x3f7fffff := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel] at s2
    have v := c3 (by omega)
    have a : (val x : ℝ) ≤ ((-(2^146 + 2^123) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : val x ≤ -((2:ℤ)^146 + 2^123))
    have b : ((-(2^149 - 2^125) : ℤ) : ℝ) ≤ val x := by
      exact_mod_cast (by omega : -((2:ℤ)^149 - 2^125) ≤ val x)
    push_cast at a b
    have ra : real x ≤ -1/8 := by unfold real; rw [div_le_iff₀ (by positivity)]; linarith
    have rb : -1 + 1/2^24 ≤ real x := by unfold real; rw [le_div_iff₀ (by positivity)]; linarith
    have Y0 : 0 < 1 + real x := by linarith
    constructor
    · have g := log_le_log (by positivity) (show (1:ℝ)/2^24 ≤ 1 + real x by linarith)
      rw [one_div, log_inv, log_pow] at g
      rw [logb, le_div_iff₀ L0]
      push_cast at g
      linarith
    · have g := log_le_sub_one_of_pos Y0
      rw [logb, div_le_iff₀ L0]
      nlinarith

/-- The polynomial of the main branch is at least `2^445` in size and below `2^455`, and below `2^453`
when negative. -/
theorem target_range {x : W} (hx : inMain x) :
    (2^445 ≤ mainTarget x ∧ mainTarget x < 2^455) ∨ (-2^453 < mainTarget x ∧ mainTarget x ≤ -2^445) := by
  have tn := abs_le.mp (target_near hx)
  rcases log_range hx with ⟨a, b⟩ | ⟨a, b⟩
  · left
    constructor
    · have : (2:ℝ)^445 ≤ mainTarget x := by linarith [tn.1, tn.2]
      exact_mod_cast this
    · have : (mainTarget x : ℝ) < 2^455 := by linarith [tn.1, tn.2]
      exact_mod_cast this
  · right
    constructor
    · have : (-2^453 : ℝ) < mainTarget x := by linarith [tn.1, tn.2]
      exact_mod_cast this
    · have : (mainTarget x : ℝ) ≤ -2^445 := by linarith [tn.1, tn.2]
      exact_mod_cast this

/-- **The main branch**, `1/8 < |x|` and `-1 < x`, the table excluded. -/
theorem main_rounds {x : W} (hx : inMain x) (soft : x ∉ hardWords) :
    Rounds (logb 2 (1 + real x)) (mainC x) := by
  refine rounds_of_side ?_ (target_near hx)
  have walked : inputOk x = true → AsIf.LogTools.Side (mainTarget x) (mainC x) := fun h => input_sound h hx
  have sp := main_split hx
  obtain ⟨-, -, k1, k2, -, -⟩ := pair_value hx
  have pr := target_range hx
  have tn := target_near hx
  have hr := sp.round
  have fl := sp.fl
  have hl := sp.small
  have mt : mainTarget x = AsIf.Log2p1.target (((hiOf x).toNat % 2^23 + 2^16)/2^17) ((hiOf x).toNat % 2^23)
      (val (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127))))
      ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127) := rfl
  generalize fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127)) = l at hr fl hl mt
  generalize hE : (((hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 = E at hr mt
  generalize hm : (hiOf x).toNat % 2^23 = m at hr mt
  have m23 : m < 2^23 := by rw [← hm]; exact Nat.mod_lt _ (by norm_num)
  have E1 : -24 ≤ E := by omega
  have E2 : E ≤ 127 := by omega
  obtain ⟨fw, vw⟩ := AsIf.Log2.exp_word (e := E) (by omega) (by omega)
  obtain ⟨y, ym, he⟩ := cls_mem (E := E) (by omega)
  have j65 : (m + 2^16)/2^17 < 65 := by omega
  obtain ⟨fh, fl', near⟩ := AsIf.Log2p1.sum_near (j := (m+2^16)/2^17) (m := m) j65
    (cell_lo m23) (cell_hi m23) fl hl fw vw (cls_lt E) ym he
  rw [← mt] at near
  have M411 := margin_le _ (cls_lt E)
  -- The room of the walks.
  obtain ⟨g0, r0⟩ := grain_room (E := E) (e := E) le_rfl (by omega)
  have room0 : ((margin (cls E) : ℝ) + 2^368)/2^448*log 2 + 400/2^60 ≤ 2^23/2^60 :=
    r0.trans (by gcongr; exact_mod_cast g0)
  have room : ∀ e : ℤ, (2:ℝ)^e ≤ 1 + real x → 1 + real x < 2^(e+2) →
      grain e ≤ 2^23 ∧ ((margin (cls E) : ℝ) + 2^368)/2^448*log 2 + 400/2^60 ≤ grain e/2^60 := by
    intro e y1 y2
    have c := exp_class hx y1 y2
    rw [hE] at c
    exact grain_room c.1 c.2
  have Y0 : 0 < 1 + real x := by
    obtain ⟨-, r2, -⟩ := main_range hx
    rw [one_plus]
    have : (0:ℤ) < 2^149 + val x := by omega
    exact div_pos (by exact_mod_cast this) (by positivity)
  clear mt hE hm k1 k2 fw vw ym he sp
  -- The binade of the result.
  generalize hP : mainTarget x = P at *
  have p1 : 2^445 ≤ P.natAbs := by rcases pr with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have p2 : P.natAbs < 2^455 := by rcases pr with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  obtain ⟨i, hi, q1, q2⟩ : ∃ i < 10, 2^(445+i) ≤ P.natAbs ∧ P.natAbs < 2^(446+i) := by
    have P0 : P.natAbs ≠ 0 := by
      have : 0 < 2^445 := by positivity
      omega
    have l1 := (Nat.le_log2 P0).mpr p1
    have l2 := (Nat.log2_lt P0).mpr p2
    refine ⟨P.natAbs.log2 - 445, by omega, ?_, ?_⟩
    · rw [show 445 + (P.natAbs.log2 - 445) = P.natAbs.log2 by omega]; exact Nat.log2_self_le P0
    · rw [show 446 + (P.natAbs.log2 - 445) = P.natAbs.log2 + 1 by omega]; exact Nat.lt_log2_self
  have H1 : 2^(445+i) = 2^24*2^(448-(27-i)) := by rw [← pow_add]; congr 1; omega
  have H2 : 2^(446+i) = 2^25*2^(448-(27-i)) := by rw [← pow_add]; congr 1; omega
  rw [H1] at q1
  rw [H2] at q2
  have fine : 2*margin (cls E) ≤ 2^(448-(27-i)) := by
    have : 2^412 ≤ 2^(448-(27-i)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases far : ∀ z : ℤ, z % 2 = 1 → margin (cls E) ≤ (P - z*((2^(448-(27-i)) : ℕ) : ℤ)).natAbs
  · rw [hr]
    unfold roundC
    exact AsIf.LogTools.side_of_sweep fh fl' (a := 27-i) (by omega) near fine far q1 q2.le
  -- The logarithm is close to a midpoint.
  simp only [not_forall, not_le] at far
  obtain ⟨z, odd, hit⟩ := far
  have hHn : 2^(448-(27-i)) = 2^(421+i) := by congr 1; omega
  generalize 2^(448-(27-i)) = H at *
  have hHr : (H:ℝ) = 2^(421+i) := by rw [hHn, cast_two]
  have Hpos : 0 < H := by rw [hHn]; positivity
  obtain ⟨t, ht, sz⟩ : ∃ t : ℕ, t < 2^23 ∧ z.natAbs = 2^24 + 2*t + 1 := by
    have : 2^24 ≤ z.natAbs ∧ z.natAbs ≤ 2^25 := by
      constructor
      · by_contra c
        have a : z.natAbs + 1 ≤ 2^24 := by omega
        have a := Nat.mul_le_mul_right H a
        have a' : (z*(H:ℤ)).natAbs = z.natAbs*H := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.add_mul, one_mul] at a
        generalize z*(H:ℤ) = Z at *
        generalize z.natAbs*H = Z' at *
        omega
      · by_contra c
        have a : 2^25 + 1 ≤ z.natAbs := by omega
        have a := Nat.mul_le_mul_right H a
        have a' : (z*(H:ℤ)).natAbs = z.natAbs*H := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.add_mul, one_mul] at a
        generalize z*(H:ℤ) = Z at *
        generalize z.natAbs*H = Z' at *
        omega
    exact ⟨(z.natAbs - 2^24)/2, by omega, by omega⟩
  -- The distance in natural logarithms.
  have L0 : 0 < log 2 := by have := AsIfReal.Log2.log2_low; linarith
  have dist : |logb 2 (1 + real x)*2^448 - z*H| ≤ (margin (cls E) : ℝ) + 2^368 := by
    have h1 : |(P:ℝ) - z*H| ≤ margin (cls E) := by
      have : |P - z*(H:ℤ)| ≤ (margin (cls E) : ℤ) := by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hit.le
      have := (Int.cast_le (R := ℝ)).mpr this
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
    have h2 := abs_add_le (logb 2 (1 + real x)*2^448 - (P:ℝ)) ((P:ℝ) - (z:ℝ)*(H:ℝ))
    rw [show logb 2 (1 + real x)*2^448 - (P:ℝ) + ((P:ℝ) - (z:ℝ)*(H:ℝ)) = logb 2 (1 + real x)*2^448 - z*H by ring]
      at h2
    linarith
  have nearL : |log (1 + real x) - z*2^(i+4)*(log 2/2^31)| ≤ ((margin (cls E) : ℝ) + 2^368)/2^448*log 2 := by
    have L0' : log 2 ≠ 0 := L0.ne'
    have e : log (1 + real x) - z*2^(i+4)*(log 2/2^31) = (logb 2 (1 + real x)*2^448 - z*H)*(log 2/2^448) := by
      rw [hHr, logb, pow_add, pow_add]; field_simp
    rw [e, abs_mul, abs_of_pos (div_pos L0 (by positivity))]
    calc |logb 2 (1 + real x)*2^448 - z*H| * (log 2/2^448) ≤ ((margin (cls E) : ℝ) + 2^368)*(log 2/2^448) :=
          mul_le_mul_of_nonneg_right dist (div_pos L0 (by positivity)).le
      _ = _ := by ring
  rcases lt_or_ge 0 z with s | s
  · have cz : (z:ℝ) = 2^24 + 2*t + 1 := by exact_mod_cast (by omega : z = 2^24 + 2*(t:ℤ) + 1)
    rw [cz] at nearL
    obtain ⟨u, hu, fu, bu⟩ := up_at hi
    obtain ⟨N, e, mem, gv⟩ := cross fu (ups_clear u hu) (s := log 2/2^31) (fun n hn => up_powers (by omega))
      (by omega) (by rw [bu]; omega) Y0 nearL room0 room (fun e y1 y2 => grid_of hx y1 y2)
    exact walked (hit_sound (List.all_eq_true.mp (ups_hits u hu) _ mem) hx soft gv.symm)
  · have z0 : z < 0 := by omega
    have neg : P < 0 := by
      have a : z*(H:ℤ) ≤ -(H:ℤ) := by
        have := Int.mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (show (0:ℤ) ≤ H by omega)
        linarith
      omega
    have i8 : i < 8 := by
      by_contra c
      have : 2^453 ≤ 2^24*H := by
        rw [hHn, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases pr with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    have cz : (z:ℝ) = -(2^24 + 2*t + 1) := by exact_mod_cast (by omega : z = -(2^24 + 2*(t:ℤ) + 1))
    rw [cz, show -(2^24 + 2*(t:ℝ) + 1)*2^(i+4)*(log 2/2^31) = (2^24 + 2*t + 1)*2^(i+4)*(-(log 2/2^31)) by ring]
      at nearL
    obtain ⟨u, hu, fu, bu⟩ := down_at i8
    obtain ⟨N, e, mem, gv⟩ := cross fu (downs_clear u hu) (s := -(log 2/2^31)) (fun n hn => down_powers (by omega))
      (by omega) (by rw [bu]; omega) Y0 nearL room0 room (fun e y1 y2 => grid_of hx y1 y2)
    exact walked (hit_sound (List.all_eq_true.mp (downs_hits u hu) _ mem) hx soft gv.symm)

end AsIfReal.Log2p1
