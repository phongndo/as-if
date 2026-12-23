import AsIfReal.TgammaCodes

/-!
The inputs from -42 to -1/2: `x = -k ± M/2^g`, next to the pole `-k`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000

theorem grid_shape : ∀ neg : Bool, ∀ k < 43, 1 ≤ k → 18 ≤ grid neg k ∧ grid neg k ≤ 24 ∧ cond neg 1 k ≤ 2^(24 - grid neg k) := by decide +kernel

/-- `1-x` for `x = -k + M/2^g` fits, or a number between it and `k+1` does. -/
theorem above_fits {k g M : ℕ} (k0 : 1 ≤ k) (g0 : 18 ≤ g) (g1 : g ≤ 24) (top : k ≤ 2^(24-g)) (M0 : 0 < M) (M1 : M < 2^(g-1)) (corner : ¬ (M = 1 ∧ k = 2^(24-g))) :
    ∃ a : ℤ, Fits F a ∧ ((k+1)*2^g - M : ℤ)*2^(149-g) ≤ a ∧ a < ((k:ℤ)+1)*2^149 := by
  have p24 : 2^(24-g)*2^g = 2^24 := by rw [← pow_add]; congr 1; omega
  have p149 : (2:ℤ)^149 = 2^g*2^(149-g) := by rw [← pow_add]; congr 1; omega
  have half : 2^g = 2*2^(g-1) := by rw [← pow_succ']; congr 1; omega
  have q0 : (0:ℤ) < 2^(149-g) := by positivity
  have big : 2^g ≤ (k+1)*2^g := Nat.le_mul_of_pos_left _ (by omega)
  by_cases c : k + 1 ≤ 2^(24-g)
  · have b : (k+1)*2^g ≤ 2^24 := by rw [← p24]; exact Nat.mul_le_mul_right _ c
    refine ⟨((k+1)*2^g - M)*2^(149-g), fits_of ((k+1)*2^g - M) (149-g) ?_ (by omega) (by omega), le_refl _, ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_pow]
      congr 1
      have : (((k+1)*2^g : ℕ) : ℤ) = ((k:ℤ)+1)*2^g := by push_cast; ring
      omega
    · rw [p149, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by omega) q0
  · have ke : k = 2^(24-g) := by omega
    have M2 : 2 ≤ M := by
      by_contra h
      exact corner ⟨by omega, ke⟩
    have kk : k*2^g = 2^24 := by rw [ke, p24]
    have b : (k+1)*2^(g-1) = 2^23 + 2^(g-1) := by
      have : 2*((k+1)*2^(g-1)) = k*2^g + 2^g := by rw [half]; ring
      omega
    have le23 : 2^(g-1) ≤ 2^23 := Nat.pow_le_pow_right (by decide) (by omega)
    have b' : (((k:ℤ)+1)*2^(g-1)) = ((2^23 + 2^(g-1) : ℕ) : ℤ) := by rw [← b]; push_cast; ring
    have s : (2:ℤ)^(150-g) = 2*2^(149-g) := by rw [← pow_succ']; congr 1; omega
    have half' : (2:ℤ)^g = 2*2^(g-1) := by exact_mod_cast half
    refine ⟨(((k:ℤ)+1)*2^(g-1) - ((M/2 : ℕ) : ℤ))*2^(150-g), fits_of (2^23 + 2^(g-1) - M/2) (150-g) ?_ (by omega) (by omega), ?_, ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_pow]
      congr 1
      rw [b']; omega
    · rw [s, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ q0.le
      rw [half']
      have : 2*((M/2 : ℕ) : ℤ) ≤ M := by omega
      linarith
    · rw [s, p149, ← mul_assoc, ← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ q0
      rw [half']
      have : (1:ℤ) ≤ ((M/2 : ℕ) : ℤ) := by omega
      linarith

theorem corner_real {k : ℕ} (hk : 1 ≤ k) (top : k < 43) (e : k = 2^(24 - grid false k)) : ∃ j < 6, k = 2^j ∧ grid false k = 24 - j := by
  refine ⟨24 - grid false k, ?_, e, ?_⟩
  · by_contra h
    have : 2^6 ≤ 2^(24 - grid false k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have := (grid_shape false k top hk).2.1
    omega

/-- One input, with the distance from the midpoints and the error of the sine. -/
theorem side_rounds (corners : ∀ j < 6, AsIf.Tgamma.pointOk ⟨0, false, 2^j, 24-j, 1⟩ = true) {neg : Bool} {k M : ℕ} (k0 : 1 ≤ k) (k42 : k + cond neg 1 0 ≤ 42)
    (M0 : 0 < M) (M1 : M < 2^(grid neg k - 1)) {x : W} (fx : finite x) {d : ℝ} (hd : d = (M:ℝ)/2^(grid neg k)) (hx : real x = -(k:ℝ) + cond neg (-d) d)
    {L : Prop} {need milli : ℕ} (c : L ∨ Clear need (amp neg k d/d)) (en : enough (milli + sideMilli neg k) need = true) {E : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 300)
    (hE : E ≤ milli/1000) (sine : ∀ r, finite r → |real r| = d → AsIfReal.Softplus.Rel (asif_tgamma_sinpi_half_df r) (Real.sin (π*real r)) E)
    (t : x ∉ hardInputs) (listed : L → AsIf.Tgamma.pointOk ⟨0, neg, k, grid neg k, M⟩ = true) : Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have k43 : k < 43 := by omega
  obtain ⟨g0, g1, top⟩ := grid_shape neg k k43 k0
  obtain ⟨g, hg⟩ : ∃ g, g = grid neg k := ⟨_, rfl⟩
  rw [← hg] at g0 g1 top M1 hd listed
  have G : (0:ℝ) < 2^g := by positivity
  have T : (0:ℝ) < 2^149 := by positivity
  have p149 : (2:ℝ)^149 = 2^(149-g)*2^g := by rw [← pow_add]; congr 1; omega
  have p149' : (2:ℤ)^149 = 2^(149-g)*2^g := by exact_mod_cast p149
  have half : 2^g = 2*2^(g-1) := by rw [← pow_succ']; congr 1; omega
  have d0 : 0 < d := by rw [hd]; have : (0:ℝ) < M := by exact_mod_cast M0
                        positivity
  have d1 : d < 1/2 := by
    rw [hd, div_lt_iff₀ G]
    have : (2:ℝ)*M < 2^g := by exact_mod_cast (by omega : 2*M < 2^g)
    linarith
  have num : real x = ((Spot.num ⟨0, neg, k, g, M⟩ : ℤ) : ℝ)/2^g := by
    rw [hx, hd, eq_div_iff G.ne']
    cases neg <;> simp [Spot.num] <;> field_simp
    ring
  by_cases cor : neg = false ∧ M = 1 ∧ k = 2^(24-g)
  · obtain ⟨rfl, rfl, e⟩ := cor
    obtain ⟨j, j6, e1, e2⟩ := corner_real k0 k43 (hg ▸ e)
    have := corners j j6
    rw [← e1, ← e2, ← hg] at this
    exact point_rounds this fx num
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k0
  have k2 : (k:ℝ) + cond neg 1 0 ≤ 42 := by
    have : ((k + cond neg 1 0 : ℕ) : ℝ) ≤ 42 := by exact_mod_cast k42
    refine le_trans (le_of_eq ?_) this
    cases neg <;> simp
  have hi : real x ≤ -(1/2) := by rw [hx]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  have lo : -42 < real x := by rw [hx]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at k2 ⊢ <;> linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = cond neg (-((M:ℤ)*2^(149-g))) ((M:ℤ)*2^(149-g)) := ⟨_, rfl⟩
  have am : |m| = (M:ℤ)*2^(149-g) := by
    have : (0:ℤ) ≤ (M:ℤ)*2^(149-g) := by positivity
    rw [hm]; cases neg
    · exact abs_of_nonneg this
    · rw [Bool.cond_true, abs_neg, abs_of_nonneg this]
  have mr : (m:ℝ)/2^149 = cond neg (-d) d := by
    rw [hm, hd, p149]
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> field_simp
  have vx : val x = -(k:ℤ)*2^149 + m := by
    have : (val x : ℝ) = -(k:ℝ)*2^149 + m := by
      have a : (val x : ℝ) = real x*2^149 := by unfold real; field_simp
      rw [a, hx, ← mr]; field_simp
    exact_mod_cast this
  have m0 : 2^125 ≤ |m| := by
    rw [am]
    calc (2:ℤ)^125 ≤ 2^(149-g) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ M*2^(149-g) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast M0)
  have q0 : (0:ℤ) < 2^(149-g) := by positivity
  have p148 : (2:ℤ)^148 = 2^(g-1)*2^(149-g) := by rw [← pow_add]; congr 1; omega
  have hm' : |m| < 2^148 := by
    rw [am, p148]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast M1) q0
  have two : (2:ℤ)^149 = 2*2^148 := by norm_num
  obtain ⟨b1, b2⟩ := abs_lt.mp hm'
  have mne : m ≠ 0 := by intro z; rw [z, abs_zero] at m0; exact absurd m0 (by norm_num)
  have ni : ¬ (2:ℤ)^149 ∣ val x := by
    intro h
    rw [vx] at h
    have : (2:ℤ)^149 ∣ m := (Int.dvd_add_right (Dvd.intro_left _ rfl)).mp h
    exact absurd (Int.le_of_dvd (abs_pos.mpr mne) ((dvd_abs _ _).mpr this)) (not_le.mpr (hm'.trans (by norm_num)))
  have vtop : val x ≤ -2^148 := by
    have : (val x : ℝ) ≤ -2^148 := by
      have a : (val x : ℝ) = real x*2^149 := by unfold real; field_simp
      rw [a]; linarith [mul_le_mul_of_nonneg_right hi T.le, (by norm_num : -(1/2:ℝ)*2^149 = -2^148)]
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = cond neg (k+1) k := ⟨_, rfl⟩
  have n42 : n ≤ 42 := by rw [hn]; cases neg <;> simpa using k42
  have pm : (0:ℤ) < 2^148 := by positivity
  obtain ⟨a, fa, a1, a2⟩ : ∃ a : ℤ, Fits F a ∧ 2^149 - val x ≤ a ∧ a < ((n:ℤ)+1)*2^149 := by
    cases neg
    · obtain ⟨a, u, v, w⟩ := above_fits k0 g0 g1 top M0 M1 (fun h => cor ⟨rfl, h⟩)
      refine ⟨a, u, le_trans (le_of_eq ?_) v, by rw [hn]; exact w⟩
      rw [vx, hm, Bool.cond_false, p149']; ring
    · refine ⟨((2*n+1 : ℕ) : ℤ)*2^148, fits_of (2*n+1) 148 ?_ (by omega) (by omega), ?_, ?_⟩
      · rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      · rw [vx, hn, Bool.cond_true, two]; push_cast; linarith
      · rw [two]; push_cast; linarith
  have nlo : (n:ℤ)*2^149 ≤ 2^149 - val x := by
    rw [vx, hn]
    cases neg
    · have : m < 2^149 := lt_trans b2 (by norm_num)
      rw [Bool.cond_false]; linarith
    · have : m ≤ 0 := by rw [hm, Bool.cond_true]; exact neg_nonpos.mpr (by positivity)
      rw [Bool.cond_true]; push_cast; linarith
  have comp := minus_near fx (by omega) vx m0 hm' vtop (n := n) (by rw [hn]; cases neg <;> simp; omega) n42 nlo fa a1 a2 E1 fun r fr hr => by
    refine sine r fr ?_
    rw [hr, mr]
    cases neg
    · exact abs_of_pos d0
    · rw [Bool.cond_true, abs_neg, abs_of_pos d0]
  have md := pole_near (neg := neg) d0 (by linarith) k
  rw [← hx] at md
  rw [is_minus fx t hi lo ni]
  refine finish md c en (E := E + leftError n + 13.412) (by linarith [(leftError_bound n42).1]) ?_ comp fun l => ?_
  · rw [left_milli, sideMilli, ← hn]; push_cast; linarith
  · rw [← is_minus fx t hi lo ni]
    exact point_rounds (listed l) fx num

/-! ### The nodes from 1/8 to 1/2 -/

theorem whole_part {h : Plain} {n ν P : ℕ} (fits : h.fits ν P = true) (hν : ν+1 = n) (ch : AsIf.Tgamma.chain 0 [h] (2^n) = true) {N : ℕ} (hN : N < 2^n) :
    h.Covers N ∧ N/2^(h.γ₂+1+h.k) < 2^h.γ₁ ∧ h.part N = h.S.getD (N/2^(h.γ₂+1+h.k)) (0, []) ∧ 2^n = 2^h.γ₁*2^(h.γ₂+1+h.k) := by
  have cov := chain_mem ch (Nat.zero_le N) hN
  obtain ⟨h', mem, cov⟩ := cov
  obtain rfl := List.mem_singleton.mp mem
  simp only [Plain.fits, Bool.and_eq_true, Nat.beq_eq] at fits
  have e : 2^n = 2^h'.γ₁*2^(h'.γ₂+1+h'.k) := by rw [← pow_add]; congr 1; omega
  rw [AsIf.Tgamma.chain, Bool.and_eq_true, Nat.beq_eq, Plain.from] at ch
  have a0 : h'.a₀ = 0 := (Nat.mul_eq_zero.mp ch.1).resolve_right (Nat.two_pow_pos _).ne'
  refine ⟨cov, ?_, by unfold Plain.part; rw [a0, Nat.sub_zero], e⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← e]
  exact hN

theorem far_rounds (corners : ∀ j < 6, AsIf.Tgamma.pointOk ⟨0, false, 2^j, 24-j, 1⟩ = true) {h : Side} (ok : farOk h = true) (k0 : 1 ≤ h.k)
    (k42 : h.k + cond h.neg 1 0 ≤ 42) {M : ℕ} (M0 : 2^(grid h.neg h.k - 2) ≤ M) (M1 : M < 2^(grid h.neg h.k - 1)) {x : W} (fx : finite x) {d : ℝ}
    (hd : d = (M:ℝ)/2^(grid h.neg h.k)) (hx : real x = -(h.k:ℝ) + cond h.neg (-d) d) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  obtain ⟨g0, g1, -⟩ := grid_shape h.neg h.k (by omega) k0
  simp only [farOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨run, hg⟩, γ3⟩, ch⟩, en⟩, pts⟩ := ok
  have fits := run
  simp only [Side.runFar, Bool.and_eq_true] at fits
  obtain ⟨g, hg'⟩ : ∃ g, g = grid h.neg h.k := ⟨_, rfl⟩
  rw [← hg'] at g0 g1 hg M0 M1 hd
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le M0
  have half : 2^(g-1) = 2*2^(g-2) := by rw [← pow_succ']; congr 1; omega
  have N1 : N < 2^(g-2) := by omega
  rw [hg] at ch pts
  obtain ⟨cov, a1, part, size⟩ := whole_part fits.1.1.1 (by omega : h.g - 3 + 1 = g - 2) ch N1
  have c := far_clear run cov (d := d) (by rw [hg]; exact hd)
  rw [part] at c
  obtain ⟨u, hu⟩ : ∃ u, u = h.far.γ₂+1+h.far.k := ⟨_, rfl⟩
  rw [← hu] at a1 size c
  obtain ⟨a, ha⟩ : ∃ a, a = N/2^u := ⟨_, rfl⟩
  rw [← ha] at a1 c
  have en := List.all_eq_true.mp en a (List.mem_range.mpr a1)
  obtain ⟨r, hr⟩ : ∃ r, h.far.γ₁ = r + 3 := ⟨h.far.γ₁ - 3, by omega⟩
  rw [hr] at a1 size en
  rw [Nat.add_sub_cancel] at en
  obtain ⟨b, hb⟩ : ∃ b, b = a/2^r := ⟨_, rfl⟩
  rw [← hb] at en
  have b8 : b < 8 := by rw [hb, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [pow_add] at a1; omega
  have G : (0:ℝ) < 2^g := by positivity
  have four : (2:ℝ)^g = 4*2^(g-2) := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have low : b*2^(g-2) ≤ 8*N := by
    have h1 : a*2^u ≤ N := by rw [ha]; exact Nat.div_mul_le_self _ _
    have h2 : b*2^r ≤ a := by rw [hb]; exact Nat.div_mul_le_self _ _
    calc b*2^(g-2) = 8*(b*2^r*2^u) := by rw [size, pow_add]; ring
      _ ≤ 8*(a*2^u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ ≤ 8*N := Nat.mul_le_mul_left _ h1
  have low' : (b:ℝ)*2^(g-2) ≤ 8*N := by exact_mod_cast low
  have P2 : (0:ℝ) < 2^(g-2) := by positivity
  have d4 : 1/4 ≤ d := by
    rw [hd, le_div_iff₀ G, four]; push_cast
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have dtop : d ≤ 1/2 - 1/2^24 := by
    have e24 : (2:ℝ)^24 = 2^(24-g)*2^g := by rw [← pow_add]; congr 1; omega
    have o : (1:ℝ) ≤ 2^(24-g) := one_le_pow₀ (by norm_num)
    have : 1/(2:ℝ)^24 ≤ 1/2^g := one_div_le_one_div_of_le G (by rw [e24]; exact le_mul_of_one_le_left G.le o)
    have e : (((2^(g-2)+N : ℕ) : ℝ)) + 1 ≤ 2^g/2 := by
      have : 2^(g-2)+N+1 ≤ 2*2^(g-2) := by omega
      have : (((2^(g-2)+N : ℕ) : ℝ)) + 1 ≤ 2*2^(g-2) := by exact_mod_cast this
      rw [four]; linarith
    have : d + 1/2^g ≤ 1/2 := by rw [hd, ← add_div, div_le_iff₀ G]; linarith
    linarith
  have dhalf : 1/2 - d ≤ ((2*(7-b)+2 : ℕ):ℝ)/64 := by
    have : ((2*(7-b)+2 : ℕ):ℝ) = 16 - 2*b := by
      have : 2*(7-b)+2 + 2*b = 16 := by omega
      have : ((2*(7-b)+2 : ℕ):ℝ) + 2*b = 16 := by exact_mod_cast this
      linarith
    rw [this]
    have : 1/4 + (b:ℝ)/32 ≤ d := by
      rw [hd, le_div_iff₀ G, four]; push_cast
      linarith
    linarith
  have cos_milli : ∀ j < 8, cosBound.getD j 0 = ((cosMilli.getD j 0 : ℕ) : ℝ)/1000 ∧ 0 ≤ cosBound.getD j 0 ∧ cosBound.getD j 0 ≤ 300 := by
    intro j hj
    interval_cases j <;> norm_num [cosBound, cosMilli]
  obtain ⟨c1, c2, c3⟩ := cos_milli (7-b) (by omega)
  have M0' : 0 < 2^(g-2)+N := Nat.add_pos_left (Nat.two_pow_pos _) _
  refine side_rounds corners k0 k42 M0' (hg' ▸ M1) fx (hg' ▸ hd) hx c en c2 c3 c1.le (fun r fr hr => ?_) t fun l => ?_
  · by_cases sm : fle (fabsf r) 0x3e800000#32 = true
    · have q := (abs_quarter fr).mp sm
      have b0 : b = 0 := by
        by_contra ne
        have : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
        have : 1/4 + (b:ℝ)/32 ≤ d := by
          rw [hd, le_div_iff₀ G, four]; push_cast
          linarith
        rw [hr] at q; linarith
      subst b0
      refine AsIfReal.Softplus.Rel.mono (sin_near fr sm (by rw [hr]; linarith [(by norm_num : (1:ℝ)/2^24 ≤ 1/4)]) (j := 8) (by omega) (by rw [hr] at q ⊢; norm_num; linarith)) ?_
      norm_num [sinBound, cosBound]
    · exact sin_near_half fr (Bool.not_eq_true _ ▸ sm) (by rw [hr]; exact d4) (by rw [hr]; exact dtop) (j := 7-b) (by omega) (by rw [hr]; exact dhalf)
  · rw [← hg']
    exact List.all_eq_true.mp pts N (lists_hits cov l)

theorem mid_rounds (corners : ∀ j < 6, AsIf.Tgamma.pointOk ⟨0, false, 2^j, 24-j, 1⟩ = true) {h : Side} (ok : midOk h = true) (k0 : 1 ≤ h.k)
    (k42 : h.k + cond h.neg 1 0 ≤ 42) {M : ℕ} (M0 : 2^(grid h.neg h.k - 3) ≤ M) (M1 : M < 2^(grid h.neg h.k - 2)) {x : W} (fx : finite x) {d : ℝ}
    (hd : d = (M:ℝ)/2^(grid h.neg h.k)) (hx : real x = -(h.k:ℝ) + cond h.neg (-d) d) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  obtain ⟨g0, g1, -⟩ := grid_shape h.neg h.k (by omega) k0
  simp only [midOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨run, hg⟩, γ3⟩, ch⟩, en⟩, pts⟩ := ok
  have fits := run
  simp only [Side.runMid, Bool.and_eq_true] at fits
  obtain ⟨g, hg'⟩ : ∃ g, g = grid h.neg h.k := ⟨_, rfl⟩
  rw [← hg'] at g0 g1 hg M0 M1 hd
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le M0
  have half : 2^(g-2) = 2*2^(g-3) := by rw [← pow_succ']; congr 1; omega
  have half' : 2^(g-1) = 2*2^(g-2) := by rw [← pow_succ']; congr 1; omega
  have N1 : N < 2^(g-3) := by omega
  rw [hg] at ch pts
  obtain ⟨cov, a1, part, size⟩ := whole_part fits.1.1.1 (by omega : h.g - 4 + 1 = g - 3) ch N1
  have c := mid_clear run cov (d := d) (by rw [hg]; exact hd)
  rw [part] at c
  obtain ⟨u, hu⟩ : ∃ u, u = h.mid.γ₂+1+h.mid.k := ⟨_, rfl⟩
  rw [← hu] at a1 size c
  obtain ⟨a, ha⟩ : ∃ a, a = N/2^u := ⟨_, rfl⟩
  rw [← ha] at a1 c
  have en := List.all_eq_true.mp en a (List.mem_range.mpr a1)
  obtain ⟨r, hr⟩ : ∃ r, h.mid.γ₁ = r + 3 := ⟨h.mid.γ₁ - 3, by omega⟩
  rw [hr] at a1 size en
  rw [Nat.add_sub_cancel] at en
  obtain ⟨b, hb⟩ : ∃ b, b = a/2^r := ⟨_, rfl⟩
  rw [← hb] at en
  have b8 : b < 8 := by rw [hb, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [pow_add] at a1; omega
  have G : (0:ℝ) < 2^g := by positivity
  have eight : (2:ℝ)^g = 8*2^(g-3) := by rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
  have high : 8*N < (b+1)*2^(g-3) := by
    have h1 : N < (a+1)*2^u := by rw [ha]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
    have h2 : a+1 ≤ (b+1)*2^r := by rw [hb]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
    calc 8*N < 8*((a+1)*2^u) := (Nat.mul_lt_mul_left (by norm_num)).mpr h1
      _ ≤ 8*((b+1)*2^r*2^u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (b+1)*2^(g-3) := by rw [size, pow_add]; ring
  have high' : 8*(N:ℝ) < (b+1)*2^(g-3) := by exact_mod_cast high
  have dlow : 1/2^24 ≤ d := by
    rw [hd, le_div_iff₀ G, eight]; push_cast
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have : (0:ℝ) < 2^(g-3) := by positivity
    linarith
  have dhigh : d ≤ ((b+1+8 : ℕ):ℝ)/64 := by
    rw [hd, div_le_iff₀ G, eight]; push_cast
    linarith
  have b7 : (b:ℝ) ≤ 7 := by exact_mod_cast (by omega : b ≤ 7)
  have sin_milli : ∀ j < 9, sinBound.getD j 0 = ((sinMilli.getD j 0 : ℕ) : ℝ)/1000 ∧ 0 ≤ sinBound.getD j 0 ∧ sinBound.getD j 0 ≤ 300 := by
    intro j hj
    interval_cases j <;> norm_num [sinBound, sinMilli]
  obtain ⟨c1, c2, c3⟩ := sin_milli (b+1) (by omega)
  have M0' : 0 < 2^(g-3)+N := Nat.add_pos_left (Nat.two_pow_pos _) _
  refine side_rounds corners k0 k42 M0' (by rw [← hg']; omega) fx (hg' ▸ hd) hx c en c2 c3 c1.le (fun r fr hr => ?_) t fun l => ?_
  · have d4 : |real r| ≤ 1/4 := by rw [hr]; push_cast at dhigh; linarith
    exact sin_near fr ((abs_quarter fr).mpr d4) (by rw [hr]; exact dlow) (j := b+1) (by omega) (by rw [hr]; exact dhigh)
  · rw [← hg']
    exact List.all_eq_true.mp pts N (lists_hits cov l)

/-! ### The rings below 1/8 -/

theorem grid_falls : ∀ neg : Bool, ∀ k < 43, ∀ j < 43, 1 ≤ j → j ≤ k → grid neg k ≤ grid neg j := by decide +kernel

theorem ring_rounds (corners : ∀ j < 6, AsIf.Tgamma.pointOk ⟨0, false, 2^j, 24-j, 1⟩ = true) {neg : Bool} {s : ℕ} {R : List Ring}
    (run : ∀ i < s, ∃ a c, a ≤ i ∧ i < a+c ∧ ringsOk neg (ringSides neg (cond neg 41 42)) R a c = true) (s21 : s ≤ 21) (pts : (ringHits neg s R).all AsIf.Tgamma.pointOk = true) (len : R.length = s)
    (tops : ∀ k < 43, 1 ≤ k → grid neg k ≤ s+3) {k : ℕ} (k0 : 1 ≤ k) (k42 : k + cond neg 1 0 ≤ 42) {M : ℕ} (M0 : 0 < M) (M1 : M < 2^(grid neg k - 3)) {x : W}
    (fx : finite x) {d : ℝ} (hd : d = (M:ℝ)/2^(grid neg k)) (hx : real x = -(k:ℝ) + cond neg (-d) d) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  obtain ⟨g0, g1, -⟩ := grid_shape neg k (by omega) k0
  have gs := tops k (by omega) k0
  obtain ⟨q, rfl⟩ : ∃ q, k = q+1 := ⟨k-1, by omega⟩
  obtain ⟨s', s1, s2⟩ : ∃ s', 2^s' ≤ M ∧ M < 2^(s'+1) := ⟨Nat.log2 M, Nat.log2_self_le M0.ne', Nat.lt_log2_self⟩
  have hs : s' < grid neg (q+1) - 3 := by
    by_contra h
    have : 2^(grid neg (q+1) - 3) ≤ 2^s' := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le s1
  have n1 : n < 2^s' := by rw [pow_succ] at s2; omega
  have hq : q < (ringSides neg (cond neg 41 42)).length := by
    unfold ringSides; rw [List.length_map, List.length_range]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at k42 ⊢ <;> omega
  have entry : ∀ j (hj : j < (ringSides neg (cond neg 41 42)).length), (ringSides neg (cond neg 41 42))[j] =
      (grid neg (j+1), (4096*(9922 + sideMilli neg (j+1)) + 3999)/1000) := fun j hj => by
    simp only [ringSides, List.getElem_map, List.getElem_range]
  obtain ⟨i, hi⟩ : ∃ i, i = s-1-s' := ⟨_, rfl⟩
  have i1 : i < R.length := by omega
  obtain ⟨a, c, ai, ic, run⟩ := run i (by omega)
  have c := ringsOk_clear (by omega) run ai ic (List.getElem?_eq_getElem i1) (s := s') (by omega) hq (fun j hj le => by
    rw [entry j hj]
    have := grid_falls neg (q+1) (by omega) (j+1) (by omega) (by omega) (by omega)
    show s'+4 ≤ grid neg (j+1)
    omega) n1 (d := d) (by rw [entry q hq]; exact hd)
  rw [entry q hq] at c
  have G : (0:ℝ) < 2^(grid neg (q+1)) := by positivity
  have e24 : (2:ℝ)^24 = 2^(24-grid neg (q+1))*2^(grid neg (q+1)) := by rw [← pow_add]; congr 1; omega
  have o : (1:ℝ) ≤ 2^(24-grid neg (q+1)) := one_le_pow₀ (by norm_num)
  have dlow : 1/2^24 ≤ d := by
    refine le_trans (one_div_le_one_div_of_le G (by rw [e24]; exact le_mul_of_one_le_left G.le o)) ?_
    rw [hd]
    gcongr
    exact_mod_cast M0
  have dhigh : d ≤ 1/8 := by
    rw [hd, div_le_iff₀ G]
    have e : (2:ℝ)^(grid neg (q+1)) = 8*2^(grid neg (q+1) - 3) := by rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
    have : ((2^s'+n : ℕ):ℝ) ≤ 2^(grid neg (q+1) - 3) := by exact_mod_cast M1.le
    rw [e]; linarith
  have M2 : 2^s' + n < 2^(grid neg (q+1) - 1) := lt_of_lt_of_le M1 (Nat.pow_le_pow_right (by decide) (by omega))
  refine side_rounds corners k0 k42 M0 M2 fx hd hx c (milli := 9922) (E := 9.922) ?_ (by norm_num) (by norm_num) (by norm_num) (fun r fr hr => ?_) t fun l => ?_
  · have small : ∀ neg : Bool, ∀ k < 43, (4096*(9922 + sideMilli neg k) + 3999)/1000 ≤ 2^30 := by decide +kernel
    simp only [enough, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by omega, small neg (q+1) (by omega)⟩
  · exact sin_near fr ((abs_quarter fr).mpr (by rw [hr]; linarith)) (by rw [hr]; exact dlow) (j := 0) (by omega) (by rw [hr]; norm_num; exact dhigh)
  · obtain ⟨l, m, w⟩ := l
    have hit := mem_skipHits m w
    have := List.all_eq_true.mp pts ⟨0, neg, q+1, grid neg (q+1), 2^s'+n⟩ (by
      refine mem_walk noRing (i := 0) i1 ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1]
      refine List.mem_map.mpr ⟨_, hit, ?_⟩
      simp only [Nat.zero_add]
      rw [show s-1-i = s' by omega])
    exact this

end AsIfReal.Tgamma
