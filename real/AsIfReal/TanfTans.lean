import AsIfReal.TanfGrow

/-!
The powers of the tangent of all angles of a box, from the powers of the angles.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

theorem range_drop (V : ℕ → ℕ) (k m : ℕ) : ((List.range' k m).map V).drop 1 = (List.range' (k+1) (m-1)).map V := by
  cases m with
  | zero => rfl
  | succ m => rw [List.range'_succ, List.map_cons, List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel]

theorem ev_take (z : ℝ) : ∀ (J : ℕ) (l : List ℚ), ev l z = ev (l.take J) z + z^J*ev (l.drop J) z
  | 0, l => by simp [ev]
  | J+1, [] => by simp [ev]
  | J+1, a::l => by
    rw [List.take_succ_cons, List.drop_succ_cons, ev, ev, ev_take z J l]; ring

/-- A shifted coefficient. -/
theorem coef_near {c s : ℕ} {g : ℚ} (h0 : (c:ℚ) ≤ 2^56*g) (h1 : 2^56*g ≤ c+1) : |((c/2^s : ℕ):ℝ) - 2^56*g/2^s| ≤ 2 := by
  have h0 : (c:ℝ) ≤ 2^56*g := by exact_mod_cast h0
  have h1 : 2^56*(g:ℝ) ≤ c+1 := by exact_mod_cast h1
  have p : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have p' : (0:ℝ) < 2^s := by linarith
  have f1 := Nat.cast_div_le (α := ℝ) (m := c) (n := 2^s)
  have f2 : ((c : ℕ) : ℝ) ≤ ((c/2^s*2^s + 2^s : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := c) (b := 2^s) (by positivity)).le
  rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ p'] at f1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f2
  generalize ((c/2^s : ℕ):ℝ) = q at *
  generalize 2^56*(g:ℝ) = G at *
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ p']; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ p']; linarith

theorem seriesF_spec {n N : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ} (hV : Pow n N X 31 (3/4) V) (hX : ∀ i < n, |X i| ≤ 1/4) (st : ℕ) (cs : List ℕ) :
    ∀ (gs : List ℚ) (k m s e acc bias err : ℕ) (g : ℕ → ℤ), rowOk cs gs = true → 31*(7/4:ℝ)^k ≤ e → 1 ≤ k → m = 0 ∨ k + m ≤ N + 1 →
    m ≤ 2*cs.length → Lanes n g acc bias → ∃ (acc' bias' err' : ℕ) (g' : ℕ → ℤ), (∀ f : ℕ → ℕ → ℕ → ℕ → Bool,
      seriesF st cs ((List.range' k m).map V) s e acc bias err f = f acc' bias' err' (s + st*((m+1)/2))) ∧ Lanes n g' acc' bias' ∧
      bias' ≤ bias + cs.sum ∧ err' ≤ err + cs.sum*(e*4^cs.length) ∧ ∀ i < n, |((g' i : ℝ) - g i) - 2^110/2^s*X i^k*ev (gs.take ((m+1)/2)) (X i^2/2^st)| ≤
        ((err':ℝ) - err) + ((m+1)/2 : ℕ)*2^53 := by
  induction cs with
  | nil =>
    intro gs k m s e acc bias err g _ _ _ _ hm hg
    have m0 : m = 0 := by simpa using hm
    subst m0
    exact ⟨acc, bias, err, g, fun f => rfl, hg, by simp, by simp, fun i _ => by simp [ev]⟩
  | cons c cs ih =>
    intro gs k m s e acc bias err g hr he hk hm hl hg
    cases m with
    | zero => exact ⟨acc, bias, err, g, fun f => rfl, hg, by simp, by simp, fun i _ => by simp [ev]⟩
    | succ m =>
      cases gs with
      | nil => simp [rowOk] at hr
      | cons q gs =>
        simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨r0, r1⟩, hr⟩ := hr
        obtain ⟨u, hu, eu⟩ := hV k (by omega)
        have he' : 31*(7/4:ℝ)^(k+2) ≤ ((e*49/16+1 : ℕ) : ℝ) := by
          have : ((e*49 : ℕ) : ℝ) ≤ ((e*49/16*16+16 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := e*49) (b := 16) (by decide)).le
          push_cast at this ⊢
          rw [pow_add]; linarith
        have e2 : 2 ≤ e := by
          have : (31:ℝ)*1 ≤ 31*(7/4:ℝ)^k := by gcongr; exact one_le_pow₀ (by norm_num)
          have : (2:ℝ) ≤ e := by linarith
          exact_mod_cast this
        obtain ⟨acc', bias', err', g', hf, hl', hb, hE, hn⟩ := ih gs (k+2) (m-1) (s+st) (e*49/16+1) (acc + c/2^s*V k) (bias + c/2^s) (err + c/2^s*e)
          _ hr he' (by omega) (by omega) (by rw [List.length_cons] at hl; omega) (hg.add hu (c/2^s))
        have J : (m+1+1)/2 = (m-1+1)/2 + 1 := by omega
        have ab : c/2^s ≤ c := Nat.div_le_self _ _
        have E : err' ≤ err + (c::cs).sum*(e*4^(c::cs).length) := by
          rw [List.sum_cons, List.length_cons, Nat.pow_succ]
          have a1 : c/2^s*e ≤ c*(e*(4^cs.length*4)) := Nat.mul_le_mul ab (Nat.le_mul_of_pos_right _ (by positivity))
          have a2 : cs.sum*((e*49/16+1)*4^cs.length) ≤ cs.sum*(e*(4^cs.length*4)) := by
            refine Nat.mul_le_mul_left _ ?_
            calc (e*49/16+1)*4^cs.length ≤ (e*4)*4^cs.length := Nat.mul_le_mul_right _ (by omega)
              _ = _ := by ring
          rw [Nat.add_mul]; omega
        refine ⟨acc', bias', err', g', fun f => ?_, hl', by rw [List.sum_cons]; omega, E, fun i hi => ?_⟩
        · rw [List.range'_succ, List.map_cons]
          change forceNat (Nat.shiftRight c s) (fun a => forceNat (acc + a*V k) fun acc => forceNat (bias + a) fun bias => forceNat (err + a*e) fun err =>
            forceNat (s+st) fun s => forceNat (e*49/16+1) fun e => seriesF st cs (((List.range' (k+1) m).map V).drop 1) s e acc bias err f) = _
          simp only [forceNat_eq]
          have hs : Nat.shiftRight c s = c/2^s := Nat.shiftRight_eq_div_pow _ _
          rw [hs, range_drop, hf, J]
          congr 1; ring
        · have h1 := hn i hi
          have h2 := eu i hi
          have h3 := coef_near (s := s) r0 r1
          have xk : |X i^k| ≤ 1/4 := by
            rw [abs_pow]
            calc |X i|^k ≤ (1/4)^k := by gcongr; exact hX i hi
              _ ≤ (1/4)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
              _ = _ := by norm_num
          rw [J, List.take_succ_cons, ev]
          have e1 : (2:ℝ)^110/2^(s+st)*X i^(k+2) = 2^110/2^s*X i^k*(X i^2/2^st) := by rw [pow_add, pow_add]; field_simp
          rw [e1] at h1
          generalize ev (gs.take ((m-1+1)/2)) (X i^2/2^st) = r at *
          generalize (m-1+1)/2 = j at *
          have a0 : (0:ℝ) ≤ ((c/2^s : ℕ):ℝ) := Nat.cast_nonneg _
          generalize c/2^s = a at *
          push_cast at h1 ⊢
          have e4 : (2:ℝ)^110/2^s*X i^k*((q:ℝ) + X i^2/2^st*r) = 2^110/2^s*X i^k*(X i^2/2^st)*r + (2^56*q/2^s)*(2^54*X i^k) := by
            rw [show (2:ℝ)^110 = 2^56*2^54 by rw [← pow_add]]; ring
          rw [e4]
          generalize 2^56*(q:ℝ)/2^s = Q at *
          have b1 : |(a:ℝ)*(u i:ℝ) - Q*(2^54*X i^k)| ≤ (a:ℝ)*e + 2^53 := by
            have : (a:ℝ)*(u i:ℝ) - Q*(2^54*X i^k) = (a:ℝ)*((u i:ℝ) - 2^54*X i^k) + ((a:ℝ)-Q)*(2^54*X i^k) := by ring
            rw [this]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) a0
            · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)]
              calc |(a:ℝ)-Q| * (2^54 * |X i^k|) ≤ 2*(2^54*(1/4)) := by gcongr
                _ = _ := by norm_num
          have e3 : (g' i:ℝ) - g i - (2^110/2^s*X i^k*(X i^2/2^st)*r + Q*(2^54*X i^k)) =
              ((g' i:ℝ) - (g i + (a:ℝ)*u i) - 2^110/2^s*X i^k*(X i^2/2^st)*r) + ((a:ℝ)*u i - Q*(2^54*X i^k)) := by ring
          rw [e3]
          refine (abs_add_le _ _).trans ((add_le_add h1 b1).trans (le_of_eq ?_))
          ring

/-! ### All powers -/

/-- The rows from `k` on. -/
def tanFrom (k r : ℕ) : List (List ℕ) := (List.range' k r).map fun k => tanRows.getD (k-1) []

theorem tan_take : ∀ K ≤ 15, tanRows.take K = tanFrom 1 K := by decide +kernel

theorem row_facts {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 15) : rowOk (tanRows.getD (k-1) []) (gp k) = true ∧ (tanRows.getD (k-1) []).length = (15-k)/2+1 ∧
    (tanRows.getD (k-1) []).sum ≤ 2^60 := by
  have h := List.all_eq_true.mp rows_ok.1 (k-1) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, show k-1+1 = k by omega] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem gp_nonneg {l : List ℕ} {g : List ℚ} (h : rowOk l g = true) : ∀ a ∈ g, 0 ≤ a := by
  induction l generalizing g with
  | nil => simpa [rowOk] using h
  | cons t l ih =>
    cases g with
    | nil => simp
    | cons b g =>
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have : (0:ℚ) ≤ t := Nat.cast_nonneg _
        linarith [h.1.1]
      · exact ih h.2 a ha

theorem pow_diff {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) : |a^k - b^k| ≤ k*|a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a^(k+1) - b^(k+1) = (a^k-b^k)*a + b^k*(a-b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |a^k-b^k| * |a| ≤ k*|a-b| * 1 := mul_le_mul ih ha (abs_nonneg _) (by positivity)
    have h2 : |b|^k * |a-b| ≤ 1*|a-b| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hb) (abs_nonneg _)
    push_cast; linarith

/-- `tan` of the angle `x*2^-η`, in units of `2^-η`. -/
noncomputable def tanAt (η : ℕ) (x : ℝ) : ℝ := 2^η*tan (x/2^η)

/-- The words `w.1` hold the powers `y^k`, `y^(k+1)`, ... with the errors `w.2`. -/
def Powers (n : ℕ) (y : ℕ → ℝ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | k, w::l => (∃ u, Holds n u w.1 ∧ ∀ i < n, |(u i : ℝ) - 2^54*y i^k| ≤ (w.2:ℝ)) ∧ Powers n y (k+1) l

theorem tanAt_near {η : ℕ} (hη : 4 ≤ η) {x : ℝ} (hx : |x| ≤ 1/4) : |tanAt η x - x*ev G (x^2/2^(2*η))| ≤ 1/2^92 := by
  have p : (0:ℝ) < 2^η := by positivity
  have p16 : (16:ℝ) ≤ 2^η := by
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hη
  have t := tan_near (h := x/2^η) (by rw [abs_div, abs_of_pos p, div_le_iff₀ p]; linarith)
  unfold tanAt
  have e : 2^η*tan (x/2^η) - x*ev G (x^2/2^(2*η)) = 2^η*(tan (x/2^η) - x/2^η*ev G ((x/2^η)^2)) := by
    rw [show (x/2^η)^2 = x^2/2^(2*η) by rw [div_pow, ← pow_mul, Nat.mul_comm]]; field_simp
  rw [e, abs_mul, abs_of_pos p]
  calc 2^η * |tan (x/2^η) - x/2^η*ev G ((x/2^η)^2)| ≤ 2^η*(|x/2^η|/2^90) := by gcongr
    _ = |x|/2^90 := by rw [abs_div, abs_of_pos p]; field_simp
    _ ≤ (1/4)/2^90 := by gcongr
    _ = _ := by norm_num

theorem evG_bound {x : ℝ} {η : ℕ} (hx : |x| ≤ 1/4) : 0 ≤ ev G (x^2/2^(2*η)) ∧ ev G (x^2/2^(2*η)) ≤ 17/16 := by
  have g : ∀ a ∈ G, (0:ℚ) ≤ a := by decide +kernel
  have z0 : 0 ≤ x^2/2^(2*η) := by positivity
  have z1 : x^2/2^(2*η) ≤ 1/16 := by
    have : x^2 ≤ 1/16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    exact (div_le_self (sq_nonneg x) (one_le_pow₀ (by norm_num))).trans this
  refine ⟨ev_nonneg g z0, (ev_mono g z0 z1).trans ?_⟩
  simp only [ev, G]; norm_num

theorem tanAt_le {η : ℕ} (hη : 4 ≤ η) {x : ℝ} (hx : |x| ≤ 1/4) : |tanAt η x| ≤ 17/16*|x| + 1/2^92 := by
  have a := tanAt_near hη hx
  obtain ⟨g0, g1⟩ := evG_bound (η := η) hx
  have b : |x*ev G (x^2/2^(2*η))| ≤ 17/16*|x| := by
    rw [abs_mul, abs_of_nonneg g0]; nlinarith [abs_nonneg x]
  have := abs_sub_abs_le_abs_sub (tanAt η x) (x*ev G (x^2/2^(2*η)))
  linarith

/-- The error of one power in one lane. -/
theorem power_near {k η J err z s : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 15) (hη : 4 ≤ η) (hs : s = 2*η*J) (hJ : J ≤ 8) {x : ℝ} (hx : |x| ≤ 1/4) {g : ℤ}
    (hz : 2^54*(17/64:ℝ)^k ≤ z) (h : |(g:ℝ) - 2^110*x^k*ev ((gp k).take J) (x^2/2^(2*η))| ≤ (err:ℝ) + (J:ℝ)*2^53) :
    |(near56 g : ℝ) - 2^54*tanAt η x^k| ≤ ((err/2^56 + z/2^s + 4 : ℕ) : ℝ) := by
  have n := near56_near g
  have hg := gp_nonneg (row_facts h1 h2).1
  have z0 : 0 ≤ x^2/2^(2*η) := by positivity
  have x2 : x^2 ≤ 1/16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have p : (0:ℝ) < 2^(2*η) := by positivity
  have δ1 : (1:ℝ)/2^(2*η) ≤ 1 := by rw [div_le_one p]; exact one_le_pow₀ (by norm_num)
  have xk0 : 0 ≤ |x|^k := by positivity
  -- the terms that are missing
  have tail := ev_tail hg (z := x^2/2^(2*η)) (w := 1/16) (δ := 1/2^(2*η)) z0 (by norm_num) (by positivity) δ1 (by
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ p (by positivity)]; nlinarith) J
  have t0 : 0 ≤ (x^2/2^(2*η))^J*ev ((gp k).drop J) (x^2/2^(2*η)) :=
    mul_nonneg (pow_nonneg z0 _) (ev_nonneg (fun a ha => hg a (List.mem_of_mem_drop ha)) z0)
  have T : |2^54*x^k*((x^2/2^(2*η))^J*ev ((gp k).drop J) (x^2/2^(2*η)))| ≤ (z:ℝ)/2^s := by
    rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_pos (by positivity : (0:ℝ) < 2^54), abs_pow]
    calc 2^54*|x|^k*((x^2/2^(2*η))^J*ev ((gp k).drop J) (x^2/2^(2*η))) ≤ 2^54*(1/4)^k*((1/2^(2*η))^J*(17/16)^k) := by
          have h1 : |x|^k ≤ (1/4)^k := pow_le_pow_left₀ (abs_nonneg _) hx k
          have h2 := tail.trans (mul_le_mul_of_nonneg_left (gp_one k) (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 t0 (by positivity)
      _ = 2^54*(17/64)^k/2^s := by
          rw [hs, pow_mul (2:ℝ) (2*η) J, show (17/64:ℝ) = 1/4*(17/16) by norm_num, mul_pow (1/4:ℝ), one_div_pow (2^(2*η)) J]; ring
      _ ≤ _ := by gcongr
  -- the series and the tangent
  have q := tanAt_near hη hx
  obtain ⟨g0, g1⟩ := evG_bound (η := η) hx
  have b1 : |x*ev G (x^2/2^(2*η))| ≤ 1 := by rw [abs_mul, abs_of_nonneg g0]; nlinarith [abs_nonneg x]
  have b2 : |tanAt η x| ≤ 1 := (tanAt_le hη hx).trans (by linarith [show (1:ℝ)/2^92 ≤ 1/4 by norm_num])
  have d := (pow_diff b2 b1 k).trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg k))
  have k15 : (k:ℝ) ≤ 15 := by exact_mod_cast h2
  have d' : |2^54*tanAt η x^k - 2^54*(x*ev G (x^2/2^(2*η)))^k| ≤ 1/4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54)]
    calc 2^54*|tanAt η x^k - (x*ev G (x^2/2^(2*η)))^k| ≤ 2^54*(15*(1/2^92)) := by gcongr; exact d.trans (by gcongr)
      _ ≤ _ := by norm_num
  have e : 2^54*(x*ev G (x^2/2^(2*η)))^k = 2^110*x^k*ev ((gp k).take J) (x^2/2^(2*η))/2^56 +
      2^54*x^k*((x^2/2^(2*η))^J*ev ((gp k).drop J) (x^2/2^(2*η))) := by
    rw [mul_pow, ← ev_gp, ev_take _ J (gp k)]; ring
  have h' : |(g:ℝ)/2^56 - 2^110*x^k*ev ((gp k).take J) (x^2/2^(2*η))/2^56| ≤ (err:ℝ)/2^56 + 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^56)]
    have J8 : (J:ℝ) ≤ 8 := by exact_mod_cast hJ
    calc _ ≤ ((err:ℝ) + 8*2^53)/2^56 := by gcongr; exact h.trans (by gcongr)
      _ = _ := by ring
  have fl (a b : ℕ) : (a:ℝ)/2^b ≤ ((a/2^b : ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : ((a : ℕ) : ℝ) ≤ ((a/2^b*2^b + 2^b : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := a) (b := 2^b) (by positivity)).le
    push_cast at this ⊢; linarith
  have f1 := fl err 56
  have f2 := fl z s
  rw [e] at d'
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize ((err/2^56 : ℕ):ℝ) = a1 at *
  generalize ((z/2^s : ℕ):ℝ) = a2 at *
  generalize 2^54*x^k*((x^2/2^(2*η))^J*ev ((gp k).drop J) (x^2/2^(2*η))) = c1 at *
  generalize 2^110*x^k*ev ((gp k).take J) (x^2/2^(2*η))/2^56 = c2 at *
  generalize 2^54*tanAt η x^k = c3 at *
  have a := abs_le.mp n; have b := abs_le.mp h'; have c := abs_le.mp T; have d := abs_le.mp d'
  rw [abs_le]; constructor <;> linarith

theorem tansF_spec {n N η : ℕ} (hN : N ≤ 15) (hη : 4 ≤ η) {X : ℕ → ℝ} {V : ℕ → ℕ} (hV : Pow n N X 31 (3/4) V) (hX : ∀ i < n, |X i| ≤ 1/4) (r : ℕ) :
    ∀ (k z e : ℕ), 1 ≤ k → k + r ≤ N + 1 → 2^54*(17/64:ℝ)^k ≤ z → 31*(7/4:ℝ)^k ≤ e → z ≤ 2^53 → 4 ≤ e → e ≤ 2^(5+k) →
      ∃ (ws : List (ℕ × ℕ)) (z' : ℕ), ws.length = r ∧
      Powers n (fun i => tanAt η (X i)) k ws ∧ 2^54*(17/64:ℝ)^(k+r) ≤ z' ∧ ∀ f : List (ℕ × ℕ) → ℕ → Bool,
      tansF (ones n) ((2^57-1)*ones n) (2*η) (tanFrom k r) ((List.range' k (N+1-k)).map V) z e f = f ws z' := by
  induction r with
  | zero => intro k z e _ _ hz _ _ _ _; exact ⟨[], z, rfl, trivial, hz, fun f => rfl⟩
  | succ r ih =>
    intro k z e h1 hr hz he z2 e1 e2
    have k15 : k ≤ 15 := by omega
    obtain ⟨r1, r2, r3⟩ := row_facts h1 k15
    obtain ⟨acc, bias, err, g, hf, hl, hb, hE, hn⟩ := seriesF_spec hV hX (2*η) (tanRows.getD (k-1) []) (gp k) k (N+1-k) 0 e 0 0 0 (fun _ => 0) r1 he h1
      (by omega) (by omega) (Lanes.zero n)
    have near : ∀ i < n, |(near56 (g i) : ℝ) - 2^54*tanAt η (X i)^k| ≤ ((err/2^56 + z/2^(0+2*η*((N+1-k+1)/2)) + 4 : ℕ) : ℝ) := fun i hi => by
      have a := hn i hi
      refine power_near h1 (by omega) hη (Nat.zero_add _) (by omega) (hX i hi) hz ?_
      rw [pow_zero, div_one, Int.cast_zero, sub_zero, Nat.cast_zero, sub_zero] at a
      exact a
    have E : err/2^56 ≤ 2^40 := by
      have p1 : e*4^(tanRows.getD (k-1) []).length ≤ 2^20*4^8 :=
        Nat.mul_le_mul (e2.trans (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))
      have p2 := hE.trans (Nat.add_le_add_left (Nat.mul_le_mul r3 p1) 0)
      exact (Nat.div_le_div_right p2).trans (by decide)
    have Z : z/2^(0+2*η*((N+1-k+1)/2)) ≤ 2^53 := (Nat.div_le_self _ _).trans z2
    have small : ∀ i < n, |near56 (g i)| ≤ 2^55 := fun i hi => by
      have a := near i hi
      have b : |2^54*tanAt η (X i)^k| ≤ 2^54 := by
        have : |tanAt η (X i)| ≤ 1 := (tanAt_le hη (hX i hi)).trans (by linarith [hX i hi, show (1:ℝ)/2^92 ≤ 1/4 by norm_num])
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54), abs_pow]
        have := pow_le_one₀ (n := k) (abs_nonneg _) this
        linarith
      have c : ((err/2^56 + z/2^(0+2*η*((N+1-k+1)/2)) + 4 : ℕ) : ℝ) ≤ ((2^40+2^53+4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have d := abs_sub_abs_le_abs_sub (near56 (g i) : ℝ) (2^54*tanAt η (X i)^k)
      have : |(near56 (g i) : ℝ)| ≤ 2^55 := by
        exact (sub_le_iff_le_add.mp (d.trans (a.trans c))).trans ((add_le_add le_rfl b).trans (by norm_num))
      exact_mod_cast this
    obtain ⟨w, hw, fw⟩ := roundF_spec hl (by omega) small
    have z3 : 2^54*(17/64:ℝ)^(k+1) ≤ ((z*17/64+1 : ℕ) : ℝ) := by
      have : ((z*17 : ℕ) : ℝ) ≤ ((z*17/64*64+64 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := z*17) (b := 64) (by decide)).le
      rw [pow_succ (17/64:ℝ)]
      generalize (17/64:ℝ)^k = Q at *
      push_cast at this ⊢
      linarith
    have e3 : 31*(7/4:ℝ)^(k+1) ≤ ((e*7/4+1 : ℕ) : ℝ) := by
      have : ((e*7 : ℕ) : ℝ) ≤ ((e*7/4*4+4 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_div_mul_add (a := e*7) (b := 4) (by decide)).le
      rw [pow_succ (7/4:ℝ)]
      generalize (7/4:ℝ)^k = Q at *
      push_cast at this ⊢
      linarith
    obtain ⟨ws, z', len, hp, hz', hf'⟩ := ih (k+1) (z*17/64+1) (e*7/4+1) (by omega) (by omega) z3 e3 (by omega) (by omega)
      (by rw [← Nat.add_assoc, Nat.pow_succ]; omega)
    refine ⟨(w, err/2^56 + z/2^(0+2*η*((N+1-k+1)/2)) + 4)::ws, z', by rw [List.length_cons, len], ⟨⟨_, hw, near⟩, hp⟩, by rw [show k+(r+1) = k+1+r by omega]; exact hz',
      fun f => ?_⟩
    have cons : tanFrom k (r+1) = tanRows.getD (k-1) []::tanFrom (k+1) r := by unfold tanFrom; rw [List.range'_succ, List.map_cons]
    rw [cons]
    change seriesF (2*η) (tanRows.getD (k-1) []) ((List.range' k (N+1-k)).map V) 0 e 0 0 0 (fun acc bias err s => roundF (ones n) ((2^57-1)*ones n) acc bias fun w =>
      forceNat (Nat.shiftRight err 56 + Nat.shiftRight z s + 4) fun d => forceNat (z*17/64+1) fun z => forceNat (e*7/4+1) fun e =>
      tansF (ones n) ((2^57-1)*ones n) (2*η) (tanFrom (k+1) r) (((List.range' k (N+1-k)).map V).drop 1) z e fun l z => f ((w, d)::l) z) = _
    rw [hf, fw]
    simp only [forceNat_eq]
    have s1 : Nat.shiftRight err 56 = err/2^56 := Nat.shiftRight_eq_div_pow _ _
    have s2 : Nat.shiftRight z (0+2*η*((N+1-k+1)/2)) = z/2^(0+2*η*((N+1-k+1)/2)) := Nat.shiftRight_eq_div_pow _ _
    rw [range_drop, show N+1-k-1 = N+1-(k+1) by omega, hf', s1, s2]

end AsIfReal.Tanf
