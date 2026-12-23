import AsIfReal.TrigBin
import AsIfReal.TrigLevel
import AsIfReal.TrigRound
import AsIf.MathCore.SinfSmall

/-!
`sinf` and `cosf` for `2^-12 ≤ x < π/4`, where the reduction returns `(x, 0)`: from a checked binade
of the sweep, the point checks of the inputs it lists, and the error of the core.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.Sinf AsIf.Sincos AsIf.MathCore AsIf.EFT.Lane AsIfReal AsIfReal.Softsign Real

set_option maxRecDepth 10000

/-! ### From far to rounded -/

theorem mu_cut (i : ℕ) : mu i = 2^80 * cut i := by
  unfold mu cut; field_simp

theorem nearest_move {V Y δ : ℝ} {w : W} (N : Nearest V w) (near : |V - Y| ≤ δ) (far : ∀ i, δ < |Y - cut i|) :
    Nearest Y w := by
  refine ⟨N.1, fun i hi => ?_⟩
  rw [N.2 i hi]
  have f := far i
  have near := abs_le.mp near
  rcases lt_abs.mp f with f | f
  · exact ⟨fun _ => .inl (by linarith), fun _ => .inl (by linarith)⟩
  · constructor <;> rintro (c | c)
    · linarith
    · linarith [c.1]
    · linarith
    · linarith [c.1]

/-- **A computed value near a far one rounds the same.** -/
theorem rounds_far {D : ℕ → ℕ} {y V : ℝ} {w : W} (far : Far D y) (big : 1/2^37 ≤ |y|) (R : V ≠ 0 → Rounds V w)
    (err : ∀ j, 2^80 * |y| ≤ (2:ℝ)^(80 - j) → |V - y| ≤ D j / 2^80) : Rounds y w := by
  obtain ⟨j, hj, hf⟩ := far
  have e := err j hj
  set δ : ℝ := D j / 2^80
  have f0 (i : ℕ) : δ < |(|y| - cut i)| := by
    have := hf i
    rw [mu_cut, show 2^80 * cut i - 2^80 * |y| = 2^80 * (cut i - |y|) by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2^80), abs_sub_comm] at this
    unfold δ; rw [div_lt_iff₀ (by norm_num)]; linarith
  have c0 : cut 0 = 1/2^150 := by
    unfold cut; rw [show mid 0 = 1 by decide]; norm_num
  have yd : δ < |y| := by
    have := f0 0
    rw [c0, abs_of_pos (by linarith [show (1:ℝ)/2^150 < 1/2^37 by norm_num])] at this
    have : (0:ℝ) < 1/2^150 := by norm_num
    linarith
  rcases lt_or_gt_of_ne (show y ≠ 0 by intro z; rw [z, abs_zero] at big; linarith [show (0:ℝ) < 1/2^37 by norm_num]) with n | p
  · rw [abs_of_neg n] at yd f0
    have Vn : V < 0 := by rw [abs_le] at e; linarith
    rcases R Vn.ne with ⟨Vp, -⟩ | ⟨-, w31, N⟩
    · linarith
    · refine .inr ⟨n, w31, nearest_move N (by rw [show -V - -y = -(V - y) by ring, abs_neg]; exact e) f0⟩
  · rw [abs_of_pos p] at yd f0
    have Vp : 0 < V := by rw [abs_le] at e; linarith
    rcases R Vp.ne' with ⟨-, N⟩ | ⟨Vn, -⟩
    · exact .inl ⟨p, nearest_move N e f0⟩
    · linarith

/-! ### One binade of the small layout -/

/-- **The sweep of one binade** in the layout for small exponents. -/
theorem tr_info {e Δ E : ℕ} {ch : ℕ → Layout × Piece}
    (ok : ∀ c < 4, trShape e c (ch c).1 (ch c).2 = true ∧ layoutOk (ch c).1 (ch c).2 Δ E = true ∧
      pieceOk (goodClass Δ E errD) (ch c).2 = true)
    {M : ℕ} (h1 : 2^23 ≤ M) (h2 : M < 2^24) :
    Info errD ((M - 2^23) / 256 ∈ (ch ((M - 2^23) / 64 % 4)).2.cos.unstable)
        ((M - 2^23) / 256 ∈ (ch ((M - 2^23) / 64 % 4)).2.cos.excAt ((M - 2^23) % 64)) (Real.cos ((M : ℝ) * 2^e / 2^330)) ∧
    Info errD ((M - 2^23) / 256 ∈ (ch ((M - 2^23) / 64 % 4)).2.sin.unstable)
        ((M - 2^23) / 256 ∈ (ch ((M - 2^23) / 64 % 4)).2.sin.excAt ((M - 2^23) % 64)) (Real.sin ((M : ℝ) * 2^e / 2^330)) := by
  obtain ⟨sh, lay, pk⟩ := ok ((M - 2^23) / 64 % 4) (Nat.mod_lt _ (by norm_num))
  generalize ch ((M - 2^23) / 64 % 4) = C at sh lay pk ⊢
  obtain ⟨L, p⟩ := C
  simp only [trShape, Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨⟨⟨⟨⟨se, sm⟩, ss⟩, sd⟩, sn⟩, sw⟩ := sh
  refine layout_info lay pk (i := (M - 2^23) / 256) (k := (M - 2^23) % 64) ?_ ?_ ?_
  · rw [sw]; omega
  · rw [sn]; omega
  · rw [se, sm, ss, sd]
    have : 2^23 + 64 * ((M - 2^23) / 64 % 4) + (M - 2^23) / 256 * 256 + (M - 2^23) % 64 * 1 = M := by omega
    rw [this]

/-! ### The small range -/

theorem fin_word {a : W} (ha : a.toNat < 0x7f800000) : finite a := by unfold finite; rw [F_sign, F_inf]; omega

theorem pos_real {a : W} (ha : a.toNat < 2^31) : real a = (Grid.value F.n a.toNat : ℝ)/2^149 := by
  unfold real
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt ha]; push_cast; rfl

theorem pos_order {a b : W} (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) : real a ≤ real b ↔ a.toNat ≤ b.toNat := by
  rw [pos_real ha, pos_real hb, div_le_div_iff_of_pos_right (by positivity), ← value_le]
  exact_mod_cast Iff.rfl

set_option exponentiation.threshold 1000 in
theorem real_angle {a : W} (lo : 2^23 ≤ a.toNat) (hi : a.toNat < 2^31) : real a = (angleOf a : ℝ)/2^330 := by
  rw [pos_real hi, value_fields lo]
  unfold angleOf
  obtain ⟨q, hq⟩ : ∃ q, a.toNat / 2^23 = q := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by omega
  rw [hq]
  have : (2:ℝ)^(q + 180) = 2^(q - 1) * 2^181 := by
    rw [← pow_add]; congr 1; omega
  push_cast; rw [this, div_eq_div_iff (by positivity) (by positivity)]; ring

theorem small_bounds {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb) :
    1/2^12 ≤ real a ∧ real a ≤ 79/100 := by
  have hm : real 0x39800000#32 = 1/2^12 := by
    unfold real; rw [show val 0x39800000#32 = 2^137 by decide +kernel]; norm_num
  have ht : real 0x3f490fda#32 ≤ 79/100 := by
    unfold real; rw [show val 0x3f490fda#32 = 0xc90fda * 2^125 by decide +kernel]; norm_num
  exact ⟨hm ▸ (pos_order (by decide) (by omega)).mpr lo,
    le_trans ((pos_order (b := 0x3f490fda#32) (by omega) (by decide)).mpr (show a.toNat ≤ 0x3f490fda by omega)) ht⟩

theorem small_pos {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb) :
    0 < Real.sin (real a) ∧ 0 < Real.cos (real a) := by
  obtain ⟨b1, b2⟩ := small_bounds lo hi
  have t0 : 0 < real a := lt_of_lt_of_le (by norm_num) b1
  exact ⟨sin_pos_of_pos_of_lt_pi t0 (by linarith [pi_gt_three]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩⟩

/-- **Far values of the small range round correctly.** -/
theorem small_far {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb) :
    (Far errD (Real.sin (real a)) → Nearest (Real.sin (real a)) (sinMag a)) ∧
    (Far errD (Real.cos (real a)) → Nearest (Real.cos (real a)) (cosMag a)) := by
  obtain ⟨b1, b2⟩ := small_bounds lo hi
  obtain ⟨sp, cp⟩ := small_pos lo hi
  have fa : finite a := fin_word (by omega)
  have z : real 0#32 = 0 := by unfold real; rw [show val 0#32 = 0 by decide +kernel]; norm_num
  have d : dv ⟨a, 0#32⟩ = real a := by unfold dv; rw [z, add_zero]
  have o : Ok ⟨a, 0#32⟩ := ⟨fa, fin_word (a := 0#32) (by decide), by rw [z, abs_zero]; positivity⟩
  have t0 : 0 < real a := lt_of_lt_of_le (by norm_num) b1
  have t1 : |real a| ≤ 79/100 := by rw [abs_of_pos t0]; exact b2
  have big : 1/2^37 ≤ |Real.sin (real a)| := by
    have := t_le_sin t1
    rw [abs_of_pos t0] at this
    linarith
  have bigc : 1/2^37 ≤ |Real.cos (real a)| := by
    have := one_sub_sq_div_two_le_cos (x := real a)
    rw [abs_of_pos cp]; nlinarith
  obtain ⟨o1, o2, e1, e2⟩ := level_err o t1 (by rw [d, _root_.sub_self, abs_zero]; positivity) big
  constructor
  · intro far
    have R := rounds_far far big (fun ne => nearest_sum o1.hi o1.lo ne) e1
    rw [← sinMag_small hi] at R
    rcases R with ⟨-, N⟩ | ⟨n, -⟩
    · exact N
    · linarith
  · intro far
    have R := rounds_far far bigc (fun ne => nearest_sum o2.hi o2.lo ne) e2
    rw [← cosMag_small hi] at R
    rcases R with ⟨-, N⟩ | ⟨n, -⟩
    · exact N
    · linarith

/-- **A point check of the small range.** -/
theorem small_point {cos : Bool} {a y : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb)
    (h : smallPoint cos a y = true) : cond cos (cosMag a) (sinMag a) = y ∧ Nearest (trig cos (real a)) y := by
  obtain ⟨e, r⟩ := smallPoint_sound (fin_word (by omega)) h
  have N := round_sound r
  rw [← real_angle (by omega) (by omega)] at N
  obtain ⟨sp, cp⟩ := small_pos lo hi
  cases cos
  · simp only [trig, Bool.false_eq_true, ↓reduceIte] at N
    rw [abs_of_pos sp] at N
    exact ⟨by rw [Bool.cond_false, sinMag_small hi]; exact e, N⟩
  · simp only [trig, ↓reduceIte] at N
    rw [abs_of_pos cp] at N
    exact ⟨by rw [Bool.cond_true, cosMag_small hi]; exact e, N⟩

theorem mem_lookup {l : List (ℕ × List ℕ)} {j i : ℕ} (h : i ∈ (l.lookup j).getD []) :
    ∃ e ∈ l, e.1 = j ∧ i ∈ e.2 := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨k, b⟩ := e
    by_cases hj : j = k
    · subst hj
      simp only [List.lookup, BEq.rfl, Option.getD_some] at h
      exact ⟨(j, b), List.mem_cons_self .., rfl, h⟩
    · simp only [List.lookup] at h
      rw [beq_false_of_ne hj] at h
      obtain ⟨f, hf, h1, h2⟩ := ih h
      exact ⟨f, List.mem_cons_of_mem _ hf, h1, h2⟩

theorem cover_of {ex : ℕ} {L : Layout} {p : Piece} {sp cp : List W} (h : coverOk ex L p sp cp = true)
    {i k : ℕ} (hk : k < p.n) (lt : (wordOf ex (L.m0 + i*L.step + k*L.d)).toNat < 0x3f490fdb) :
    (i ∈ p.sin.unstable ∨ i ∈ p.cos.unstable →
      (wordOf ex (L.m0 + i*L.step + k*L.d) ∈ sp ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ sinHard) ∧
      (wordOf ex (L.m0 + i*L.step + k*L.d) ∈ cp ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ cosHard)) ∧
    (i ∈ p.sin.excAt k → wordOf ex (L.m0 + i*L.step + k*L.d) ∈ sp ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ sinHard) ∧
    (i ∈ p.cos.excAt k → wordOf ex (L.m0 + i*L.step + k*L.d) ∈ cp ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ cosHard) := by
  unfold coverOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true, List.contains_iff_mem,
    List.mem_append, List.mem_range] at h
  obtain ⟨⟨hs, hc⟩, hu⟩ := h
  have pick (pts hard : List W) (q : (0x3f490fdb ≤ (wordOf ex (L.m0 + i*L.step + k*L.d)).toNat ∨
      wordOf ex (L.m0 + i*L.step + k*L.d) ∈ pts) ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ hard) :
      wordOf ex (L.m0 + i*L.step + k*L.d) ∈ pts ∨ wordOf ex (L.m0 + i*L.step + k*L.d) ∈ hard := by
    rcases q with (q | q) | q
    · omega
    · exact .inl q
    · exact .inr q
  refine ⟨fun u => ⟨pick _ _ (hu i u k hk).1, pick _ _ (hu i u k hk).2⟩, fun m => ?_, fun m => ?_⟩
  · obtain ⟨e, he, e1, e2⟩ := mem_lookup m
    have := hs e he i e2
    rw [e1] at this
    exact pick _ _ this
  · obtain ⟨e, he, e1, e2⟩ := mem_lookup m
    have := hc e he i e2
    rw [e1] at this
    exact pick _ _ this

/-- **One binade of the small range**, from its sweep, its cover and its point checks. -/
theorem small_bin {ex Δ E : ℕ} {ch : ℕ → Layout × Piece} {sinPts cosPts : List (W × W)}
    (ok : ∀ c < 4, trShape (ex + 180) c (ch c).1 (ch c).2 = true ∧ layoutOk (ch c).1 (ch c).2 Δ E = true ∧
      pieceOk (goodClass Δ E errD) (ch c).2 = true)
    (cov : ∀ c < 4, coverOk ex (ch c).1 (ch c).2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true)
    (sp : ∀ q ∈ sinPts, smallPoint false q.1 q.2 = true) (cp : ∀ q ∈ cosPts, smallPoint true q.1 q.2 = true)
    {a : W} (hx : a.toNat / 2^23 = ex) (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f490fdb) :
    (a ∉ sinHard → Nearest (Real.sin (real a)) (sinMag a)) ∧
    (a ∉ cosHard → Nearest (Real.cos (real a)) (cosMag a)) := by
  have ra : real a = ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) * 2^(ex+180) / 2^330 := by
    rw [real_angle (by omega) (by omega)]; unfold angleOf; rw [hx]; push_cast; rfl
  obtain ⟨ic, is⟩ := tr_info ok (M := 2^23 + a.toNat % 2^23) (by omega) (by omega)
  rw [← ra] at ic is
  have c4 : (2^23 + a.toNat % 2^23 - 2^23) / 64 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨sh, -, -⟩ := ok _ c4
  simp only [trShape, Bool.and_eq_true, beq_iff_eq] at sh
  obtain ⟨⟨⟨⟨⟨-, sm⟩, ss⟩, sd⟩, sn⟩, -⟩ := sh
  have wM : wordOf ex ((ch ((2^23 + a.toNat % 2^23 - 2^23) / 64 % 4)).1.m0 +
      (2^23 + a.toNat % 2^23 - 2^23) / 256 * (ch ((2^23 + a.toNat % 2^23 - 2^23) / 64 % 4)).1.step +
      (2^23 + a.toNat % 2^23 - 2^23) % 64 * (ch ((2^23 + a.toNat % 2^23 - 2^23) / 64 % 4)).1.d) = a := by
    rw [sm, ss, sd]
    unfold wordOf; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  have cv := cover_of (cov _ c4) (i := (2^23 + a.toNat % 2^23 - 2^23) / 256)
    (k := (2^23 + a.toNat % 2^23 - 2^23) % 64) (by rw [sn]; omega) (by rw [wM]; exact hi)
  rw [wM] at cv
  have ptS (m : a ∈ sinPts.map Prod.fst ∨ a ∈ sinHard) (soft : a ∉ sinHard) :
      Nearest (Real.sin (real a)) (sinMag a) := by
    obtain ⟨q, hq, e⟩ := List.mem_map.mp (m.resolve_right soft)
    obtain ⟨y1, y2⟩ := small_point (cos := false) lo hi (e ▸ sp q hq)
    rw [Bool.cond_false] at y1
    simp only [trig, Bool.false_eq_true, ↓reduceIte] at y2
    rwa [y1]
  have ptC (m : a ∈ cosPts.map Prod.fst ∨ a ∈ cosHard) (soft : a ∉ cosHard) :
      Nearest (Real.cos (real a)) (cosMag a) := by
    obtain ⟨q, hq, e⟩ := List.mem_map.mp (m.resolve_right soft)
    obtain ⟨y1, y2⟩ := small_point (cos := true) lo hi (e ▸ cp q hq)
    rw [Bool.cond_true] at y1
    simp only [trig, ↓reduceIte] at y2
    rwa [y1]
  obtain ⟨fs, fc⟩ := small_far lo hi
  constructor
  · intro soft
    rcases is with u | ⟨-, e | f⟩
    · exact ptS (cv.1 (.inl u)).1 soft
    · exact ptS (cv.2.1 e) soft
    · exact fs f
  · intro soft
    rcases ic with u | ⟨-, e | f⟩
    · exact ptC (cv.1 (.inr u)).2 soft
    · exact ptC (cv.2.2 e) soft
    · exact fc f

end AsIfReal.Trig
