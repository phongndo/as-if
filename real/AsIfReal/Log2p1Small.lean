import AsIfReal.Log2p1Tiny
import AsIfReal.Log2p1Series
import AsIf.MathCore.Log2p1SmallNear
import AsIf.MathCore.Log2p1All
import AsIf.MathCore.Log2p1Main

/-!
The branch `2^-51 ≤ |x| ≤ 1/8` of `as_if_log2p1f_cr`. The three analyses of `Log2p1SmallNear` put the pair of
the C code within `errB k` of `log2 (1+x)` for `|x| ≤ 2^(1-k)`; the sweeps of `Log2p1All` then round it.
-/

namespace AsIfReal.Log2p1
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real Softsign
open AsIf.Log2p1 (smallC smallRound p1C p2C resC small_split a1_near a2_near b_near pairU rangeA1 rangeA2 rangeB
  coefA1 log2eDF wordOf hardWords skip_sound smallClear clear_allP clear_allN skips_all needOf)
open AsIf.Model (Within)
open AsIfReal.Erf (ev ev_int piece_nearest inside_nearest)
open AsIf.Erf (Piece Band chain chain_spec inside)

set_option maxRecDepth 100000

/-! ### The analyses in real numbers -/

theorem unit_real : ((AsIf.Model.unit : ℚ) : ℝ) = 2^160 := by
  rw [show AsIf.Model.unit = 2^160 from rfl]; norm_num

theorem within_real {q : ℚ} {r : ℕ} (h : Within (q*AsIf.Model.unit) (r:ℚ)) : |(q:ℝ)| ≤ r/2^160 := by
  have := AsIfReal.cast_within h
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_natCast] at this
  rw [le_div_iff₀ (by positivity)]; exact this

theorem inside_of {w : W} (fw : finite w) {c : ℤ} {r : ℕ} (h : |real w - (c:ℝ)/2^160| ≤ (r:ℝ)/2^160) :
    finite w ∧ Within (Real32.rv w*AsIf.Model.unit - c) (r:ℚ) := by
  refine ⟨fw, ?_⟩
  have e : ((Real32.rv w*AsIf.Model.unit - c : ℚ) : ℝ) = (real w - c/2^160)*2^160 := by
    rw [Rat.cast_sub, Rat.cast_mul, unit_real, AsIfReal.real_rv, Rat.cast_intCast]; field_simp
  have : |((Real32.rv w*AsIf.Model.unit - c : ℚ) : ℝ)| ≤ ((r:ℚ):ℝ) := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_natCast, ← le_div_iff₀ (by positivity)]
    exact h
  rw [abs_le] at this
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem pair_real (h l : W) : ((pairU h l : ℤ) : ℝ)/2^160 = real h + real l := by
  unfold pairU real; push_cast; field_simp; ring

theorem c3_eq : real 0x3eaaaaab#32 + real 0xb22aaaab#32 = 237874615450993102234614290203348939946590208/2^149 := by
  rw [← pair_real, show pairU 0x3eaaaaab#32 0xb22aaaab#32 = 237874615450993102234614290203348939946590208*2^11 by
    decide +kernel]
  push_cast; ring

theorem c2_eq : real 0xbf000000#32 + real 0x00000000#32 = -1/2 := by
  rw [← pair_real, show pairU 0xbf000000#32 0x00000000#32 = -2^159 by decide +kernel]
  push_cast; ring

/-- A pair near `-c/2^160` in the form of `a1_near`, as an input of the next analysis. -/
theorem shift_within {a : W} {c : ℤ} {r : ℕ}
    (h : Within ((Real32.rv a + (c:ℚ)/AsIf.Model.unit)*AsIf.Model.unit) (r:ℚ)) :
    Within (Real32.rv a*AsIf.Model.unit - ((-c : ℤ) : ℚ)) (r:ℚ) := by
  have e : (Real32.rv a + (c:ℚ)/AsIf.Model.unit)*AsIf.Model.unit = Real32.rv a*AsIf.Model.unit - ((-c : ℤ) : ℚ) := by
    rw [show AsIf.Model.unit = 2^160 from rfl]; push_cast; field_simp; ring
  rwa [← e]

/-- The error bound of the branch for `|x| ≤ 2^(1-k)`. -/
noncomputable def errB (k : ℕ) : ℝ := 1/2^(42+k) + 1000/2^(60+k) + 7/2^(42+2*k)

/-- **The pair of the C code** is `log2 (1+x)` up to `errB k`, for `|x| ≤ 2^(1-k)`. -/
theorem value_near {w : W} (fw : finite w) {k : ℕ} (k1 : 4 ≤ k) (k2 : k ≤ 51) (hx : |real w| ≤ 2/2^k) :
    finite (smallC w).hi ∧ finite (smallC w).lo ∧ |dv (smallC w) - log (1 + real w)/log 2| ≤ errB k := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1/(2:ℝ)^k := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t16 : t ≤ 1/16 := by
    rw [ht]; gcongr
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) k1
  have hx : |real w| ≤ 2*t := by rw [ht]; rw [show (2:ℝ)/2^k = 2*(1/2^k) by ring] at hx; exact hx
  have x8 : |real w| ≤ 1/8 := by linarith
  -- The first part.
  have w1 : finite w ∧ Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^157:ℕ):ℚ) :=
    inside_of fw (by push_cast; rw [zero_div, _root_.sub_zero]; linarith)
  have I1 : LogTools.Inside [w] rangeA1 := by
    show (finite w ∧ Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^157:ℕ):ℚ)) ∧ True
    exact ⟨w1, trivial⟩
  obtain ⟨fa, fb, ra, rb, ga⟩ := a1_near I1
  rw [small_split]
  generalize p1C w = p at fa fb ra rb ga
  obtain ⟨a, b⟩ := p
  dsimp only at fa fb ra rb ga
  -- The second part.
  have I2 : LogTools.Inside [w, a, b] rangeA2 := by
    show (finite w ∧ Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^157:ℕ):ℚ)) ∧
      (finite a ∧ Within (Real32.rv a*AsIf.Model.unit - ((-2^158:ℤ):ℚ)) ((2^155:ℕ):ℚ)) ∧
      (finite b ∧ Within (Real32.rv b*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^135:ℕ):ℚ)) ∧ True
    refine ⟨w1, ⟨fa, shift_within ra⟩, ⟨fb, ?_⟩, trivial⟩
    rw [Int.cast_zero, _root_.sub_zero]; exact rb
  obtain ⟨fc, fd, rc, rd, gc⟩ := a2_near I2
  generalize p2C w ⟨a, b⟩ = p at fc fd rc rd gc
  obtain ⟨c, d⟩ := p
  dsimp only at fc fd rc rd gc
  -- The last part.
  have two : ((2^(161-k) : ℕ) : ℝ)/2^160 = 2*t := by
    push_cast
    rw [ht, show (2:ℝ)^160 = 2^(161-k)*2^k/2 by rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num]
    field_simp
  have I3 : LogTools.Inside [w, c, d] (rangeB k) := by
    show (finite w ∧ Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^(161-k):ℕ):ℚ)) ∧
      (finite c ∧ Within (Real32.rv c*AsIf.Model.unit - ((-2^159:ℤ):ℚ)) ((2^156:ℕ):ℚ)) ∧
      (finite d ∧ Within (Real32.rv d*AsIf.Model.unit - ((0:ℤ):ℚ)) ((2^136:ℕ):ℚ)) ∧ True
    refine ⟨inside_of fw ?_, ⟨fc, shift_within rc⟩, ⟨fd, ?_⟩, trivial⟩
    · rw [two, Int.cast_zero, zero_div, _root_.sub_zero]; exact hx
    · rw [Int.cast_zero, _root_.sub_zero]; exact rd
  obtain ⟨fh, fl, gV⟩ := b_near k1 k2 I3
  refine ⟨fh, fl, ?_⟩
  generalize resC w ⟨c, d⟩ = r at fh fl gV
  -- Real numbers.
  have ga := within_real ga
  have gc := within_real gc
  have gV := within_real gV
  have rc := within_real rc
  have rd := within_real rd
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Logf.ln_series,
    AsIfReal.real_rv, unit_real, pair_real] at ga gc gV rc rd
  rw [c3_eq, c2_eq] at gc
  rw [show ((2^(118-k) : ℕ) : ℝ)/2^160 = t/2^42 by
    push_cast
    rw [ht, show (2:ℝ)^160 = 2^(118-k)*2^k*2^42 by rw [← pow_add, ← pow_add]; congr 1; omega]
    field_simp] at gV
  rw [show ((2^120 : ℕ) : ℝ)/2^160 = 1/2^40 by norm_num] at ga
  rw [show ((2^115 : ℕ) : ℝ)/2^160 = 1/2^45 by norm_num] at gc
  rw [show ((2^156 : ℕ) : ℝ)/2^160 = 1/2^4 by norm_num, show ((2^159 : ℤ) : ℝ)/2^160 = 1/2 by norm_num] at rc
  rw [show ((2^136 : ℕ) : ℝ)/2^160 = 1/2^24 by norm_num] at rd
  have dvr : dv r = real r.hi + real r.lo := rfl
  rw [← dvr] at gV
  generalize real w = x at *
  have cp := cpoly_near x8
  generalize Log.poly coefA1 x = P at *
  have L := stored_near.2.2.2
  have dvL : dv log2eDF = real 0x3fb8aa3b#32 + real 0x32a57060#32 := rfl
  rw [dvL] at L
  generalize real 0x3fb8aa3b#32 + real 0x32a57060#32 = Lc at *
  obtain ⟨K1, K2⟩ := inv_bounds
  have l2 := Log2.log2_low
  have L0 : 0 < log 2 := by linarith
  rw [show log (1+x)/log 2 = log (1+x)*(1/log 2) by ring]
  generalize 1/log 2 = K at *
  generalize log (1+x) = Y at *
  generalize dv r = V at *
  -- The bounds.
  have xa := abs_nonneg x
  have xx : x^2 ≤ 4*t^2 := by
    rw [← sq_abs]; nlinarith
  have x64 : x^2 ≤ 1/64 := by rw [← sq_abs]; nlinarith
  have x0 : 0 ≤ x^2 := sq_nonneg x
  have Cp : |real c + real d| ≤ 5626/10000 := by
    have := abs_add_le (real c + 1/2) (real d)
    rw [show real c + 1/2 + real d = real c + real d + 1/2 by ring] at this
    have := abs_le.mp rc
    have := abs_le.mp rd
    have := abs_le.mp (show |real c + real d + 1/2| ≤ 1/2^4 + 1/2^24 by linarith)
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have C' : |x + x*x*(real c + real d)| ≤ 2*t + x^2*(5626/10000) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, ← abs_mul, show x*x = x^2 by ring, abs_of_nonneg x0]
    have := mul_le_mul_of_nonneg_left Cp x0
    linarith
  have e2 : |(x + x*x*(real c + real d))*(Lc - K)| ≤ (2*t + x^2*(5626/10000))*(500/2^60) := by
    rw [abs_mul]; exact mul_le_mul C' L (abs_nonneg _) (by positivity)
  have G : |x^2*((real c + real d - (((real a + real b)*x + 237874615450993102234614290203348939946590208/2^149)*x
      + -1/2)) + x^2*(real a + real b - P))| ≤ x^2*(3/2/2^45) := by
    rw [abs_mul, abs_of_nonneg x0]
    apply mul_le_mul_of_nonneg_left _ x0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg x0]
    have := mul_le_mul_of_nonneg_left ga x0
    have : x^2*(1/2^40) ≤ 1/64*(1/2^40) := by gcongr
    have : (1:ℝ)/2^45 + 1/64*(1/2^40) ≤ 3/2/2^45 := by norm_num
    linarith
  have e3 : |K*(x + x*x*(real c + real d) - (x + x^2*((P*x +
      237874615450993102234614290203348939946590208/2^149)*x - 1/2)))| ≤ 1.4427*(x^2*(3/2/2^45)) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    rw [show x + x*x*(real c + real d) - (x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2))
      = x^2*((real c + real d - (((real a + real b)*x + 237874615450993102234614290203348939946590208/2^149)*x
      + -1/2)) + x^2*(real a + real b - P)) by ring]
    exact mul_le_mul K2 G (abs_nonneg _) (by norm_num)
  have e4 : |K*(x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2) - Y)| ≤
      1.4427*(x^2*(7/10/2^42)) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul K2 cp (abs_nonneg _) (by norm_num)
  have s1 := abs_add_le (V - (x + x*x*(real c + real d))*Lc) ((x + x*x*(real c + real d))*(Lc - K))
  have s2 := abs_add_le (V - (x + x*x*(real c + real d))*Lc + (x + x*x*(real c + real d))*(Lc - K))
    (K*(x + x*x*(real c + real d) - (x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2))))
  have s3 := abs_add_le (V - (x + x*x*(real c + real d))*Lc + (x + x*x*(real c + real d))*(Lc - K) +
    K*(x + x*x*(real c + real d) - (x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2))))
    (K*(x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2) - Y))
  rw [show V - (x + x*x*(real c + real d))*Lc + (x + x*x*(real c + real d))*(Lc - K) +
    K*(x + x*x*(real c + real d) - (x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2))) +
    K*(x + x^2*((P*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2) - Y) = V - Y*K by ring] at s3
  have eB : errB k = t/2^42 + 1000*t/2^60 + 7*t^2/2^42 := by
    unfold errB; rw [ht]; simp only [pow_add, pow_mul']; field_simp
  rw [eB]
  linarith

theorem errB_eq {k : ℕ} : errB k = 1/2^k/2^42 + 1000*(1/2^k)/2^60 + 7*(1/2^k)^2/2^42 := by
  unfold errB; simp only [pow_add, pow_mul']; field_simp

/-- The room of the sweeps holds `errB` and the error `2^-(39+g)` of their polynomial. -/
theorem room_ok {k : ℕ} (k1 : 4 ≤ k) (k2 : k ≤ 51) :
    1/(2:ℝ)^(39+(k+23)) + errB k ≤ (needOf k : ℝ)/2^(60+(k+23)) := by
  rw [errB_eq]
  have e1 : 1/(2:ℝ)^(39+(k+23)) = 1/2^k/2^62 := by
    rw [show 39+(k+23) = k+62 by omega, pow_add]; field_simp
  have e2 : (2:ℝ)^(60+(k+23)) = 2^k*2^83 := by rw [← pow_add]; congr 1; omega
  unfold needOf
  push_cast
  rw [e1, e2]
  obtain ⟨t, ht⟩ : ∃ t, t = 1/(2:ℝ)^k := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have P : (0:ℝ) < 2^k := by positivity
  have tk : t*2^k = 1 := by rw [ht]; field_simp
  rw [← ht]
  have d (X : ℝ) : X/(2^k*2^83) = X*t/2^83 := by rw [ht]; field_simp
  rcases Nat.lt_or_ge k 45 with h | h
  · have q : (2:ℝ)^(44-k) = 2^44*t := by
      rw [ht, show (2:ℝ)^44 = 2^(44-k)*2^k by rw [← pow_add]; congr 1; omega]; field_simp
    rw [q, d]
    nlinarith
  · have t45 : t ≤ 1/2^45 := by
      rw [ht]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
    rw [show 44 - k = 0 by omega, pow_zero, d]
    nlinarith

/-! ### The words of the branch -/

/-- `|x|` as a word. -/
theorem mag_value (x : W) : real (x &&& 0x7fffffff#32) = |real x| := by
  unfold real
  rw [val_signed, mag_eq, ite_eq_right (by omega), abs_div, abs_int, (val_code x).1,
    abs_of_pos (by positivity : (0:ℝ) < 2^149), show x.toNat % 2^31 % 2^31 = x.toNat % 2^31 by omega]
  rfl

theorem sign_real {w : W} (pos : 0 < w.toNat % 2^31) :
    (2^31 ≤ w.toNat → real w < 0) ∧ (w.toNat < 2^31 → 0 < real w) := by
  have v : 0 < value AsIf.EFT.Lane.F.n (w.toNat % 2^31) := by
    have := value_strict pos
    rwa [show value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at this
  have c := val_code w
  have P : (0:ℝ) < 2^149 := by positivity
  constructor
  · intro h
    have : val w < 0 := by have := c.2.2 h; omega
    unfold real
    exact div_neg_of_neg_of_pos (by exact_mod_cast this) P
  · intro h
    have : 0 < val w := by have := c.2.1 h; omega
    unfold real
    exact div_pos (by exact_mod_cast this) P

/-- A word of the branch: `|x| = m/2^(k+23)` in the binade `k`, and `x` is the word of `skipOk`. -/
theorem small_place {w : W} (lo : 0x26000000 ≤ w.toNat % 2^31) (hi : w.toNat % 2^31 ≤ 0x3e000000) :
    ∃ k m, 4 ≤ k ∧ k ≤ 51 ∧ 2^23 ≤ m ∧ m < 2^24 + cond (k == 4) 1 0 ∧
      AsIf.Log2p1.wordOf (k+23) m (decide (2^31 ≤ w.toNat)) = w ∧ |real w| = m/2^(k+23) ∧ finite w := by
  have fw : finite w := by unfold finite; rw [F_sign, F_inf]; omega
  have word {k m : ℕ} (e : w.toNat % 2^31 = (149-(k+23))*2^23 + m) :
      AsIf.Log2p1.wordOf (k+23) m (decide (2^31 ≤ w.toNat)) = w := by
    apply BitVec.eq_of_toNat_eq
    unfold AsIf.Log2p1.wordOf
    rw [BitVec.toNat_ofNat]
    have := w.isLt
    by_cases h : 2^31 ≤ w.toNat
    · rw [decide_eq_true h, Bool.cond_true]; omega
    · rw [decide_eq_false h, Bool.cond_false]; omega
  rw [← mag_value]
  rcases Nat.lt_or_ge (w.toNat % 2^31) 0x3e000000 with h | h
  · have r := (Erff.code_real (a := w &&& 0x7fffffff#32) (g := 150 - w.toNat % 2^31/2^23)
      (m := 2^23 + w.toNat % 2^31 % 2^23) (by omega) (by omega) (by omega) (by omega) (by rw [mag_eq]; omega)).1
    refine ⟨127 - w.toNat % 2^31/2^23, 2^23 + w.toNat % 2^31 % 2^23, by omega, by omega, by omega, ?_,
      word (by omega), ?_, fw⟩
    · have : 0 ≤ cond (127 - w.toNat % 2^31/2^23 == 4) 1 0 := Nat.zero_le _
      omega
    · rw [r, show 127 - w.toNat % 2^31/2^23 + 23 = 150 - w.toNat % 2^31/2^23 by omega]
  · have r := (Erff.code_real (a := w &&& 0x7fffffff#32) (g := 26) (m := 2^23) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by rw [mag_eq]; omega)).1
    refine ⟨4, 2^24, le_rfl, by norm_num, by norm_num, by decide, word (by omega), ?_, fw⟩
    rw [r]; norm_num

theorem chain_le {l : List Piece} {a z : ℕ} (h : AsIf.Erf.chain z l a = true) : a ≤ z := by
  induction l generalizing a with
  | nil => rw [AsIf.Erf.chain] at h; exact (Nat.beq_eq.mp h).le
  | cons u l ih =>
    rw [AsIf.Erf.chain, Bool.and_eq_true] at h
    have := ih h.2; omega

/-- Every piece of a chain lies in its range. -/
theorem chain_inside {l : List Piece} {a z : ℕ} (h : AsIf.Erf.chain z l a = true) {u : Piece} (hu : u ∈ l) :
    a ≤ u.band.lo ∧ u.band.lo + u.band.n ≤ z := by
  induction l generalizing a with
  | nil => cases hu
  | cons v l ih =>
    rw [AsIf.Erf.chain, Bool.and_eq_true, Nat.beq_eq] at h
    rcases List.mem_cons.mp hu with e | hu
    · subst e; have := chain_le h.2; omega
    · have := ih h.2 hu; omega

/-- A result with the sign of `x`, between the midpoints next to the sweep polynomial, rounds `log2 (1+x)`. -/
theorem side_rounds {w y : W} {k m : ℕ} {neg : Bool} (k4 : 4 ≤ k) (m0 : 0 < m) (hm : m ≤ 2^24)
    (hw : real w = cond neg (-((m:ℝ)/2^(k+23))) ((m:ℝ)/2^(k+23)))
    (h1 : (decide (2^31 ≤ y.toNat) == neg) = true)
    (h2 : inside (100+20*(k+23)) (Poly.eval (AsIf.Arc.lineFrom (k+23) 20 (AsIf.Log2p1.coeffs neg)) m)
      ((2^(100+20*(k+23)-39-(k+23)) : ℕ) : ℤ) (y.toNat % 2^31) = true) :
    Rounds (logb 2 (1 + real w)) y := by
  have near := line_near neg (g := k+23) (m := m) (by omega) hm
  rw [← mag_eq] at h2
  have N := inside_nearest h2 (v := F neg ((m:ℝ)/2^(k+23))) (by
    rw [← ev_int, Int.cast_natCast, abs_sub_comm]
    refine near.trans (le_of_eq ?_)
    generalize hn : 100+20*(k+23)-39-(k+23) = n
    rw [show 100+20*(k+23) = n + (39+(k+23)) by omega]
    push_cast
    field_simp
    ring)
  have l2 := Log2.log2_low
  have L0 : 0 < log 2 := by linarith
  have X0 : 0 < (m:ℝ)/2^(k+23) := by
    have : (0:ℝ) < m := by exact_mod_cast m0
    positivity
  have X1 : (m:ℝ)/2^(k+23) ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m:ℝ) ≤ 2^24 := by exact_mod_cast hm
    have : (2:ℝ)^27 ≤ 2^(k+23) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have F0 : 0 < F neg ((m:ℝ)/2^(k+23)) := lt_of_lt_of_le (by positivity) (F_low neg X0.le X1)
  cases neg with
  | true =>
    have s : 2^31 ≤ y.toNat := by simpa using h1
    have e : logb 2 (1 + real w) = -F true ((m:ℝ)/2^(k+23)) := by
      rw [hw]; unfold F Real.logb; simp only [Bool.cond_true]; rw [← sub_eq_add_neg]; ring
    right
    refine ⟨by rw [e]; linarith, s, ?_⟩
    rw [e, neg_neg]; exact N
  | false =>
    have s : y.toNat < 2^31 := by simpa using h1
    have e : logb 2 (1 + real w) = F false ((m:ℝ)/2^(k+23)) := by
      rw [hw]; unfold F Real.logb; simp only [Bool.cond_false]
    have my : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
    left
    rw [e]; exact ⟨F0, by rw [← my]; exact N⟩

/-- **The branch `2^-51 ≤ |x| ≤ 1/8`**, the table excluded: the C code rounds `log2 (1+x)` correctly. -/
theorem small_rounds {w : W} (lo : 0x26000000 ≤ w.toNat % 2^31) (hi : w.toNat % 2^31 ≤ 0x3e000000)
    (soft : w ∉ AsIf.Log2p1.hardWords) : Rounds (logb 2 (1 + real w)) (smallRound w) := by
  obtain ⟨k, m, k1, k2, m1, m2, word, rw', fw⟩ := small_place lo hi
  have sgn := sign_real (w := w) (by omega)
  have c1 : cond (k == 4) 1 0 ≤ 1 := by cases (k == 4) <;> decide
  have m24 : m ≤ 2^24 := by omega
  generalize hneg : decide (2^31 ≤ w.toNat) = neg at word
  have hw : real w = cond neg (-((m:ℝ)/2^(k+23))) ((m:ℝ)/2^(k+23)) := by
    cases neg
    · have : w.toNat < 2^31 := by simpa using hneg
      rw [Bool.cond_false, ← rw', abs_of_pos (sgn.2 this)]
    · have : 2^31 ≤ w.toNat := by simpa using hneg
      rw [Bool.cond_true, ← rw', abs_of_neg (sgn.1 this), neg_neg]
  have l2 := Log2.log2_low
  have L0 : 0 < log 2 := by linarith
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have X0 : 0 < (m:ℝ)/2^(k+23) := by positivity
  have small (i : ℕ) (h : i ≤ 2^24) : (i:ℝ)/2^(k+23) ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (i:ℝ) ≤ 2^24 := by exact_mod_cast h
    have : (2:ℝ)^27 ≤ 2^(k+23) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have Xk : |real w| ≤ 2/2^k := by
    rw [rw', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m:ℝ) ≤ 2^24 := by exact_mod_cast m24
    calc (m:ℝ)*2^k ≤ 2^24*2^k := by gcongr
      _ = 2*2^(k+23) := by rw [pow_add]; ring
  obtain ⟨f1, f2, V⟩ := value_near fw k1 k2 Xk
  -- `F` is above `errB`.
  have Fx : 1/2^k/2^39 < F neg ((m:ℝ)/2^(k+23)) := by
    have a := F_low neg X0.le (small m m24)
    have K := inv_bounds.1
    have b : 1/(2:ℝ)^k ≤ (m:ℝ)/2^(k+23) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]
    have c : (m:ℝ)/2^(k+23)*(8/9)/log 2 = (m:ℝ)/2^(k+23)*(8/9)*(1/log 2) := by ring
    have : 0 < 1/(2:ℝ)^k := by positivity
    nlinarith
  have eS : errB k ≤ 1/2^k/2^40 := by
    rw [errB_eq]
    have t16 : 1/(2:ℝ)^k ≤ 1/16 := by
      gcongr
      calc (16:ℝ) = 2^4 := by norm_num
        _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) k1
    have : 0 < 1/(2:ℝ)^k := by positivity
    nlinarith
  -- The sweep of the binade.
  have C : smallClear k neg = true := by
    cases neg
    · exact clear_allP k k1 k2
    · exact clear_allN k k1 k2
  have R : AsIf.Log2p1.skipRuns k neg = true := by
    have := skips_all k k1 k2
    rw [Bool.and_eq_true] at this
    cases neg
    · exact this.1
    · exact this.2
  unfold smallClear AsIf.Log2p1.clearWith at C
  simp only [Bool.and_eq_true, AsIf.Program.forceNat_eq, AsIf.Cell.forceInts_eq, List.all_eq_true,
    Nat.beq_eq] at C
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := C u hu
  have inn := chain_inside cover hu
  by_cases skip : m ∈ u.band.skip
  · unfold AsIf.Log2p1.skipRuns AsIf.Log2p1.skipsWith at R
    have p := List.all_eq_true.mp (List.all_eq_true.mp R u hu) m skip
    rw [Bool.or_eq_true, Nat.ble_eq] at p
    have p := p.resolve_left (by omega)
    rw [ug] at p
    have s := skip_sound p (by rw [word]; exact fw)
      (by rw [word]; exact Bool.eq_false_iff.mpr fun h => soft (by simpa using h))
    rw [word] at s
    exact side_rounds k1 (by omega) m24 hw s.1 s.2
  have near (i : ℕ) (_ : u.band.lo ≤ i) (i2 : i < u.band.lo+u.band.n) :
      |ev (AsIf.Arc.lineFrom (k+23) 20 (AsIf.Log2p1.coeffs neg)) (((i:ℤ)-0 : ℤ) : ℝ)/2^(100+20*(k+23)) -
        F neg ((i:ℝ)/2^(k+23))| ≤ 1/2^(39+(k+23)) := by
    rw [show (((i:ℤ)-0 : ℤ) : ℝ) = i by push_cast; ring]
    exact line_near neg (by omega) (by omega)
  have room : 1/(2:ℝ)^(39+(k+23)) + errB k ≤ (needOf k : ℝ)/2^(60+u.g) := by rw [ug]; exact room_ok k1 k2
  have pk : (0:ℝ) < 1/2^k/2^40 := by positivity
  have mono : (F neg ((u.band.lo:ℝ)/2^(k+23)) ≤ F neg ((m:ℝ)/2^(k+23)) ∧
      F neg ((m:ℝ)/2^(k+23)) ≤ F neg ((u.band.last:ℝ)/2^(k+23))) ∨
      (F neg ((u.band.last:ℝ)/2^(k+23)) ≤ F neg ((m:ℝ)/2^(k+23)) ∧
      F neg ((m:ℝ)/2^(k+23)) ≤ F neg ((u.band.lo:ℝ)/2^(k+23))) := by
    left
    have last : u.band.last ≤ 2^24 := by unfold Band.last; omega
    have l1 := small _ last
    have ml : (m:ℝ) ≤ u.band.last := by exact_mod_cast (by unfold Band.last; omega : m ≤ u.band.last)
    have lm : (u.band.lo:ℝ) ≤ m := by exact_mod_cast ul
    constructor
    · exact F_mono neg (by positivity) (by gcongr) (by linarith [small m m24])
    · exact F_mono neg (by positivity) (by gcongr) (by linarith)
  cases neg with
  | false =>
    have e : F false ((m:ℝ)/2^(k+23)) = log (1 + real w)/log 2 := by rw [hw]; rfl
    have hV : |dv (smallC w) - F false ((m:ℝ)/2^(k+23))| ≤ errB k := by rw [e]; exact V
    have dpos : 0 < dv (smallC w) := by
      have := (abs_le.mp hV).1
      linarith
    have N0 : Nearest ((2:ℝ)^(0:ℤ)*dv (smallC w)) (smallRound w) := by
      rw [zpow_zero, one_mul]; exact Erff.sum_nearest f1 f2 dpos
    have P := piece_nearest ok (f := fun i => F false ((i:ℝ)/2^(k+23))) near room ul uh skip mono hV N0
    rw [zpow_zero, one_mul] at P
    have v : logb 2 (1 + real w) = F false ((m:ℝ)/2^(k+23)) := by rw [e]; rfl
    left
    rw [v]
    exact ⟨by linarith [Fx, show (0:ℝ) < 1/2^k/2^39 by positivity], P⟩
  | true =>
    have e : F true ((m:ℝ)/2^(k+23)) = -(log (1 + real w)/log 2) := by
      rw [hw]; unfold F; simp only [Bool.cond_true]; rw [← sub_eq_add_neg]; ring
    have hV : |-dv (smallC w) - F true ((m:ℝ)/2^(k+23))| ≤ errB k := by
      rw [e, show -dv (smallC w) - -(log (1 + real w)/log 2) = -(dv (smallC w) - log (1 + real w)/log 2) by ring,
        abs_neg]
      exact V
    have dneg : dv (smallC w) < 0 := by
      have := (abs_le.mp hV).1
      linarith
    rcases nearest_sum f1 f2 (show real (smallC w).hi + real (smallC w).lo ≠ 0 from dneg.ne) with ⟨h, -⟩ | ⟨-, sb, N⟩
    · exact absurd h (not_lt.mpr dneg.le)
    have N0 : Nearest ((2:ℝ)^(0:ℤ)*(-dv (smallC w))) (smallRound w &&& 0x7fffffff#32) := by
      rw [zpow_zero, one_mul]; exact N
    have P := piece_nearest ok (f := fun i => F true ((i:ℝ)/2^(k+23))) near room ul uh skip mono hV N0
    rw [zpow_zero, one_mul] at P
    have v : logb 2 (1 + real w) = -F true ((m:ℝ)/2^(k+23)) := by rw [e, neg_neg]; rfl
    right
    rw [v, neg_neg]
    exact ⟨by linarith [Fx, show (0:ℝ) < 1/2^k/2^39 by positivity], sb, P⟩

end AsIfReal.Log2p1
