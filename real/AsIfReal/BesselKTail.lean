import AsIfReal.BesselKWide
import AsIf.MathCore.K0eMain

/-!
Every input from 2 on, for all four functions: `wide_nearest` for `e^x*K_n x` and `far_nearest` for `K_n x`. They ask for the
checks of the sweeps, which the modules of each function supply.
-/

namespace AsIfReal.BesselK
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Atan (ult_t ult_f ule_t ule_f)
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselI (halfExpo mant)
open AsIfReal.BesselI (real_ge flt_nat fle_nat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem top_shape {α β : Type} (w : α → β) (t u l p q : Bool) (x y z : α) (r s : β) (h1 : t = true → l = false) (h2 : u = !l) :
    cond t (w x) (cond u (w y) (cond p r (cond q s (w z)))) = cond (l && (p || q)) (cond p r s) (w (cond t x (cond u y z))) := by
  subst h2
  cases t
  · cases l <;> cases p <;> cases q <;> rfl
  · rw [h1 rfl]; rfl

theorem topOut_eq (n : Nat) {a : BitVec 32} (h : a.toNat < 0x7f800000) :
    topOut n a = cond (isPattern a) (patternOut a) (wideOut (wideSum n a) a) := by
  unfold topOut wideSum isPattern patternOut
  refine top_shape (fun P => wideOut P a) _ _ _ _ _ _ _ _ _ _ (fun c => ule_f ?_) ?_
  · rw [flt_nat (by omega) (by decide), decide_eq_true_eq] at c
    change a.toNat < 0x4c800000 at c
    change a.toNat < 0x57800000
    omega
  · rcases Nat.lt_or_ge a.toNat 0x57800000 with d | d
    · rw [ult_t (by change _ < 0x57800000; exact d), ule_f (by change _ < 0x57800000; exact d)]; rfl
    · rw [ult_f (by change 0x57800000 ≤ _; exact d), ule_t (by change 0x57800000 ≤ _; exact d)]; rfl

/-! ### From `2^52` on -/

theorem tail_range {i m : ℕ} (i1 : 800 ≤ i) (i2 : i < 816) (lo : cellLo true i ≤ m) (up : m ≤ cellHi true i) :
    2^50 ≤ at' true i m ∧ at' true i m ≤ 2^52 := by
  obtain ⟨m1, m2, -, -, -, -⟩ := cell_facts true i i2
  have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1.trans lo
  have h2 : (m:ℝ) ≤ 2^24 := by exact_mod_cast up.trans m2
  rw [show at' true i m = 2^(i/8)/2^53*m/2^20 from rfl]
  have s : i/8 = 100 ∨ i/8 = 101 := by omega
  rcases s with s | s <;> rw [s] <;> constructor <;> norm_num [-Nat.cast_ofNat] <;> linarith

theorem tail_nearest {n i m t : ℕ} {y : BitVec 32} (hn : n < 2) (i1 : 800 ≤ i) (i2 : i < 816) (lo : cellLo true i ≤ m)
    (up : m ≤ cellHi true i) (h : inside (lineU true n i + t) (Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ)))
      (Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ))*97/2^58+1) y.toNat = true) : Nearest (Y true n (4^t*at' true i m)) y := by
  refine inside_nearest h ?_
  have l := cell_line (v := true) hn i2 lo up
  rw [ev_int] at l
  generalize Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ)) = S at *
  obtain ⟨x50, -⟩ := tail_range i1 i2 lo up
  have w := Y_shift hn x50 t
  have low := Y_pos true hn (lt_of_lt_of_le (by positivity) x50)
  have fl : (S:ℝ)*97/2^58 ≤ ((S*97/2^58+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self (S*97) (show (0:ℤ) < 2^58 by norm_num)
    have : (S:ℝ)*97 < ((S*97/2^58 : ℤ)+1)*2^58 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  have PU : (0:ℝ) < 2^(lineU true n i) := by positivity
  have PT : (0:ℝ) < 2^t := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right fl (by positivity))
  rw [pow_add, show Y true n (4^t*at' true i m) - S/(2^(lineU true n i)*2^t) =
      (2^t*Y true n (4^t*at' true i m) - S/2^(lineU true n i))/2^t by field_simp,
    abs_div, abs_of_pos PT, show (S:ℝ)*97/2^58/(2^(lineU true n i)*2^t) = S/2^(lineU true n i)*97/2^58/2^t by field_simp]
  refine div_le_div_of_nonneg_right ?_ PT.le
  generalize (S:ℝ)/2^(lineU true n i) = s at *
  generalize Y true n (at' true i m) = v at *
  generalize 2^t*Y true n (4^t*at' true i m) = v' at *
  obtain ⟨a1, a2⟩ := abs_le.mp l
  obtain ⟨b1, b2⟩ := abs_le.mp w
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem move_nearest {n i m t : ℕ} {y : BitVec 32} (hn : n < 2) (i1 : 800 ≤ i) (i2 : i < 816) (lo : cellLo true i ≤ m)
    (up : m ≤ cellHi true i) (h : inside (lineU true n i + 55 + t)
      (Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ))*(2^55+moveC n))
      (Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ))*moveR n/2^7+1) y.toNat = true) : Nearest (Y true n (4^t*at' true i m)) y := by
  refine inside_nearest h ?_
  have l := cell_line (v := true) hn i2 lo up
  rw [ev_int] at l
  generalize Poly.eval (cellLine true n i) ((m:ℤ)-(cellO true i:ℤ)) = S at *
  obtain ⟨x50, -⟩ := tail_range i1 i2 lo up
  have w := Y_move hn x50 t
  have low := Y_pos true hn (lt_of_lt_of_le (by positivity) x50)
  have fl : (S:ℝ)*moveR n/2^7 ≤ ((S*moveR n/2^7+1 : ℤ) : ℝ) := by
    have := Int.lt_ediv_add_one_mul_self (S*moveR n) (show (0:ℤ) < 2^7 by norm_num)
    have : (S:ℝ)*moveR n < ((S*moveR n/2^7 : ℤ)+1)*2^7 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; push_cast; exact this.le
  have PU : (0:ℝ) < 2^(lineU true n i) := by positivity
  have PT : (0:ℝ) < 2^t := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right fl (by positivity))
  rw [pow_add, pow_add, show Y true n (4^t*at' true i m) - ((S*(2^55+moveC n) : ℤ) : ℝ)/(2^(lineU true n i)*2^55*2^t) =
      (2^t*Y true n (4^t*at' true i m) - S/2^(lineU true n i)*(1 + moveC n/2^55))/2^t by push_cast; field_simp; ring,
    abs_div, abs_of_pos PT, show (S:ℝ)*moveR n/2^7/(2^(lineU true n i)*2^55*2^t) = S/2^(lineU true n i)*(moveR n/2^62)/2^t by field_simp]
  refine div_le_div_of_nonneg_right ?_ PT.le
  generalize (S:ℝ)/2^(lineU true n i) = s at *
  generalize Y true n (at' true i m) = v at *
  generalize 2^t*Y true n (4^t*at' true i m) = v' at *
  obtain ⟨a1, a2⟩ := abs_le.mp l
  obtain ⟨b1, b2⟩ := abs_le.mp w
  interval_cases n
  · rw [show moveC 0 = 2 from rfl, show moveR 0 = 257 from rfl] at *
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [show moveC 1 = -6 from rfl, show moveR 1 = 769 from rfl] at *
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem shifted_real {b : BitVec 32} {j : ℕ} (lo : 2^23 ≤ b.toNat) (hi : b.toNat + j*2^24 < 0x7f800000) :
    (shifted b j).toNat = b.toNat + j*2^24 ∧ real (shifted b j) = 4^j*real b := by
  have t : (shifted b j).toNat = b.toNat + j*2^24 := by
    unfold shifted; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨t, ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = b.toNat/2^23 := ⟨_, rfl⟩
  have r1 := (BesselI.code_real (a := b) (b := e) (m := 2^23+b.toNat%2^23) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have r2 := (BesselI.code_real (a := shifted b j) (b := e+2*j) (m := 2^23+b.toNat%2^23) (by omega) (by omega) (by omega) (by omega)
    (by omega)).1
  rw [r1, r2, pow_add, pow_mul]; norm_num; ring

theorem base_shift {a b : BitVec 32} (P : DF) (la : 0x3f800000 ≤ a.toNat) (hb : b.toNat < 0x7f800000) {j : ℕ}
    (h : b.toNat = a.toNat + j*2^24) : farBase P b = farBase P a := by
  have s1 := (BesselI.expo_spec la (by omega : a.toNat < 0x7f800000)).2
  have s2 := (BesselI.expo_spec (by omega : 0x3f800000 ≤ b.toNat) hb).2
  have e : mant b = mant a := by
    apply BitVec.eq_of_toNat_eq
    rw [s1, s2, show b.toNat%2^23 = a.toNat%2^23 by omega, show (b.toNat/2^23-127)%2 = (a.toNat/2^23-127)%2 by omega]
  unfold farBase
  rw [e]

/-! ### The patterns -/

theorem isPattern_iff (a : BitVec 32) : isPattern a = true ↔
    0x57800000 ≤ a.toNat ∧ (a.toNat % 2^24 = 0x98825d ∨ a.toNat % 2^24 = 0x1bffa4) := by
  have b (c : BitVec 32) : ((a &&& 0xffffff#32) == c) = true ↔ a.toNat % 2^24 = c.toNat := by
    rw [beq_iff_eq, ← BesselI.low_bits]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  unfold isPattern
  rw [Bool.and_eq_true, Bool.or_eq_true, b, b, BitVec.ule, decide_eq_true_eq]
  exact Iff.rfl

/-- **The inputs that the code recognizes** from `2^48` on. -/
theorem pattern_nearest {n : ℕ} (hn : n < 2) {a : BitVec 32} (h : isPattern a = true) (hi : a.toNat < 0x7f800000)
    (no : n = 1 → a ≠ 0x581bffa4#32) : Nearest (Y true n (real a)) (patternOut a) := by
  have ok : patternsOk n = true := by
    interval_cases n
    exacts [patterns_ok0, patterns_ok1]
  simp only [patternsOk, cellLineI_eq, forceNat_eq, Arc.evalI_eq, forceInt_eq, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨S1, S2⟩ := ok
  have range : ∀ c ∈ [(785, 0x98825d), (801, 0x98825d), (809, 0x9bffa4), (793, 0x9bffa4)],
      c.1 < 816 ∧ cellLo true c.1 ≤ c.2 ∧ c.2 < cellHi true c.1 := by decide +kernel
  have direct (c : ℕ × ℕ) (r : c.1 < 816 ∧ cellLo true c.1 ≤ c.2 ∧ c.2 < cellHi true c.1)
      (k : cellOk true n c.1 (cellLine true n c.1) c.2 (patternOut (cellWord true c.1 c.2)) = true)
      (e : a.toNat = (cellWord true c.1 c.2).toNat) : Nearest (Y true n (real a)) (patternOut a) := by
    rw [BitVec.eq_of_toNat_eq e, (word_real (v := true) r.1 r.2.1 r.2.2).2.2]
    exact cellOk_nearest (v := true) hn r.1 r.2.1 r.2.2.le k
  have far (c : ℕ × ℕ) (mem : c ∈ [(801, 0x98825d), (809, 0x9bffa4)]) {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ 38)
      (e : a.toNat = (cellWord true c.1 c.2).toNat + j*2^24) : Nearest (Y true n (real a)) (patternOut a) := by
    have r : c.1 < 816 ∧ cellLo true c.1 ≤ c.2 ∧ c.2 < cellHi true c.1 := range c (by
      rcases List.mem_cons.mp mem with h | h
      · rw [h]; decide
      · rw [List.mem_singleton.mp h]; decide)
    have i1 : 800 ≤ c.1 := by
      rcases List.mem_cons.mp mem with h | h
      · rw [h]; decide
      · rw [List.mem_singleton.mp h]; decide
    have k := S2 c mem j (by rw [List.mem_range'_1]; omega)
    obtain ⟨w1, -, w2⟩ := word_real (v := true) r.1 r.2.1 r.2.2
    have big : 2^23 ≤ (cellWord true c.1 c.2).toNat := by
      have := (cell_facts true c.1 r.1).1
      omega
    obtain ⟨s1, s2⟩ := shifted_real (b := cellWord true c.1 c.2) (j := j) big (by omega)
    have sa : a = shifted (cellWord true c.1 c.2) j := BitVec.eq_of_toNat_eq (by omega)
    rw [sa, s2, w2]
    exact move_nearest hn i1 r.1 r.2.1 r.2.2.le k
  obtain ⟨h1, h2⟩ := (isPattern_iff a).mp h
  have w1 : (cellWord true 785 0x98825d).toNat = 0x5798825d := by decide +kernel
  have w2 : (cellWord true 801 0x98825d).toNat = 0x5898825d := by decide +kernel
  have w3 : (cellWord true 809 0x9bffa4).toNat = 0x591bffa4 := by decide +kernel
  have w4 : (cellWord true 793 0x9bffa4).toNat = 0x581bffa4 := by decide +kernel
  rcases h2 with h2 | h2
  · have c : a.toNat = 0x5798825d ∨ a.toNat = 0x5898825d ∨ ∃ j, 1 ≤ j ∧ j ≤ 38 ∧ a.toNat = 0x5898825d + j*2^24 := by
      by_cases c1 : a.toNat = 0x5798825d
      · exact .inl c1
      by_cases c2 : a.toNat = 0x5898825d
      · exact .inr (.inl c2)
      · exact .inr (.inr ⟨a.toNat/2^24-0x58, by omega, by omega, by omega⟩)
    rcases c with c | c | ⟨j, j1, j2, c⟩
    · exact direct (785, 0x98825d) (range _ (by decide)) (S1 _ (by simp)) (by rw [c]; exact w1.symm)
    · exact direct (801, 0x98825d) (range _ (by decide)) (S1 _ (by simp)) (by rw [c]; exact w2.symm)
    · exact far (801, 0x98825d) (by decide) j1 j2 (by rw [c]; exact congrArg (· + j*2^24) w2.symm)
  · have c : a.toNat = 0x581bffa4 ∨ a.toNat = 0x591bffa4 ∨ ∃ j, 1 ≤ j ∧ j ≤ 38 ∧ a.toNat = 0x591bffa4 + j*2^24 := by
      by_cases c1 : a.toNat = 0x581bffa4
      · exact .inl c1
      by_cases c2 : a.toNat = 0x591bffa4
      · exact .inr (.inl c2)
      · exact .inr (.inr ⟨a.toNat/2^24-0x59, by omega, by omega, by omega⟩)
    rcases c with c | c | ⟨j, j1, j2, c⟩
    · have n0 : n = 0 := by
        by_contra q
        exact no (by omega) (BitVec.eq_of_toNat_eq c)
      subst n0
      exact direct (793, 0x9bffa4) (range _ (by decide)) (S1 _ (by simp)) (by rw [c]; exact w4.symm)
    · exact direct (809, 0x9bffa4) (range _ (by decide)) (S1 _ (by simp)) (by rw [c]; exact w3.symm)
    · exact far (809, 0x9bffa4) (by decide) j1 j2 (by rw [c]; exact congrArg (· + j*2^24) w3.symm)

/-! ### All inputs from 2 on -/

theorem wideSum_top (n : ℕ) {a : BitVec 32} (lo : 0x57800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    wideSum n a = DF.mk 0x3f800000#32 0x00000000#32 := by
  unfold wideSum
  rw [flt_nat (by omega) (by decide), decide_eq_false (by change ¬ a.toNat < 0x4c800000; omega), cond_f,
    ult_f (by change 0x57800000 ≤ _; omega), cond_f]

/-- **`e^x*K_n x` from 2 on.** `P` lists the pieces of the cells and `hard` the inputs of the code's table. -/
theorem wide_nearest {n : ℕ} (hn : n < 2) {hard : List (BitVec 32)} {P : ℕ → List Piece}
    (C : ∀ i, 408 ≤ i → i < 816 → clear true 29 n i (P i) = true)
    (R : ∀ i, 408 ≤ i → i < 816 → runs true n i (fun a => hard.contains a || isPattern a) (wideF n) (P i) = true)
    (T : ∀ i, 800 ≤ i → i < 816 → tails n i (P i) = true) {a : BitVec 32} (lo : 0x40000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000)
    (nt : a ∉ hard) (no : n = 1 → a ≠ 0x581bffa4#32) : Nearest (Y true n (real a)) (topOut n a) := by
  rw [topOut_eq n hi]
  by_cases pat : isPattern a = true
  · rw [pat, cond_t]; exact pattern_nearest hn pat hi no
  rw [Bool.not_eq_true] at pat
  rw [pat, cond_f]
  obtain ⟨V, N, near⟩ := wide_value hn lo hi
  rw [show (28.5:ℝ)/2^48 = (((29:ℕ):ℝ)-1/2)/2^48 by norm_num] at near
  rcases Nat.lt_or_ge a.toNat 0x59800000 with small | big
  · obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell true (a := a) (by omega) (by rw [Bool.cond_true]; exact small)
    obtain ⟨w1, -, w2⟩ := word_real i2 m1 m2
    obtain ⟨-, f2, -⟩ := cell_facts true i i2
    rw [w] at w1 w2
    have i1 : 408 ≤ i := by
      change a.toNat = (i/8+96-20)*2^23+m at w1
      omega
    rw [Bool.cond_true] at i2
    rw [w2] at near ⊢
    obtain ⟨u, hu, ul, uh, h⟩ := sweep (t := 0) (v := true) hn i2 (by norm_num) (by norm_num) (C i i1 i2)
      (f := fun j => Y true n (at' true i j)) (fun h1 h2 => Y_anti hn (at_pos (v := true) i2 h1) (at_mono true i h2))
      (fun j hj => by
        rw [_root_.sub_self, abs_zero]
        have := Y_pos true hn (at_pos (v := true) i2 hj)
        positivity) (.inl rfl) m1 m2
    rcases h with skip | h
    · have r := runs_nearest (v := true) (code := fun a => wideOut (wideSum n a) a) (fun _ _ => wideF_sound) hn i2 (R i i1 i2) hu skip uh m1 m2.le
        (by rw [w, pat, Bool.or_false, ← Bool.not_eq_true, List.contains_iff_mem]; exact nt)
      rwa [w] at r
    · simpa using h (V := V) near (by simpa using N)
  · -- The two binades below `2^52` for all larger numbers.
    obtain ⟨j, hj⟩ : ∃ j, j = (a.toNat-0x58800000)/2^24 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : BitVec 32, b.toNat = a.toNat - j*2^24 :=
      ⟨BitVec.ofNat 32 (a.toNat - j*2^24), by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
    obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell true (a := b) (by omega) (by rw [Bool.cond_true]; omega)
    obtain ⟨w1, -, w2⟩ := word_real i2 m1 m2
    obtain ⟨-, f2, -⟩ := cell_facts true i i2
    rw [w] at w1 w2
    have i1 : 800 ≤ i := by
      change b.toNat = (i/8+96-20)*2^23+m at w1
      omega
    rw [Bool.cond_true] at i2
    obtain ⟨s1, s2⟩ := shifted_real (b := b) (j := j) (by omega) (by omega)
    have sa : shifted b j = a := BitVec.eq_of_toNat_eq (by omega)
    rw [sa, w2] at s2
    rw [s2] at near ⊢
    have PJ : (0:ℝ) < 2^j := by positivity
    have sc (z : ℝ) : 2^j*z/2^j = z := by field_simp
    have four : (0:ℝ) < 4^j := by positivity
    obtain ⟨x50, x52⟩ := tail_range i1 i2 (le_refl _) (m1.trans m2.le)
    obtain ⟨u, hu, ul, uh, h⟩ := sweep (t := j) (v := true) hn i2 (by norm_num) (by norm_num) (C i (by omega) i2)
      (f := fun k => 2^j*Y true n (4^j*at' true i k))
      (fun h1 h2 => mul_le_mul_of_nonneg_left (Y_anti hn (mul_pos four (at_pos (v := true) i2 h1))
        (mul_le_mul_of_nonneg_left (at_mono true i h2) four.le)) PJ.le)
      (fun k hk => Y_shift hn (x50.trans (at_mono true i hk)) j)
      (.inr ⟨by omega, Y_low hn (le_trans (by norm_num) x50) x52⟩) m1 m2
    rcases h with skip | h
    · have k := T i i1 i2
      simp only [tails, cellLineI_eq, forceNat_eq, List.all_eq_true] at k
      have p := k u hu m skip
      have nb : isPattern b = false := by
        rw [Bool.eq_false_iff, ne_eq, isPattern_iff] at pat ⊢
        intro h
        exact pat ⟨by omega, by omega⟩
      rw [forceWord_eq, w, show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
        Bool.false_or, nb, Bool.false_or, farBaseF_eq, Arc.evalI_eq, forceInt_eq, List.all_eq_true] at p
      have p := p j (by rw [List.mem_range'_1]; omega)
      rw [forceWord_eq, forceInt_eq, sa, ← base_shift (a := b) (b := a) (j := j) _ (by omega) hi (by omega), ← wideSum_top n (by omega) hi] at p
      exact tail_nearest hn i1 i2 m1 m2.le (AsIf.Expm1.scale_pair p)
    · have h := h (V := 2^j*V) (y := wideOut (wideSum n a) a) (by
        rw [← mul_sub, abs_mul, abs_of_pos PJ, show (((29:ℕ):ℝ)-1/2)/2^48*(2^j*Y true n (4^j*at' true i m)) =
          2^j*((((29:ℕ):ℝ)-1/2)/2^48*Y true n (4^j*at' true i m)) by ring]
        gcongr) (by rw [sc]; exact N)
      rwa [sc] at h

/-! ### `K_n x` from 2 on -/

/-- `x ≤ 2^e` in the cell `i`. -/
def farE (i : ℕ) : ℕ := cond (Nat.blt i 416) 2 (cond (Nat.blt i 424) 3 (24-cellG false i))
theorem far_cells : ∀ i < 518, 408 ≤ i → 2^(cellS false i)*cellHi false i ≤ 2^(53+farE i+cellG false i) ∧ farE i ≤ 7 := by
  decide +kernel

/-- **`K_n x` from 2 to 102.** -/
theorem far_nearest {n : ℕ} (hn : n < 2) {hard : List (BitVec 32)} {P : ℕ → List Piece}
    (C : ∀ i, 408 ≤ i → i < 518 → clear false (kapFar false i) n i (P i) = true)
    (R : ∀ i, 408 ≤ i → i < 518 → runs false n i hard.contains (farF n) (P i) = true) {a : BitVec 32} (lo : 0x40000000 ≤ a.toNat)
    (hi : a.toNat < 0x42cc0000) (nt : a ∉ hard) : Nearest (Y false n (real a)) (farOut (farSum n a) a) := by
  obtain ⟨i, m, i2, m1, m2, w⟩ := find_cell false (a := a) (by omega) (by rw [Bool.cond_false]; omega)
  obtain ⟨w1, -, w2⟩ := word_real i2 m1 m2
  obtain ⟨-, f2, -⟩ := cell_facts false i i2
  rw [w] at w1 w2
  have codes : ∀ i < 520, (cellS false i+96-cellG false i)*2^23 + cellHi false i ≤ 0x40000000 ∨ 408 ≤ i ∧
      (i < 518 ∨ 0x42cc0000 ≤ (cellS false i+96-cellG false i)*2^23 + cellLo false i) := by decide +kernel
  have i3 : 408 ≤ i ∧ i < 518 := by
    rw [Bool.cond_false] at i2
    have := codes i i2
    omega
  obtain ⟨c1, c2⟩ := far_cells i i3.2 i3.1
  have xe : real a ≤ 2^(farE i) := by
    have c1 : (2:ℝ)^(cellS false i)*(cellHi false i : ℕ) ≤ 2^(53+farE i+cellG false i) := by exact_mod_cast c1
    have m3 : (m:ℝ) ≤ (cellHi false i : ℕ) := by exact_mod_cast m2.le
    rw [w2]; unfold at' wid
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    calc (2:ℝ)^(cellS false i)*m ≤ 2^(cellS false i)*(cellHi false i : ℕ) := by gcongr
      _ ≤ _ := c1
      _ = _ := by rw [pow_add, pow_add]; ring
  obtain ⟨V, N, near⟩ := far_value hn lo (by omega) xe c2
  have kap : kapFar false i = 54 + 5*2^(farE i) := rfl
  have near : |V - Y false n (real a)| ≤ ((kapFar false i : ℕ)-1/2)/2^48*Y false n (real a) := by
    refine near.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [kap]; push_cast; gcongr; linarith
    · rw [w2]; exact (Y_pos false hn (at_pos i2 m1)).le
  have k20 : kapFar false i ≤ 2^20 := by
    rw [kap]
    calc 54+5*2^(farE i) ≤ 54+5*2^7 := by gcongr
      _ ≤ _ := by norm_num
  rw [w2] at near ⊢
  obtain ⟨u, hu, ul, uh, h⟩ := sweep (t := 0) hn i2 (by rw [kap]; omega) k20 (C i i3.1 i3.2)
    (f := fun j => Y false n (at' false i j)) (fun h1 h2 => Y_anti hn (at_pos i2 h1) (at_mono false i h2))
    (fun j hj => by
      rw [_root_.sub_self, abs_zero]
      have := Y_pos false hn (at_pos i2 hj)
      positivity) (.inl rfl) m1 m2
  rcases h with skip | h
  · have r := runs_nearest (code := fun a => farOut (farSum n a) a) (fun _ _ => farF_sound) hn i2 (R i i3.1 i3.2) hu skip uh m1 m2.le
      (by rw [w, ← Bool.not_eq_true, List.contains_iff_mem]; exact nt)
    rwa [w] at r
  · simpa using h (V := V) near (by simpa using N)

/-- From 102 on `K_n x` is below half of the least positive number. -/
theorem zero_nearest {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 102 ≤ x) : Nearest (Y false n x) 0#32 := by
  have ok : smallOk n = true := by
    interval_cases n
    exacts [small_ok0, small_ok1]
  simp only [smallOk, cellLineI_eq, Arc.evalI_eq, decide_eq_true_eq] at ok
  have r : cellLo false 518 = 102*2^17 ∧ cellHi false 518 = 103*2^17 ∧ cellS false 518 = 53 ∧ cellG false 518 = 17 := by decide +kernel
  have l := cell_line (v := false) (i := 518) (m := cellLo false 518) hn (by decide) le_rfl (by rw [r.1, r.2.1]; norm_num)
  have e : at' false 518 (cellLo false 518) = 102 := by
    unfold at' wid; rw [r.1, r.2.2.1, r.2.2.2]; norm_num
  rw [ev_int, e] at l
  generalize Poly.eval (cellLine false n 518) ((cellLo false 518 : ℤ)-(cellO false 518 : ℤ)) = S at *
  have U0 : (0:ℝ) < 2^(lineU false n 518) := by positivity
  have ok : (S:ℝ)*2^150*(2^20+1) ≤ 2^20*2^(lineU false n 518) := by exact_mod_cast ok
  have ok : (S:ℝ)/2^(lineU false n 518) ≤ 2^20/(2^20+1)/2^150 := by
    rw [div_le_iff₀ U0, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have p := Y_pos false hn (x := 102) (by norm_num)
  have top : Y false n 102 ≤ 1/2^150 := by
    have := (abs_le.mp l).1
    norm_num at *; linarith
  exact nearest_zero ((Y_anti hn (by norm_num) hx).trans top)

/-! ### The tables, zeros and infinity -/

theorem zip_mem {α β : Type} {L : List α} {P : List β} (len : L.length = P.length) {l : α} (h : l ∈ L) : ∃ p ∈ P, (l, p) ∈ L.zip P := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  exact ⟨P[j]'(len ▸ hj), List.getElem_mem _,
    List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, by rw [List.getElem_zip, e]⟩⟩

/-- A function that begins like the C code, at the zeros. -/
theorem zeros_of {f g : BitVec 32 → BitVec 32} (h : ∀ x, f x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (cond ((x &&& 0x80000000#32) != 0) (cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32)
    (cond (x == 0#32) 0x7f800000#32 (g x)))) : f 0#32 = 0x7f800000#32 ∧ f 0x80000000#32 = 0x7f800000#32 :=
  ⟨(h _).trans rfl, (h _).trans rfl⟩

/-- The same at `+inf`. -/
theorem inf_of {f g : BitVec 32 → BitVec 32} (h : ∀ x, f x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (cond ((x &&& 0x80000000#32) != 0) (cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 0x7fc00000#32)
    (cond (x == 0#32) 0x7f800000#32 (cond (x == 0x7f800000#32) 0#32 (g x))))) : f 0x7f800000#32 = 0#32 := (h _).trans rfl

end AsIfReal.BesselK
