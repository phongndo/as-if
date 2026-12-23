import AsIf.MathCore.Coshm1Main
import AsIf.MathCore.SinhFar
import AsIf.MathCore.SechNear
import AsIf.MathCore.LogfOdd

/-!
The words of `as_if_coshm1f_cr` below `2^-13`: one rounding of `m^2 + d`, scaled, where `m` is the significand and
`d` stands for `m^2*a^2/12`.
-/

namespace AsIf.Coshm1
open MathCore Real32 Model Fused EFT EFT.Lane Tanpi Grid Hyp
open Product (scale)

set_option exponentiation.threshold 500
set_option maxRecDepth 10000

/-! Midpoints against squares. -/

/-- In units of `2^(2e-301)` a midpoint is an integer, or it is less than `2^26`. -/
theorem lattice (i e : Nat) : (∃ n, mid i*2^151 = n*2^(2*e)) ∨ mid i*2^151 < 2^26*2^(2*e) := by
  obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
  rw [em]
  by_cases h : 2*e ≤ E + 151
  · left
    refine ⟨(2*M+1)*2^(E+151-2*e), ?_⟩
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  · right
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have a : 2^(E+151) ≤ 2^(2*e) := Nat.pow_le_pow_right (by decide) (by omega)
    have b : (2*M+1)*2^(E+151) ≤ 2^25*2^(2*e) := Nat.mul_le_mul (by omega) a
    have : 0 < 2^(2*e) := Nat.pow_pos (by decide)
    omega

/-- A square is not an odd number times an odd power of 2. -/
theorem odd_power (i : Nat) : ∀ j s : Nat, s*s ≠ (2*i+1)*2^(2*j+1)
  | 0, s, h => by
    obtain ⟨t, rfl | rfl⟩ : ∃ t, s = 2*t ∨ s = 2*t+1 := ⟨s/2, by omega⟩
    · have : 2*t*(2*t) = 4*(t*t) := by grind
      omega
    · have : (2*t+1)*(2*t+1) = 4*(t*t) + 4*t + 1 := by grind
      omega
  | j+1, s, h => by
    have e : (2*i+1)*2^(2*(j+1)+1) = 4*((2*i+1)*2^(2*j+1)) := by
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, Nat.pow_add 2 (2*j+1) 2]; grind
    obtain ⟨t, rfl | rfl⟩ : ∃ t, s = 2*t ∨ s = 2*t+1 := ⟨s/2, by omega⟩
    · have : 2*t*(2*t) = 4*(t*t) := by grind
      have := odd_power i j t
      omega
    · have : (2*t+1)*(2*t+1) = 4*(t*t) + 4*t + 1 := by grind
      omega

/-- Below `2^-62` the number `a^2/2` is never a midpoint. -/
theorem off_middle {i e s : Nat} (he : e ≤ 64) (s24 : s < 2^24) : mid i*2^(151-2*e) ≠ s*s := by
  intro h
  have b : s*s ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
  by_cases c : i < 2^24
  · have e1 : mid i = 2*i+1 := by
      unfold mid
      rw [value_low c]
      by_cases d : i+1 < 2^24
      · rw [value_low d]; omega
      · rw [show i+1 = 2^24 by omega, show value F.n (2^24) = 2^24 by decide +kernel]; omega
    rw [e1, show 151-2*e = 2*(75-e)+1 by omega] at h
    exact odd_power i _ s h.symm
  · have a := mid_mono (show 2^24 ≤ i by omega)
    rw [show mid (2^24) = 2^25+2 by decide +kernel] at a
    have p : 2^23 ≤ 2^(151-2*e) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul a p
    omega

/-! A sum whose second word is too small to matter. -/

theorem round_absorb {A B V : Nat} (f : ∃ m s, A = m*2^s ∧ m < 2^24 ∧ (s = 0 ∨ 2^23 ≤ m)) (small : 2^26*B < A)
    (hV : V = A + B ∨ A = V + B) : round F 1 V = round F 1 A := by
  obtain ⟨m, s, rfl, m1, m2⟩ := f
  refine LogTools.round_same fun i _ => ?_
  obtain ⟨M, E, em, m24, -, M2⟩ := mid_spec i
  rw [em]
  by_cases h : s ≤ E
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have q0 : (2*M+1)*2^r ≠ 2*m := by
      rcases r with _ | r
      · omega
      · have : (2*M+1)*2 ≤ (2*M+1)*2^(r+1) := Nat.mul_le_mul_left _ (by
          rw [Nat.pow_succ]; have := Nat.pow_pos (n := r) (show 0 < 2 by decide); omega)
        omega
    rw [show (2*M+1)*2^(s+r) = (2*M+1)*2^r*2^s by rw [Nat.pow_add]; grind]
    generalize (2*M+1)*2^r = q at *
    generalize 2^s = p at *
    have top : m*p ≤ 2^24*p := Nat.mul_le_mul_right _ (by omega)
    rcases Nat.lt_or_gt_of_ne q0 with c | c
    · have := Nat.mul_le_mul_right p (show q+1 ≤ 2*m by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
      left; omega
    · have := Nat.mul_le_mul_right p (show 2*m+1 ≤ q by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
      right; omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show E+1 ≤ s by omega)
    have m2 : 2^23 ≤ m := by omega
    have R0 : 0 < 2^r := Nat.pow_pos (by decide)
    have e : m*2^(E+1+r) = 2*(m*(2^E*2^r)) := by rw [Nat.pow_add, Nat.pow_succ]; grind
    rw [e] at small hV ⊢
    have x1 : 2^E ≤ 2^E*2^r := Nat.le_mul_of_pos_right _ R0
    generalize 2^E*2^r = x at *
    have a := Nat.mul_le_mul_right x m2
    have b : m*x ≤ 2^24*x := Nat.mul_le_mul_right _ (by omega)
    have c : (2*M+1)*2^E ≤ (2^25-1)*2^E := Nat.mul_le_mul_right _ (by omega)
    left; omega

theorem absorb {a b : W} (fa : finite a) (fb : finite b) (small : 2^26*(val b).natAbs < (val a).natAbs) :
    fadd a b = a := by
  obtain ⟨m, s, e, m1, m2, -⟩ := mantissa fa
  have r := round_absorb (V := (val a + val b).natAbs) ⟨m, s, e, m1, m2⟩ small (by omega)
  change add a b = a
  conv => rhs; rw [← word_of_store fa (z := false) (fun z => by omega)]
  rw [add_val fa fb]
  apply BitVec.eq_of_toNat_eq
  rw [stored, stored, r]
  congr 1
  unfold negative
  rw [show decide (val a + val b < 0) = decide (val a < 0) by rw [decide_eq_decide]; omega,
    decide_eq_false (show ¬ val a + val b = 0 by omega), decide_eq_false (show ¬ val a = 0 by omega),
    Bool.false_and, Bool.false_and]

/-! The significand and its square. -/

theorem significand_word (a : W) : (significand a).toNat = 127*2^23 + a.toNat % 2^23 := by
  unfold significand
  rw [BitVec.toNat_or, frac_eq, show ((127#32) <<< 23).toNat = 2^23*127 by decide,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem significand_val (a : W) : finite (significand a) ∧
    val (significand a) = ((2^23 + a.toNat % 2^23 : Nat) : Int)*2^126 := by
  have w := significand_word a
  constructor
  · unfold finite; rw [w, F_sign, F_inf]; omega
  · rw [val_signed, w, ite_eq_right (by omega), show (127*2^23 + a.toNat % 2^23) % 2^31 = 127*2^23 + a.toNat % 2^23 by omega,
      value_fields (by omega), show (127*2^23 + a.toNat % 2^23) % 2^23 = a.toNat % 2^23 by omega,
      show (127*2^23 + a.toNat % 2^23)/2^23 - 1 = 126 by omega]
    rw [Int.natCast_mul, Int.natCast_pow]; rfl

/-- The scales of the exact square. -/
theorem shift_square (S : Nat) : ((S*2^252 : Nat) : Int) = 2^149*((S*2^103 : Nat) : Int) := by
  rw [Int.natCast_mul, Int.natCast_mul, show ((2^252 : Nat) : Int) = 2^149*((2^103 : Nat) : Int) by decide +kernel]
  generalize ((2^103 : Nat) : Int) = P
  generalize (2:Int)^149 = Q
  grind

theorem square_int {a : W} {N : Nat} (v : val a = (N : Int)*2^126) : val a*val a = ((N*N*2^252 : Nat) : Int) := by
  rw [v, Int.natCast_mul, Int.natCast_mul, show ((2^252 : Nat) : Int) = 2^126*2^126 by decide +kernel]
  generalize (2:Int)^126 = P
  grind

theorem square_real {a : W} {N : Nat} (v : val a = (N : Int)*2^126) : rv a*rv a = ((N*N : Nat) : Rat)/2^46 := by
  unfold rv
  rw [v, Rat.intCast_mul, Rat.natCast_mul, show (((N : Nat) : Int) : Rat) = (N : Rat) from rfl,
    show (((2:Int)^126 : Int) : Rat) = 2^126 by decide +kernel]
  generalize (N : Rat) = n
  grind

theorem error_small {a b : Int} {T P : Nat} (s : a + b = (T : Int)) (a0 : 0 ≤ a) (b1 : 2*T ≤ 2*a.natAbs + P)
    (b2 : 2*a.natAbs ≤ 2*T + P) (p : P ≤ 2^128) : b.natAbs ≤ 2^129 := by omega

/-- The exact square of a word in `[1, 2)`. -/
theorem square_words {m : W} {s : Nat} (fm : finite m) (v : val m = (s : Int)*2^126) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    finite (asif_df_2prod m m).hi ∧ finite (asif_df_2prod m m).lo ∧
      val (asif_df_2prod m m).hi + val (asif_df_2prod m m).lo = ((s*s*2^103 : Nat) : Int) ∧
      (asif_df_2prod m m).hi.toNat = round F 1 (s*s*2^103) ∧
      2^149 ≤ val (asif_df_2prod m m).hi ∧ (val (asif_df_2prod m m).lo).natAbs ≤ 2^129 ∧
      127*2^23 ≤ round F 1 (s*s*2^103) ∧ round F 1 (s*s*2^103) ≤ 129*2^23 := by
  have lo : 2^23*2^23 ≤ s*s := Nat.mul_le_mul s1 s1
  have hi : s*s ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
  have sq : val m*val m = ((s*s*2^252 : Nat) : Int) := square_int v
  have code : round F (2^149) (s*s*2^252) = round F 1 (s*s*2^103) :=
    (round_scaled (s*s) (p := 103) (q := 0) (r := 252) rfl).symm
  have top : round F 1 (s*s*2^103) ≤ 129*2^23 := by
    have e := round_exact F (d := 1) (i := 129*2^23) (by decide) (by decide)
    refine Nat.le_trans (round_mono F (e := 1) (b := 1*value F.n (129*2^23)) (by decide) (by decide) ?_) (Nat.le_of_eq e)
    rw [show value F.n (129*2^23) = 2^151 by decide +kernel]; omega
  have bot : 127*2^23 ≤ round F 1 (s*s*2^103) := by
    have e := round_exact F (d := 1) (i := 127*2^23) (by decide) (by decide)
    refine Nat.le_trans (Nat.le_of_eq e.symm) (round_mono F (d := 1) (by decide) (by decide) ?_)
    rw [show value F.n (127*2^23) = 2^149 by decide +kernel]; omega
  have r := mul_result fm fm
  rw [sq] at r
  have sc : scale F = 2^149 := by decide
  have fp : finite (mul m m) := r.iff.mpr (by
    rw [Int.natAbs_natCast, sc, code, F_inf]; omega)
  have q := r.spec fp
  have mag := q.mag
  rw [Int.natAbs_natCast, show Product.scale F = 2^149 by decide, code] at mag
  have c := val_code (mul m m)
  have same := value_inj (mag.trans c.1)
  have pos := q.pos (Int.natCast_nonneg _)
  have big : 2^149 ≤ value F.n (round F 1 (s*s*2^103)) := by
    have := value_le.mpr bot
    rwa [show value F.n (127*2^23) = 2^149 by decide +kernel] at this
  rw [mag] at big
  have low : (mul m m).toNat < 2^31 := by
    apply Nat.lt_of_not_le
    intro h
    have := c.2.2 h
    omega
  have res := product_result fm fm fp
  have eq := res.exact.mpr ⟨((s*s*2^103 : Nat) : Int), by
    rw [sq, show ((scale F : Nat) : Int) = 2^149 by decide]; exact shift_square _⟩
  rw [sq, show ((scale F : Nat) : Int) = 2^149 by decide, shift_square] at eq
  have sum : val (mul m m) + val (prodError m m) = ((s*s*2^103 : Nat) : Int) :=
    (Int.eq_of_mul_eq_mul_left (by decide +kernel) eq).symm
  refine ⟨fp, res.low, sum, ?_, ?_, ?_, bot, top⟩
  · change (mul m m).toNat = _
    omega
  · change 2^149 ≤ val (mul m m)
    omega
  · -- The low word is the rounding error of the high word.
    have b := round_bounds rfl (T := s*s*2^103) (by omega) (by rw [F_inf]; omega)
    dsimp only at b
    have mg := value_fields (c := round F 1 (s*s*2^103)) (by omega)
    rw [mag] at mg
    rw [← mg] at b
    have p : 2^(round F 1 (s*s*2^103)/2^23 - 1) ≤ 2^128 := Nat.pow_le_pow_right (by decide) (by omega)
    exact error_small sum pos b.1 b.2.1 p

/-! The correction. -/

/-- Three products: `a^2`, `a^2/12`, and that times `m^2`. -/
theorem extra_near {a m : W} (fa : finite a) (fm : finite m) (y1 : 1/2^54 ≤ rv a*rv a) (y2 : rv a*rv a ≤ 1/2^20)
    (b1 : 1 ≤ rv m*rv m) (b2 : rv m*rv m ≤ 4) :
    let v := fmul (fmul 0x3daaaaab#32 (fmul a a)) (fmul m m)
    finite v ∧ Within (rv v - rv a*rv a*(rv m*rv m)/12) (46/10/2^24*(rv a*rv a*(rv m*rv m)/12)) := by
  dsimp only
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have c : finite 0x3daaaaab#32 ∧ rv 0x3daaaaab#32 = 11184811/2^27 := ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨f1, n1⟩ := mul_near (B := rv a*rv a) fa fa (by constructor <;> grind) (by grind)
  obtain ⟨f2, n2⟩ := mul_near (B := rv m*rv m) fm fm (by constructor <;> grind) (by grind)
  generalize rv a*rv a = y at *
  generalize rv m*rv m = b at *
  generalize fmul a a = p at *
  generalize fmul m m = h at *
  obtain ⟨f3, n3⟩ := mul_near (B := 834/10000*y) c.1 f1
    (by rw [c.2]; rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  rw [c.2] at n3
  generalize fmul 0x3daaaaab#32 p = q at *
  have e3 : Within (rv q - y/12) (2502/1000/2^24*(y/12)) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have wh : Within (rv h) (10001/10000*b) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wq : Within (rv q) (10001/10000*(y/12)) := by unfold Within at *; constructor <;> grind
  have z1 : 1/2^54 ≤ y*b := by
    have := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ b - 1 by grind); grind
  have z2 : y*b ≤ 1/2^18 := by
    have := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ 4 - b by grind); grind
  obtain ⟨f4, n4⟩ := mul_near (B := 1001/1000*(y*b/12)) f3 f2 ((wq.mul wh).mono (by grind)) (by grind)
  have d1 := e3.mul wh
  have d2 := (show Within (y/12) (y/12) by constructor <;> grind).mul n2
  refine ⟨f4, ?_⟩
  rw [show rv (fmul q h) - y*b/12 = (rv (fmul q h) - rv q*rv h) + (rv q - y/12)*rv h + y/12*(rv h - b) by grind]
  refine ((n4.add d1).add d2).mono ?_
  rw [hu]
  have t2 := Rat.mul_le_mul_of_nonneg_left t1 (show 0 ≤ y/12 by grind)
  grind

/-! The result. -/

theorem exponent_word {a : W} (h1 : 52 ≤ a.toNat/2^23) (h2 : a.toNat/2^23 < 114) :
    ((2#32 * ((a >>> 23) - 127#32)) - 1#32).toNat = 2^32 + 2*(a.toNat/2^23) - 255 ∧
      ((2#32 * ((a >>> 23) - 127#32)) - 1#32).toInt = 2*((a.toNat/2^23 : Nat) : Int) - 255 := by
  have w : ((2#32 * ((a >>> 23) - 127#32)) - 1#32).toNat = 2^32 + 2*(a.toNat/2^23) - 255 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (2#32 : W).toNat = 2 from rfl, show (127#32 : W).toNat = 127 from rfl, show (1#32 : W).toNat = 1 from rfl]
    generalize a.toNat/2^23 = e at *
    omega
  refine ⟨w, ?_⟩
  rw [BitVec.toInt_eq_toNat_cond, w]
  generalize a.toNat/2^23 = e at *
  split <;> omega

/-- The sum that is rounded, in units of `2^-149`: `m^2`, and `d` for the next term. -/
theorem low_code {a : W} (h1 : 52 ≤ a.toNat/2^23) (h2 : a.toNat/2^23 < 114) :
    let e := a.toNat/2^23
    let s := 2^23 + a.toNat % 2^23
    ∃ (T : Nat) (d : Int), (T : Int) = ((s*s*2^103 : Nat) : Int) + d ∧
      (low a).toNat = round F (2^(255-2*e)) (T*2^0) ∧ (e < 65 → d.natAbs < 2^103) ∧
      (65 ≤ e → e < 101 → d = 2^89) ∧
      (101 ≤ e → Within ((d : Rat)/2^149 - rv a*rv a*(((s*s : Nat) : Rat)/2^46)/12)
        (46/10/2^24*(rv a*rv a*(((s*s : Nat) : Rat)/2^46)/12))) := by
  dsimp only
  have lt := a.isLt
  obtain ⟨k1, k2⟩ := exponent_word h1 h2
  obtain ⟨fm, vm⟩ := significand_val a
  have s1 : 2^23 ≤ 2^23 + a.toNat % 2^23 := by omega
  have s2 : 2^23 + a.toNat % 2^23 < 2^24 := by omega
  have eA : a.toNat = a.toNat/2^23*2^23 + a.toNat % 2^23 := by omega
  obtain ⟨f1, f2, sum, code, big, sl, bot, top⟩ := square_words fm vm s1 s2
  have mm : rv (significand a)*rv (significand a) = (((2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) : Nat) : Rat)/2^46 := square_real vm
  have lo : 2^23*2^23 ≤ (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) := Nat.mul_le_mul s1 s1
  have hi : (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
  have X : finite 0x21800000#32 ∧ val 0x21800000#32 = 2^89 := ⟨by unfold finite; decide, by decide +kernel⟩
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have va : val a = ((2^23 + a.toNat % 2^23 : Nat) : Int)*2^(a.toNat/2^23 - 1) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_fields (by omega)]
    rw [Int.natCast_mul, Int.natCast_pow]; rfl
  unfold low
  have hiw : (asif_df_2prod (significand a) (significand a)).hi = fmul (significand a) (significand a) := rfl
  generalize hk : (2#32 * ((a >>> 23) - 127#32)) - 1#32 = k at *
  by_cases c : a.toNat/2^23 < 65
  · -- One scaling step does the rounding.
    rw [BitVec.ult, decide_eq_true (show a.toNat < (0x20800000#32 : W).toNat by change _ < 0x20800000; omega), cond_t]
    have ex : extra a = 0x21800000#32 := by
      unfold extra
      rw [BitVec.ule, decide_eq_false (by change ¬ 0x32800000 ≤ a.toNat; omega), cond_f]
    rw [ex]
    clear ex hk mm fm vm hiw va fa
    generalize asif_df_2prod (significand a) (significand a) = z at *
    obtain ⟨h, l⟩ := z
    dsimp only at *
    generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
    have key : finite (fadd l 0x21800000#32) ∧ fadd h (fadd l 0x21800000#32) = h ∧
        (val h + val (fadd l 0x21800000#32) - ((S*2^103 : Nat) : Int)).natAbs < 2^103 := by
      by_cases w : 2^120 ≤ (val l).natAbs
      · rw [absorb f2 X.1 (by rw [X.2]; omega)]
        refine ⟨f2, ?_, by omega⟩
        apply BitVec.eq_of_toNat_eq
        rw [add_code f1 f2 (by omega), sum, Int.natAbs_natCast, ite_eq_right (by omega), Nat.add_zero, code]
      · have wl : Within (rv l) (1/2^29) := by
          have b := Rat.natCast_le_natCast.mpr (show (val l).natAbs ≤ 2^120 by omega)
          push_cast at b
          unfold rv Within
          rcases natAbs_cases (val l) with e | e <;> rw [e] at b <;> constructor <;> grind
        have wx : rv 0x21800000#32 = 1/2^60 := by decide +kernel
        have t0 : 0 ≤ tiny := by decide +kernel
        have t1 : tiny ≤ 1/2^140 := by decide +kernel
        have hu : u = 8388609 / 140737488355328 := rfl
        obtain ⟨g, n⟩ := add_near (B := 1/2^28) f2 X.1
          (by rw [wx]; unfold Within at *; constructor <;> grind) (by decide +kernel)
        generalize fadd l 0x21800000#32 = l' at *
        have d : (val l' - val l).natAbs < 2^102 := by
          rw [wx] at n
          have n : Within (rv l' - rv l) (1/2^48) := by rw [hu] at n; unfold Within at *; constructor <;> grind
          apply Rat.natCast_lt_natCast.mp
          unfold rv Within at n
          rcases natAbs_cases (val l' - val l) with e | e <;> rw [e] <;> push_cast <;> grind
        exact ⟨g, absorb f1 g (by omega), by omega⟩
    obtain ⟨g, pr, d⟩ := key
    generalize fadd l 0x21800000#32 = l' at *
    have r := scale_code (k := k) (p := 0) (q := 255-2*(a.toNat/2^23)) ⟨f1, g, pr⟩ (by omega) (by omega)
      (by rw [k2]; omega) (by omega) (by omega)
    refine ⟨(val h + val l').natAbs, val h + val l' - ((S*2^103 : Nat) : Int), by omega, ?_, fun _ => d,
      fun h => by omega, fun h => by omega⟩
    rw [r, ite_eq_right (by omega), Nat.add_zero]
  · -- The sum of three words is rounded once, and the exponent is changed afterwards.
    rw [BitVec.ult, decide_eq_false (show ¬ a.toNat < (0x20800000#32 : W).toNat by change ¬ _ < 0x20800000; omega), cond_f]
    have E : finite (extra a) ∧ 0 < val (extra a) ∧ (val (extra a)).natAbs ≤ 2^140 ∧
        (a.toNat/2^23 < 101 → val (extra a) = 2^89) ∧
        (101 ≤ a.toNat/2^23 → Within ((val (extra a) : Rat)/2^149 - rv a*rv a*(rv (significand a)*rv (significand a))/12)
          (46/10/2^24*(rv a*rv a*(rv (significand a)*rv (significand a))/12))) := by
      unfold extra
      by_cases big : 101 ≤ a.toNat/2^23
      · rw [BitVec.ule, decide_eq_true (by change 0x32800000 ≤ a.toNat; omega), cond_t, hiw]
        have pw : (2:Int)^100 ≤ 2^(a.toNat/2^23 - 1) ∧ (2:Int)^(a.toNat/2^23 - 1) ≤ 2^112 := by
          constructor
          · exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 100 ≤ a.toNat/2^23 - 1 by omega)
          · exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.toNat/2^23 - 1 ≤ 112 by omega)
        have ra : 1/2^26 ≤ rv a ∧ rv a ≤ 1/2^13 := by
          have a1 : 2^23*2^100 ≤ val a := by
            rw [va]; exact Int.mul_le_mul (by omega) pw.1 (by decide) (by omega)
          have a2 : val a ≤ 2^24*2^112 := by
            rw [va]; exact Int.mul_le_mul (by omega) pw.2 (by omega) (by decide)
          have a1 := Rat.intCast_le_intCast.mpr a1
          have a2 := Rat.intCast_le_intCast.mpr a2
          push_cast at a1 a2
          unfold rv
          constructor <;> grind
        have y1 : 1/2^54 ≤ rv a*rv a := by
          have := Rat.mul_nonneg (show 0 ≤ rv a - 1/2^26 by grind) (show 0 ≤ rv a + 1/2^26 by grind); grind
        have y2 : rv a*rv a ≤ 1/2^26 := by
          have := Rat.mul_nonneg (show 0 ≤ 1/2^13 - rv a by grind) (show 0 ≤ 1/2^13 + rv a by grind); grind
        have b1 : 1 ≤ rv (significand a)*rv (significand a) := by
          rw [mm]; have := Rat.natCast_le_natCast.mpr lo; push_cast at this ⊢; grind
        have b2 : rv (significand a)*rv (significand a) ≤ 4 := by
          rw [mm]; have := Rat.natCast_le_natCast.mpr hi; push_cast at this ⊢; grind
        have n := extra_near fa fm y1 (by grind) b1 b2
        dsimp only at n
        obtain ⟨n1, n2⟩ := n
        have z1 := Rat.mul_nonneg (show 0 ≤ rv a*rv a by grind) (show 0 ≤ rv (significand a)*rv (significand a) - 1 by grind)
        have z2 := Rat.mul_nonneg (show 0 ≤ rv a*rv a by grind) (show 0 ≤ 4 - rv (significand a)*rv (significand a) by grind)
        generalize fmul (fmul 0x3daaaaab#32 (fmul a a)) (fmul (significand a) (significand a)) = v at *
        have p : 0 < rv v := by unfold Within at n2; grind
        have q : rv v ≤ 1/2^20 := by unfold Within at n2; grind
        refine ⟨n1, ?_, ?_, fun h => by omega, fun _ => n2⟩
        · apply Rat.intCast_lt_intCast.mp
          unfold rv at p; push_cast; grind
        · have := natAbs_le (w := v) (B := 1/2^20) (by constructor <;> grind)
          apply Rat.natCast_le_natCast.mp; push_cast; grind
      · rw [BitVec.ule, decide_eq_false (by change ¬ 0x32800000 ≤ a.toNat; omega), cond_f]
        exact ⟨X.1, by rw [X.2]; decide, by rw [X.2]; decide, fun _ => X.2, fun h => absurd h big⟩
    obtain ⟨g, e0, e1, e2, e3⟩ := E
    rw [mm] at e3
    generalize extra a = x at *
    clear hk mm fm vm hiw va fa X
    generalize asif_df_2prod (significand a) (significand a) = z at *
    obtain ⟨h, l⟩ := z
    dsimp only at *
    generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
    have r := LogTools.rto_sum f1 f2 g (by omega) (by omega) (by
      have : (2:Nat)^152 ≤ 2^240 := Nat.pow_le_pow_right (by decide) (by decide)
      omega)
    dsimp only at r
    obtain ⟨-, r, -⟩ := r
    rw [ite_eq_right (by omega), Nat.add_zero] at r
    have T0 : ((val h + val l + val x).natAbs : Int) = ((S*2^103 : Nat) : Int) + val x := by omega
    refine ⟨(val h + val l + val x).natAbs, val x, T0, ?_, fun h => absurd h c, fun _ => e2, e3⟩
    have c1 : 127*2^23 ≤ round F 1 (val h + val l + val x).natAbs :=
      Nat.le_trans bot (round_mono F (by decide) (by decide) (by omega))
    have c2 : round F 1 (val h + val l + val x).natAbs ≤ 130*2^23 := by
      have e := round_exact F (d := 1) (i := 130*2^23) (by decide) (by decide)
      refine Nat.le_trans (round_mono F (e := 1) (b := 1*value F.n (130*2^23)) (by decide) (by decide) ?_) (Nat.le_of_eq e)
      rw [show value F.n (130*2^23) = 2^152 by decide +kernel]; omega
    symm
    refine round_shift (c := round F 1 (val h + val l + val x).natAbs) rfl (by omega) ?_ ?_ ?_ (by rw [F_inf]; omega)
    all_goals rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r, k1]
    · generalize round F 1 (val h + val l + val x).natAbs = R at *
      generalize a.toNat/2^23 = e at *
      omega
    · generalize round F 1 (val h + val l + val x).natAbs = R at *
      generalize a.toNat/2^23 = e at *
      omega
    · rw [F_inf]
      generalize round F 1 (val h + val l + val x).natAbs = R at *
      generalize a.toNat/2^23 = e at *
      omega

end AsIf.Coshm1
