import AsIf.TPU.HLO.SoftSmall64

/-!
The comparisons, the rounding to an integral value and the conversions of `Soft32`, which use
integers only, are those of `AsIf.MathCore` for all words. `soft32_to_i32` also agrees where C does
not define the conversion, since both sides take the low bits of the same integer. The steps on
natural numbers are those of `SoftSmall64`.
-/

namespace AsIf.Math64.SoftSmall32
open Grid Format Fused EFT Widen Soft32
open SoftSmall (near nearestInt_signed value_code value_unit value_div value_big value_cut
  near_step)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y : W}

/-! ## Comparisons -/

theorem word_nan (h : S.inf < x.toNat % S.sign) : Ordered.word S x.toNat = 0 := Ordered.word_nan h

theorem word_fin (h : ¬ S.inf < x.toNat % S.sign) : Ordered.word S x.toNat =
    if 2^31 ≤ x.toNat then S.inf + 1 - x.toNat % 2^31 else S.inf + 1 + x.toNat % 2^31 := by
  rw [Ordered.word_of_nonnan S (show x.toNat < 2 * S.sign from x.isLt) (Nat.le_of_not_lt h)]
  unfold Ordered.signed Ordered.zero
  simp only [decide_eq_true_eq]
  rfl

theorem mag_same (x : W) : (x == x &&& 0x7fffffff#32) = decide (x.toNat < 2^31) := by
  have e := MathCore.mag_eq x
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, e]
  omega

theorem key_eq (x : W) : (soft32_key x).toNat =
    if 2^31 ≤ x.toNat then 2^31 - x.toNat % 2^31 else 2^31 + x.toNat % 2^31 := by
  have e := MathCore.mag_eq x
  unfold soft32_key
  dsimp only
  rw [mag_same]
  by_cases h : x.toNat < 2^31
  · rw [decide_eq_true h, Bool.cond_true, ite_eq_right (by omega), BitVec.toNat_add, e,
      show (0x80000000#32).toNat = 2^31 from rfl]
    omega
  · rw [decide_eq_false h, Bool.cond_false, ite_eq_left (by omega), BitVec.toNat_sub, e,
      show (0x80000000#32).toNat = 2^31 from rfl]
    omega

theorem ordered_eq (x y : W) : soft32_ordered x y =
    decide (¬ S.inf < x.toNat % S.sign ∧ ¬ S.inf < y.toNat % S.sign) := by
  have a := nan_test x
  have b := nan_test y
  unfold soft32_nan at a b
  unfold soft32_ordered
  rw [a, b, ← Bool.decide_or, ← decide_not]
  exact decide_eq_decide.mpr not_or

/-- The keys of two words that are not NaNs have the order of the numbers. -/
theorem key_order (x y : W) :
    (soft32_ordered x y = true → 0 < Ordered.word S x.toNat ∧
      ((soft32_key x).toNat < (soft32_key y).toNat ↔
        Ordered.word S x.toNat < Ordered.word S y.toNat) ∧
      ((soft32_key x).toNat = (soft32_key y).toNat ↔
        Ordered.word S x.toNat = Ordered.word S y.toNat)) ∧
    (soft32_ordered x y = false → Ordered.word S x.toNat = 0 ∨ Ordered.word S y.toNat = 0) := by
  have inf : S.inf = 0x7f800000 := rfl
  have sign : S.sign = 2^31 := rfl
  rw [ordered_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hx, hy⟩
    rw [key_eq, key_eq, word_fin hx, word_fin hy]
    rw [inf, sign] at hx hy
    rw [inf]
    split <;> split <;> omega
  · intro h
    by_cases hx : S.inf < x.toNat % S.sign
    · exact .inl (word_nan hx)
    · exact .inr (word_nan (by omega))

/-- **`soft32_lt` is `<` of binary32**, for all pairs of words. -/
theorem _root_.AsIf.Math64.Soft32.soft32_lt_eq (x y : W) : soft32_lt x y = flt x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft32_lt flt Ordered.ordLt
  rw [show BitVec.ult (soft32_key x) (soft32_key y) =
    decide ((soft32_key x).toNat < (soft32_key y).toNat) from BitVec.ult_eq_decide ..]
  change _ = decide (0 < Ordered.word S x.toNat ∧ Ordered.word S x.toNat < Ordered.word S y.toNat)
  cases h : soft32_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-- **`soft32_le` is `<=` of binary32.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_le_eq (x y : W) : soft32_le x y = fle x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft32_le fle Ordered.ordLe
  rw [show BitVec.ule (soft32_key x) (soft32_key y) =
    decide ((soft32_key x).toNat ≤ (soft32_key y).toNat) from BitVec.ule_eq_decide ..]
  change _ = decide (0 < Ordered.word S x.toNat ∧ Ordered.word S x.toNat ≤ Ordered.word S y.toNat)
  cases h : soft32_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-- **`soft32_eq` is `==` of binary32.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_eq_eq (x y : W) : soft32_eq x y = feq x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft32_eq feq Ordered.ordEq
  rw [show (soft32_key x == soft32_key y) =
    decide ((soft32_key x).toNat = (soft32_key y).toNat) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]]
  change _ = decide (0 < Ordered.word S x.toNat ∧ Ordered.word S x.toNat = Ordered.word S y.toNat)
  cases h : soft32_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-! ## Rounding to an integral value -/

theorem signed_scale (s : Bool) (a b : Nat) : signed s (a*b) = signed s a * (b : Int) := by
  cases s <;> simp [signed, Int.neg_mul]

theorem shift_right (i n : W) : (i >>> n.toNat).toNat = i.toNat / 2^n.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- An integer that is a number, with the sign of a zero. -/
theorem integer_code {s : Bool} {N c : Nat} (h : c ≤ S.inf) (e : value S.n c = N*2^149) :
    MathCore.ofInteger (signed s N) s = BitVec.ofNat 32 (S.pack s c) := by
  have r : round S 1 (N*2^149) = c := by
    rw [← e, ← Nat.one_mul (value S.n c)]
    exact round_exact S Nat.one_pos h
  have scale : signed s N * 2^149 = signed s (N*2^149) := by
    rw [signed_scale, Int.natCast_pow]
    rfl
  apply BitVec.eq_of_toNat_eq
  unfold MathCore.ofInteger
  rw [Lane.stored, scale, negative_signed, signed_natAbs, BitVec.toNat_ofNat,
    show round Lane.F 1 (N*2^149) = c from r]
  symm
  apply Nat.mod_eq_of_lt
  change S.pack s c < _
  rw [show S.inf = 0x7f800000 from rfl] at h
  unfold Format.pack
  rw [show S.sign = 2^31 from rfl]
  split <;> omega

/-- A finite word, rounded by `f` to the integer `N` that has the code `c`. -/
theorem integral_fin {f : Int → Int} {N c : Nat} (h : x.toNat % S.sign < S.inf)
    (hf : f (signed (sg x) (value S.n (x.toNat % S.sign))) = signed (sg x) N)
    (hc : c ≤ S.inf) (e : value S.n c = N*2^149) :
    MathCore.integral f x = BitVec.ofNat 32 (S.pack (sg x) c) := by
  unfold MathCore.integral
  change (if x.toNat % S.sign < S.inf then
    MathCore.ofInteger (f (Lane.val x)) (sg x) else _) = _
  rw [ite_eq_left h, val_word, hf]
  exact integer_code hc e

theorem integral_nan {f : Int → Int} (h : S.inf < x.toNat % S.sign) :
    MathCore.integral f x = 0x7fc00000#32 := by
  unfold MathCore.integral
  change (if x.toNat % S.sign < S.inf then _ else if x.toNat % S.sign = S.inf then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem integral_inf {f : Int → Int} (h : x.toNat % S.sign = S.inf) :
    MathCore.integral f x = x := by
  unfold MathCore.integral
  change (if x.toNat % S.sign < S.inf then _ else if x.toNat % S.sign = S.inf then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left h]

/-- A word that is an integer already. -/
theorem integral_big {f : Int → Int} (h : 0x4b000000 ≤ x.toNat % S.sign)
    (nan : ¬ S.inf < x.toNat % S.sign)
    (hf : ∀ N, f (signed (sg x) (N*2^149)) = signed (sg x) N) : MathCore.integral f x = x := by
  by_cases hi : x.toNat % S.sign = S.inf
  · exact integral_inf hi
  have big := value_big (p := 23) (q := 149) (i := x.toNat % S.sign)
    (n := x.toNat % S.sign / 2^23 - 150) (by omega) (by omega)
  rw [integral_fin (by omega) (by rw [show S.n = 2^23 from rfl, big]; exact hf _) (by omega) big,
    word_pack]

theorem value_half : value S.n 0x3f000000 = 2^148 := by decide +kernel
theorem value_one : value S.n 0x3f800000 = 2^149 := by decide +kernel

/-- The step of the code: the bits above `n`, raised by `u`, with the sign in front. -/
theorem join_code {q n : W} {s : Bool} {c : Nat} (hc : c ≤ S.inf) (e : q.toNat*2^n.toNat = c) :
    signBit s ||| (q <<< n.toNat) = BitVec.ofNat 32 (S.pack s c) := by
  have t : (q <<< n.toNat).toNat = c := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e]
    apply Nat.mod_eq_of_lt
    rw [show S.inf = 0x7f800000 from rfl] at hc
    omega
  rw [← t]
  exact signed_word s (by rw [t]; exact hc)

/-- The exponent and the shift of a number from 1 to `2^23`. -/
theorem shift_count {i : W} (lo : 0x3f800000 ≤ i.toNat) (hi : i.toNat < 0x4b000000) :
    (150#32 - (i >>> 23)).toNat + i.toNat/2^23 = 150 ∧ 1 ≤ (150#32 - (i >>> 23)).toNat ∧
      (150#32 - (i >>> 23)).toNat ≤ 23 := by
  have e : (i >>> 23).toNat = i.toNat/2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_sub, e, show (150#32).toNat = 150 from rfl]
  omega

/-- The bits below `n`. -/
theorem cut_eq (i n : W) : ((i >>> n.toNat) <<< n.toNat).toNat = i.toNat/2^n.toNat*2^n.toNat ∧
    i.toNat/2^n.toNat*2^n.toNat + i.toNat % 2^n.toNat = i.toNat := by
  have dm := Nat.div_add_mod i.toNat (2^n.toNat)
  rw [Nat.mul_comm] at dm
  refine ⟨?_, dm⟩
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, shift_right]
  apply Nat.mod_eq_of_lt
  have := i.isLt
  omega

/-- **`soft32_rint` rounds to the nearest integer, ties to even.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_rint_eq (x : W) : soft32_rint x = rintf x := by
  have inf : S.inf = 0x7f800000 := rfl
  have ex := Soft32.mag_eq x
  have hn := nan_test x
  unfold soft32_nan at hn
  unfold soft32_rint MathCore.rintf
  dsimp only
  rw [hn, sign_of]
  by_cases c1 : S.inf < x.toNat % S.sign
  · rw [decide_eq_true c1, Bool.cond_true, integral_nan c1]
  rw [decide_eq_false c1, Bool.cond_false,
    show BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = decide (0x4b000000 ≤ x.toNat % S.sign) by
      rw [← ex]; exact BitVec.ule_eq_decide ..]
  by_cases c2 : 0x4b000000 ≤ x.toNat % S.sign
  · rw [decide_eq_true c2, Bool.cond_true, integral_big c2 c1]
    intro N
    have : near (N*2^149) (2^149) = N := by
      have pos : 0 < 2^149 := Nat.two_pow_pos _
      unfold near
      rw [Nat.mul_div_cancel _ pos, Nat.mul_mod_left, ite_eq_right (by omega)]
    exact (nearestInt_signed _ _ (Nat.two_pow_pos 149)).trans (by rw [this])
  have fin : x.toNat % S.sign < S.inf := by omega
  have code {N c : Nat} (hN : near (value S.n (x.toNat % S.sign)) (2^149) = N) (hc : c ≤ S.inf)
      (e : value S.n c = N*2^149) : MathCore.integral (MathCore.nearestInt · (2^149)) x =
        BitVec.ofNat 32 (S.pack (sg x) c) :=
    integral_fin fin ((nearestInt_signed _ _ (Nat.two_pow_pos 149)).trans (by rw [hN])) hc e
  rw [decide_eq_false c2, Bool.cond_false,
    show BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32 = decide (x.toNat % S.sign ≤ 0x3f000000) by
      rw [← ex]; exact BitVec.ule_eq_decide ..,
    show BitVec.ult (x &&& 0x7fffffff#32) 0x3f800000#32 = decide (x.toNat % S.sign < 0x3f800000) by
      rw [← ex]; exact BitVec.ult_eq_decide ..]
  by_cases c3 : x.toNat % S.sign ≤ 0x3f000000
  · have v := monotone S.nt c3
    rw [value_half] at v
    rw [decide_eq_true c3, Bool.cond_true, zero_word]
    refine (code (N := 0) ?_ (Nat.zero_le _) (by simp [value])).symm
    unfold near
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
  rw [decide_eq_false c3, Bool.cond_false]
  by_cases c4 : x.toNat % S.sign < 0x3f800000
  · have v := increasing S.nt (Nat.lt_of_not_le c3)
    have w := increasing S.nt c4
    rw [value_half] at v
    rw [value_one] at w
    rw [decide_eq_true c4, Bool.cond_true]
    refine Eq.trans ?_ (code (N := 1) (c := 0x3f800000) ?_ (by decide) (by
      rw [value_one, Nat.one_mul])).symm
    · cases sg x <;> decide +kernel
    · unfold near
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  rw [decide_eq_false c4, Bool.cond_false]
  rw [← ex] at c2 c4 code
  generalize x &&& 0x7fffffff#32 = i at *
  obtain ⟨n0, n1, n2⟩ := shift_count (by omega) (Nat.lt_of_not_le c2)
  generalize 150#32 - (i >>> 23) = n at *
  obtain ⟨t1, t2⟩ := cut_eq i n
  have rl := Nat.mod_lt i.toNat (Nat.two_pow_pos n.toNat)
  have hr : (i - ((i >>> n.toNat) <<< n.toNat)).toNat = i.toNat % 2^n.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), t1]
    omega
  have hh : (1#32 <<< (n - 1#32).toNat).toNat = 2^(n.toNat - 1) := by
    have p : 2^(n.toNat - 1) ≤ 2^22 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
      show (2^32 - 1 + n.toNat) % 2^32 = n.toNat - 1 by omega, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have hq := shift_right i n
  have step := near_step (p := 23) (q := 149) (i := i.toNat) (n := n.toNat) (by omega) (by omega) n2
    n1 (by omega)
  have cut (u : Nat) (hu : u ≤ 1) := value_cut (p := 23) (q := 149) (i := i.toNat) (n := n.toNat)
    (u := u) (by omega) (by omega) n2 hu
  have pn : 2^n.toNat ≤ 2^23 := Nat.pow_le_pow_right (by decide) n2
  generalize i - ((i >>> n.toNat) <<< n.toNat) = r at hr
  generalize 1#32 <<< (n - 1#32).toNat = h at hh
  generalize i >>> n.toNat = q at *
  have odd : (q &&& 1#32 != 0#32) = decide (i.toNat/2^n.toNat % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, and_one, hq]
    change ¬ _ = 0 ↔ _
    omega
  have eq : (r == h) = decide (i.toNat % 2^n.toNat = 2^(n.toNat - 1)) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hr, hh]
  rw [show BitVec.ult h r = decide (2^(n.toNat - 1) < i.toNat % 2^n.toNat) by
    rw [← hh, ← hr]; exact BitVec.ult_eq_decide .., eq, odd, ← Bool.decide_and, ← Bool.decide_or]
  by_cases up : 2^(n.toNat - 1) < i.toNat % 2^n.toNat ∨
      (i.toNat % 2^n.toNat = 2^(n.toNat - 1) ∧ i.toNat/2^n.toNat % 2 = 1)
  · rw [ite_eq_left up] at step
    have le : (i.toNat/2^n.toNat + 1)*2^n.toNat ≤ S.inf := by rw [Nat.add_mul, inf]; omega
    rw [decide_eq_true up, Bool.cond_true, code step le (cut 1 (Nat.le_refl _))]
    refine join_code le ?_
    rw [BitVec.toNat_add, hq, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
    have := Nat.div_le_self i.toNat (2^n.toNat)
    omega
  · rw [ite_eq_right up] at step
    have le : (i.toNat/2^n.toNat + 0)*2^n.toNat ≤ S.inf := by rw [Nat.add_zero, inf]; omega
    rw [decide_eq_false up, Bool.cond_false, code step le (cut 0 (by decide))]
    exact join_code le (by rw [hq, Nat.add_zero])

/-- The integer part of a signed number, down. -/
theorem floor_signed (s : Bool) (v : Nat) {d : Nat} (hd : 0 < d) :
    signed s v / (d : Int) = signed s (v/d + if s = true ∧ v % d ≠ 0 then 1 else 0) := by
  have dm := Nat.div_add_mod v d
  have lt := Nat.mod_lt v hd
  generalize v / d = q at *
  generalize v % d = r at *
  cases s
  · simp only [signed, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
    exact ((Int.ediv_emod_unique (a := (v : Int)) (b := (d : Int)) (q := (q : Int))
      (r := (r : Int)) (by omega)).mpr ⟨by rw [← dm]; simp [Int.add_comm], by omega, by omega⟩).1
  · simp only [signed, true_and, ↓reduceIte]
    by_cases r0 : r = 0
    · rw [ite_eq_right (by omega), Nat.add_zero]
      exact ((Int.ediv_emod_unique (a := -(v : Int)) (b := (d : Int)) (q := -(q : Int))
        (r := 0) (by omega)).mpr ⟨by rw [← dm, r0]; simp [Int.mul_neg], by omega, by omega⟩).1
    · rw [ite_eq_left r0]
      have := ((Int.ediv_emod_unique (a := -(v : Int)) (b := (d : Int)) (q := -(q : Int) - 1)
        (r := (d : Int) - r) (by omega)).mpr
          ⟨by rw [← dm]; simp [Int.mul_neg, Int.mul_sub]; omega, by omega, by omega⟩).1
      rw [this]
      omega

/-- A number is an integer if the code has no bit below `n`. -/
theorem value_rest {p q i n : Nat} (h : 2^p ≤ i) (hn : n + i/2^p = q + 1) (hp : n ≤ p) :
    value (2^p) i % 2^q = 0 ↔ i % 2^n = 0 := by
  obtain ⟨E, a, b, c⟩ := value_unit h hn
  rw [a, b, Nat.mul_mod_mul_right]
  have e : 2^p = 2^n*2^(p-n) := by rw [← Nat.pow_add]; congr 1; omega
  have mo : i % 2^n = (2^p + i % 2^p) % 2^n := by
    conv => lhs; rw [c, e, Nat.mul_assoc, Nat.add_comm]
    rw [Nat.add_mul_mod_self_left, ← e]
  rw [mo]
  have := Nat.two_pow_pos E
  constructor
  · intro h
    exact (Nat.mul_eq_zero.mp h).resolve_right (by omega)
  · intro h
    rw [h, Nat.zero_mul]

/-- **`soft32_floor` rounds down to an integer.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_floor_eq (x : W) : soft32_floor x = floorf x := by
  have inf : S.inf = 0x7f800000 := rfl
  have pos : 0 < 2^149 := Nat.two_pow_pos _
  have ex := Soft32.mag_eq x
  have hn := nan_test x
  have down (v : Nat) : signed (sg x) v / (2:Int)^149 =
      signed (sg x) (v/2^149 + if sg x = true ∧ v % 2^149 ≠ 0 then 1 else 0) := by
    rw [← floor_signed (sg x) v pos, Int.natCast_pow]
    rfl
  unfold soft32_nan at hn
  unfold soft32_floor MathCore.floorf
  dsimp only
  rw [hn, sign_of]
  by_cases c1 : S.inf < x.toNat % S.sign
  · rw [decide_eq_true c1, Bool.cond_true, integral_nan c1]
  rw [decide_eq_false c1, Bool.cond_false, zero_test,
    show BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = decide (0x4b000000 ≤ x.toNat % S.sign) by
      rw [← ex]; exact BitVec.ule_eq_decide .., ← Bool.decide_or]
  have fin (h : ¬ 0x4b000000 ≤ x.toNat % S.sign) : x.toNat % S.sign < S.inf := by omega
  by_cases c2 : 0x4b000000 ≤ x.toNat % S.sign ∨ x.toNat % S.sign = 0
  · rw [decide_eq_true c2, Bool.cond_true]
    by_cases c0 : x.toNat % S.sign = 0
    · rw [integral_fin (N := 0) (c := 0) (by omega) (by
        rw [down, c0]; simp [value]) (Nat.zero_le _) (by simp [value]), ← c0, word_pack]
    · rw [integral_big (by omega) c1]
      intro N
      rw [down, Nat.mul_div_cancel _ pos, Nat.mul_mod_left, ite_eq_right (by simp), Nat.add_zero]
  have code {N c : Nat} (hN : value S.n (x.toNat % S.sign)/2^149 +
      (if sg x = true ∧ value S.n (x.toNat % S.sign) % 2^149 ≠ 0 then 1 else 0) = N)
      (hc : c ≤ S.inf) (e : value S.n c = N*2^149) :
      MathCore.integral (· / 2^149) x = BitVec.ofNat 32 (S.pack (sg x) c) :=
    integral_fin (fin (by omega)) ((down _).trans (by rw [hN])) hc e
  rw [decide_eq_false c2, Bool.cond_false,
    show BitVec.ult (x &&& 0x7fffffff#32) 0x3f800000#32 = decide (x.toNat % S.sign < 0x3f800000) by
      rw [← ex]; exact BitVec.ult_eq_decide ..]
  by_cases c4 : x.toNat % S.sign < 0x3f800000
  · have w := increasing S.nt c4
    have v : 0 < value S.n (x.toNat % S.sign) := Division.positive S.nt (by omega)
    rw [value_one] at w
    rw [decide_eq_true c4, Bool.cond_true]
    rw [Nat.div_eq_of_lt w, Nat.mod_eq_of_lt w] at code
    cases s : sg x
    · rw [s] at code
      exact (code (N := 0) (c := 0) (by simp) (Nat.zero_le _) (by simp [value])).symm
    · rw [s] at code
      exact (code (N := 1) (c := 0x3f800000) (by rw [ite_eq_left ⟨rfl, by omega⟩]) (by decide)
        (by rw [value_one, Nat.one_mul])).symm
  rw [decide_eq_false c4, Bool.cond_false]
  rw [← ex] at c2 c4 code
  generalize x &&& 0x7fffffff#32 = i at *
  obtain ⟨n0, n1, n2⟩ := shift_count (i := i) (by omega) (by omega)
  generalize 150#32 - (i >>> 23) = n at *
  obtain ⟨t1, t2⟩ := cut_eq i n
  have rl := Nat.mod_lt i.toNat (Nat.two_pow_pos n.toNat)
  have hq := shift_right i n
  have whole := value_div (p := 23) (q := 149) (i := i.toNat) (n := n.toNat) (by omega) (by omega)
  have rest := value_rest (p := 23) (q := 149) (i := i.toNat) (n := n.toNat) (by omega)
    (by omega) n2
  have cut (u : Nat) (hu : u ≤ 1) := value_cut (p := 23) (q := 149) (i := i.toNat) (n := n.toNat)
    (u := u) (by omega) (by omega) n2 hu
  have pn : 2^n.toNat ≤ 2^23 := Nat.pow_le_pow_right (by decide) n2
  rw [show S.n = 2^23 from rfl, whole] at code
  simp only [ne_eq, rest] at code
  have test : (signBit (sg x) != 0#32 && (i >>> n.toNat) <<< n.toNat != i) =
      decide (sg x = true ∧ ¬ i.toNat % 2^n.toNat = 0) := by
    have a : (signBit (sg x) != 0#32) = decide (sg x = true) := by cases sg x <;> rfl
    have b : ((i >>> n.toNat) <<< n.toNat != i) = decide (¬ i.toNat % 2^n.toNat = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, t1]
      omega
    rw [a, b, ← Bool.decide_and]
  rw [test]
  generalize i >>> n.toNat = q at *
  by_cases up : sg x = true ∧ ¬ i.toNat % 2^n.toNat = 0
  · have le : (i.toNat/2^n.toNat + 1)*2^n.toNat ≤ S.inf := by rw [Nat.add_mul, inf]; omega
    rw [decide_eq_true up, Bool.cond_true, code (by rw [ite_eq_left up]) le (cut 1 (Nat.le_refl _))]
    refine join_code le ?_
    rw [BitVec.toNat_add, hq, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
    have := Nat.div_le_self i.toNat (2^n.toNat)
    omega
  · have le : (i.toNat/2^n.toNat + 0)*2^n.toNat ≤ S.inf := by rw [Nat.add_zero, inf]; omega
    rw [decide_eq_false up, Bool.cond_false, code (by rw [ite_eq_right up]) le (cut 0 (by decide))]
    exact join_code le (by rw [hq, Nat.add_zero])

/-! ## Conversions -/

/-- The low bits of the integer part of a magnitude. -/
theorem trunc_word (i : W) (hi : i.toNat < 2^31) :
    let e := i >>> 23
    let m := (i &&& 0x7fffff#32) ||| 0x800000#32
    (cond (BitVec.ult e 150#32) (m >>> (150#32 - e).toNat) (m <<< (e - 150#32).toNat)).toNat =
      value S.n i.toNat / 2^149 % 2^32 := by
  have e : (i >>> 23).toNat = i.toNat/2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm : ((i &&& 0x7fffff#32) ||| 0x800000#32).toNat = 2^23 + i.toNat % 2^23 := by
    have f := MathCore.frac_eq i
    rw [BitVec.or_comm, MathCore.or_eq_add (k := 23) (by omega) (by decide), f]
    rfl
  have o : (150#32).toNat = 150 := rfl
  dsimp only
  generalize (i &&& 0x7fffff#32) ||| 0x800000#32 = m at *
  generalize i >>> 23 = k at *
  rw [show BitVec.ult k 150#32 = decide (k.toNat < 150) from BitVec.ult_eq_decide ..,
    show S.n = 2^23 from rfl]
  by_cases c : k.toNat < 150
  · have hs : (150#32 - k).toNat = 150 - k.toNat := by rw [BitVec.toNat_sub]; omega
    rw [decide_eq_true c, Bool.cond_true, shift_right, hs, hm]
    have big := Nat.div_le_self (2^23 + i.toNat % 2^23) (2^(150 - k.toNat))
    by_cases z : i.toNat < 2^23
    · have v := value_code (p := 23) (k := 0) (m := i.toNat) (.inl rfl) (by omega)
      rw [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at v
      rw [v, show k.toNat = 0 by omega, Nat.div_eq_of_lt (a := i.toNat) (by omega),
        Nat.div_eq_of_lt (by omega)]
    · rw [value_div (n := 150 - k.toNat) (by omega) (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hs : (k - 150#32).toNat = k.toNat - 150 := by rw [BitVec.toNat_sub]; omega
    rw [decide_eq_false c, Bool.cond_false, BitVec.toNat_shiftLeft, hs, hm, Nat.shiftLeft_eq,
      value_big (n := k.toNat - 150) (q := 149) (by omega) (by omega),
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **`soft32_to_i32` is the conversion to an integer.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_to_i32_eq (x : W) :
    soft32_to_i32 x = MathCore.toInt x := by
  have ex := Soft32.mag_eq x
  have t := trunc_word (x &&& 0x7fffffff#32) (by
    rw [ex]; exact Nat.mod_lt _ (by decide))
  have frac : (x &&& 0x7fffffff#32) &&& 0x7fffff#32 = x &&& 0x7fffff#32 := by
    rw [BitVec.and_assoc]; rfl
  dsimp only at t
  rw [frac, ex] at t
  have cut : (signed (sg x) (value S.n (x.toNat % S.sign))).tdiv (2^149) =
      signed (sg x) (value S.n (x.toNat % S.sign) / 2^149) := by
    generalize value S.n (x.toNat % S.sign) = v
    rw [show (2:Int)^149 = ((2^149 : Nat) : Int) from rfl]
    generalize 2^149 = d
    cases sg x <;> simp [signed, Int.neg_tdiv]
  unfold soft32_to_i32 MathCore.toInt
  dsimp only
  rw [sign_of, val_word, cut]
  generalize cond (BitVec.ult ((x &&& 0x7fffffff#32) >>> 23) 150#32) _ _ = v at t ⊢
  generalize value S.n (x.toNat % S.sign) / 2^149 = N at t ⊢
  have e : v = BitVec.ofNat 32 N := BitVec.eq_of_toNat_eq (by rw [t, BitVec.toNat_ofNat])
  rw [e]
  cases sg x
  · change BitVec.ofNat 32 N = BitVec.ofInt 32 (N : Int)
    rw [BitVec.ofInt_natCast]
  · change 0#32 - BitVec.ofNat 32 N = BitVec.ofInt 32 (-(N : Int))
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.zero_sub]

/-- The rounded integer `v`. -/
theorem of_word (v : W) :
    (soft32_of_u32 v).toNat = round S 1 (v.toNat*2^149) ∧ (soft32_of_u32 v).toNat ≤ S.inf := by
  have key : (soft32_of_u32 v).toNat = round S 1 (v.toNat*2^149) := by
    unfold soft32_of_u32
    by_cases z : v = 0#32
    · rw [z, beq_self_eq_true, Bool.cond_true]
      exact (by rw [show (0#32).toNat = 0 from rfl, Nat.zero_mul, round_zero Nat.one_pos])
    · have pos : 0 < v.toNat := Nat.pos_of_ne_zero fun h => z (BitVec.eq_of_toNat_eq h)
      rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false, store_round pos (by decide)]
      apply round_ratio S (Nat.two_pow_pos 8) Nat.one_pos
      rw [show (157#32).toNat = 149 + 8 from rfl, Nat.pow_add, Nat.mul_one, Nat.mul_assoc]
  exact ⟨key, by rw [key]; exact round_le Nat.one_pos⟩

theorem of_integer {n : Int} : MathCore.ofInteger n false =
    BitVec.ofNat 32 (S.pack (decide (n < 0)) (round S 1 (n.natAbs*2^149))) := by
  apply BitVec.eq_of_toNat_eq
  have m : (n * 2^149).natAbs = n.natAbs*2^149 := by
    rw [Int.natAbs_mul]
    rfl
  have s : negative (n * 2^149) false = decide (n < 0) := by
    unfold negative
    rw [Bool.and_false, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)
  have le := round_le (N := n.natAbs*2^149) Nat.one_pos
  unfold MathCore.ofInteger
  rw [Lane.stored, s, m, BitVec.toNat_ofNat]
  symm
  apply Nat.mod_eq_of_lt
  unfold Format.pack
  rw [show S.sign = 2^31 from rfl]
  split <;> omega

/-- **`soft32_of_u32` is the rounded value of an unsigned integer.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_of_u32_eq (v : W) :
    soft32_of_u32 v = MathCore.ofUInt v := by
  unfold MathCore.ofUInt
  rw [of_integer, decide_eq_false (by omega), Int.natAbs_natCast, ← (of_word v).1]
  change _ = BitVec.ofNat 32 (soft32_of_u32 v).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`soft32_of_i32` is the rounded value of a signed integer.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_of_i32_eq (v : W) :
    soft32_of_i32 v = MathCore.ofInt v := by
  have lv := v.isLt
  have sign : sg v = decide (v.toInt < 0) := by
    unfold sg
    rw [show S.sign = 2^31 from rfl, BitVec.toInt_eq_toNat_cond]
    exact decide_eq_decide.mpr (by split <;> omega)
  have mag : (cond (signBit (sg v) == 0#32) v (0#32 - v)).toNat = v.toInt.natAbs := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : 2^31 ≤ v.toNat
    · rw [show sg v = true from decide_eq_true h, show (signBit true == 0#32) = false from rfl,
        Bool.cond_false, BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
      split <;> omega
    · rw [show sg v = false from decide_eq_false h, show (signBit false == 0#32) = true from rfl,
        Bool.cond_true]
      split <;> omega
  unfold soft32_of_i32 MathCore.ofInt
  dsimp only
  rw [sign_of, of_integer, ← sign, ← mag]
  generalize cond (signBit (sg v) == 0#32) v (0#32 - v) = u
  rw [← (of_word u).1]
  exact signed_word _ (of_word u).2

end AsIf.Math64.SoftSmall32
