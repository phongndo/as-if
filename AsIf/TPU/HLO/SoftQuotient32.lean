import AsIf.TPU.HLO.SoftFused32
import AsIf.TPU.HLO.SoftQuotient64

/-!
`soft32_div` and `soft32_sqrt` are the quotient and the square root of binary32 for all words, bit
by bit, with the same word for every NaN result. The loops and the step from the digits to the exact
number are those of `SoftQuotient64`, and `soft32_store` and `soft32_place` round once.
-/

namespace AsIf.Math64.SoftQuotient32
open Grid Format Widen SoftQuotient
open Soft32 (sg signBit sign_mul nan_test inf_test zero_test inf_word zero_word signed_word
  clz_eq and_one part_eq round_zero round_le store_round place_round)

set_option exponentiation.threshold 2200

/-- A shift that puts the highest bit of a word at position `p`. -/
theorem shift_top {m n : W} {p : Nat} (h0 : 0 < m.toNat) (hn : n.toNat + m.toNat.log2 = p)
    (hp : p < 32) : (m <<< n.toNat).toNat = m.toNat*2^n.toNat ∧ 2^p ≤ m.toNat*2^n.toNat ∧
      m.toNat*2^n.toNat < 2^(p+1) := by
  have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have lo : 2^p ≤ m.toNat*2^n.toNat := by
    calc 2^p = 2^m.toNat.log2*2^n.toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  have hi : m.toNat*2^n.toNat < 2^(p+1) := by
    calc m.toNat*2^n.toNat < 2^(m.toNat.log2+1)*2^n.toNat :=
          Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^(p+1) := by rw [← Nat.pow_add]; congr 1; omega
  have : 2^(p+1) ≤ 2^32 := Nat.pow_le_pow_right (by decide) hp
  refine ⟨?_, lo, hi⟩
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Quotients -/

/-- The exponents of the operands and of the quotient. `p - n` is the signed exponent. -/
theorem quotient_units {a b u v x y e g s t p n : Nat} (ha : 2*a = u*2^e) (hb : 2*b = v*2^g)
    (hx : x = u*2^s) (hy : y = v*2^t) (hp : p + g + s = e + 130 + t + n) :
    a*2^149*2^(8+n)*2^(1+s+t) = x*2^27*2^(g+p+s) ∧ b*2^p*2^(1+s+t) = y*2^(g+p+s) := by
  constructor
  · calc a*2^149*2^(8+n)*2^(1+s+t) = 2*a*2^(149+(8+n)+s+t) := by
          rw [Nat.mul_comm 2 a, Nat.mul_assoc a 2, ← Nat.pow_succ']
          simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ = x*2^27*2^(g+p+s) := by
          rw [ha, hx]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  · calc b*2^p*2^(1+s+t) = 2*b*2^(p+s+t) := by
          rw [Nat.mul_comm 2 b, Nat.mul_assoc b 2, ← Nat.pow_succ']
          simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ = y*2^(g+p+s) := by
          rw [hb, hy]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

/-- **The rounded quotient of nonzero finite magnitudes.** -/
theorem quotient_eq {i j : W} (hi : 0 < i.toNat ∧ i.toNat < S.inf)
    (hj : 0 < j.toNat ∧ j.toNat < S.inf) {f : W → Nat → W × W → W × W}
    (hf : ∀ d k s, f d k s = divStep d s) :
    let u := soft32_part i
    let v := soft32_part j
    let g := clz u.m
    let l := clz v.m
    let a := u.m <<< (g - 8#32).toNat
    let d := v.m <<< (l - 8#32).toNat
    let c := BitVec.ule d a
    let p := loop (f d) 26 (cond c 1#32 0#32, cond c (a - d) a)
    (soft32_place ((p.1 <<< 1) ||| cond (p.2 == 0#32) 0#32 1#32)
      (((u.e - g) + 130#32) - (v.e - l))).toNat =
      round S (value S.n j.toNat) (value S.n i.toNat * 2^149) := by
  obtain ⟨u1, u2, u3, _, u5, u6⟩ := part_eq hi.2
  obtain ⟨v1, v2, v3, _, v5, v6⟩ := part_eq hj.2
  dsimp only at u1 u2 u3 u5 u6 v1 v2 v3 v5 v6 ⊢
  generalize soft32_part i = u at *
  generalize soft32_part j = v at *
  have u0 : 0 < u.m.toNat := by omega
  have v0 : 0 < v.m.toNat := by omega
  have ul : u.m.toNat.log2 < 24 := (Nat.log2_lt (by omega)).mpr u1
  have vl : v.m.toNat.log2 < 24 := (Nat.log2_lt (by omega)).mpr v1
  have cu := clz_eq u.m
  have cv := clz_eq v.m
  have eight : (8#32).toNat = 8 := rfl
  have su : (clz u.m - 8#32).toNat = 23 - u.m.toNat.log2 := by rw [BitVec.toNat_sub]; omega
  have sv : (clz v.m - 8#32).toNat = 23 - v.m.toNat.log2 := by rw [BitVec.toNat_sub]; omega
  obtain ⟨a1, a2, a3⟩ := shift_top (n := clz u.m - 8#32) (p := 23) u0 (by omega) (by decide)
  obtain ⟨d1, d2, d3⟩ := shift_top (n := clz v.m - 8#32) (p := 23) v0 (by omega) (by decide)
  have hk : (((u.e - clz u.m) + 130#32) - (v.e - clz v.m)).toInt =
      (u.e.toNat : Int) + 130 + (clz v.m).toNat - (clz u.m).toNat - v.e.toNat := by
    have : (130#32).toNat = 130 := rfl
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_sub]
    split <;> omega
  generalize ((u.e - clz u.m) + 130#32) - (v.e - clz v.m) = k at hk
  generalize u.m <<< (clz u.m - 8#32).toNat = a at a1 ⊢
  generalize v.m <<< (clz v.m - 8#32).toNat = d at d1 ⊢
  rw [← a1] at a2 a3
  rw [← d1] at d2 d3
  obtain ⟨m1, m2, near⟩ := quotient_digits (n := 25) (u := a) (v := d) rfl (by decide) (by omega)
    (by omega) (by omega) (hf d)
  generalize loop (f d) 26 _ = p at *
  generalize (p.1 <<< 1) ||| cond (p.2 == 0#32) 0#32 1#32 = m at *
  rw [place_round (by omega) (by omega)]
  obtain ⟨n1, n2⟩ := quotient_units (p := k.toInt.toNat) (n := (-k.toInt).toNat) u6 v6 a1 d1
    (by omega)
  refine (quotient_round S (Division.positive S.nt hj.1) ?_).symm
  apply (Near.scale (Nat.two_pow_pos _)).mp
  rw [n1, n2]
  exact (Near.scale (Nat.two_pow_pos _)).mpr near

/-- **`soft32_div` is the quotient of binary32.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_div_eq (x y : W) : soft32_div x y = fdiv x y := by
  have ex := Soft32.mag_eq x
  have ey := Soft32.mag_eq y
  have ip : 0 < S.inf := S.pos
  have same : (x &&& 0x7fffffff#32 == y &&& 0x7fffffff#32) =
      decide (x.toNat % S.sign = y.toNat % S.sign) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, ex, ey]
  unfold soft32_div fdiv Real32.div Division.divide
  dsimp only
  rw [nan_test, nan_test, inf_test, inf_test, zero_test, zero_test, same, sign_mul, inf_word]
  change _ = BitVec.ofNat 32 (if S.inf < x.toNat % S.sign ∨ S.inf < y.toNat % S.sign ∨
      (x.toNat % S.sign = 0 ∧ y.toNat % S.sign = 0) ∨
      (x.toNat % S.sign = S.inf ∧ y.toNat % S.sign = S.inf) then _
    else if x.toNat % S.sign = S.inf ∨ y.toNat % S.sign = 0 then S.pack (sg x ^^ sg y) S.inf
    else if y.toNat % S.sign = S.inf then S.pack (sg x ^^ sg y) 0
    else S.pack (sg x ^^ sg y) (round S (value S.n (y.toNat % S.sign))
      (value S.n (x.toNat % S.sign) * 2^149)))
  simp only [← Bool.decide_or, ← Bool.decide_and]
  by_cases c1 : S.inf < x.toNat % S.sign ∨ S.inf < y.toNat % S.sign ∨
      (x.toNat % S.sign = 0 ∧ y.toNat % S.sign = 0) ∨
      (x.toNat % S.sign = S.inf ∧ y.toNat % S.sign = S.inf)
  · rw [decide_eq_true (by omega), ite_eq_left c1]; rfl
  rw [ite_eq_right c1, decide_eq_false (by omega), Bool.cond_false]
  by_cases c2 : x.toNat % S.sign = S.inf ∨ y.toNat % S.sign = 0
  · rw [decide_eq_true c2, ite_eq_left c2]; rfl
  rw [ite_eq_right c2, decide_eq_false c2, Bool.cond_false]
  by_cases c3 : y.toNat % S.sign = S.inf
  · rw [decide_eq_true (.inr c3), ite_eq_left c3]; exact zero_word _
  rw [ite_eq_right c3]
  by_cases c4 : x.toNat % S.sign = 0
  · rw [decide_eq_true (.inl c4), c4, show value S.n 0 = 0 by simp [value], Nat.zero_mul,
      round_zero (Division.positive S.nt (by omega))]
    exact zero_word _
  rw [decide_eq_false (by omega), Bool.cond_false, ← ex, ← ey]
  have hx : 0 < (x &&& 0x7fffffff#32).toNat ∧ (x &&& 0x7fffffff#32).toNat < S.inf := by omega
  have hy : 0 < (y &&& 0x7fffffff#32).toNat ∧ (y &&& 0x7fffffff#32).toNat < S.inf := by omega
  have code := quotient_eq hx hy (f := fun d _ => divStep d) (fun _ _ _ => rfl)
  rw [← code]
  exact signed_word _ (Nat.le_trans (Nat.le_of_eq code) (round_le (Division.positive S.nt hy.1)))

/-! ## Square roots -/

/-- The square of the root in units of the digits. -/
theorem root_units {v u a e t E : Nat} (h : 2*v = u*2^e) (ha : a = u*2^t)
    (hE : 2*E + t = e + 30) : v*2^149*(2^8)^2 = a*2^24*(2^(E+55))^2 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, ha]
  calc v*2^149*2^(8*2) = 2*v*2^164 := by
        rw [Nat.mul_comm 2 v, Nat.mul_assoc v 2, ← Nat.pow_succ', Nat.mul_assoc, ← Nat.pow_add]
    _ = _ := by
        rw [h]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

/-- **The rounded root of a nonzero finite magnitude.** -/
theorem root_eq {i : W} (hi : 0 < i.toNat ∧ i.toNat < S.inf) {f : Nat → W × W × W → W × W × W}
    (hf : ∀ k s, f k s = rootStep 30 s) :
    let u := soft32_part i
    let n := clz u.m
    let e := (u.e + 30#32) - n
    let o := e &&& 1#32
    let p := loop f 27 (0#32, 0#32, u.m <<< (n - o).toNat)
    (soft32_store ((p.1 <<< 1) ||| cond (p.2.1 == 0#32) 0#32 1#32)
      (((e + o) >>> 1) + 55#32)).toNat = Grid.root S.n S.q i.toNat S.last := by
  obtain ⟨u1, u2, u3, _, u5, u6⟩ := part_eq hi.2
  dsimp only at u1 u2 u3 u5 u6 ⊢
  generalize soft32_part i = u at *
  have u0 : 0 < u.m.toNat := by omega
  have ul : u.m.toNat.log2 < 24 := (Nat.log2_lt (by omega)).mpr u1
  have cu := clz_eq u.m
  generalize clz u.m = n at *
  have he : ((u.e + 30#32) - n).toNat = u.e.toNat + 30 - n.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, show (30#32).toNat = 30 from rfl]
    omega
  generalize (u.e + 30#32) - n = e at *
  have ho := and_one e
  generalize e &&& 1#32 = o at *
  have hs : (n - o).toNat = n.toNat - o.toNat := by rw [BitVec.toNat_sub]; omega
  have hk : (((e + o) >>> 1) + 55#32).toNat = (e.toNat + o.toNat)/2 + 55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
      show (55#32).toNat = 55 from rfl]
    omega
  generalize ((e + o) >>> 1) + 55#32 = k at hk
  obtain ⟨a1, a2, a3⟩ := shift_top (n := n - o) (p := 31 - o.toNat) u0 (by omega) (by omega)
  have a2 : 2^30 ≤ u.m.toNat*2^(n - o).toNat :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a2
  generalize u.m <<< (n - o).toNat = a at a1 ⊢
  rw [← a1] at a2
  obtain ⟨m1, m2, near⟩ := root_digits (n := 26) (e := 22) rfl rfl rfl (by decide) a2 hf
  generalize loop f 27 _ = p at *
  generalize (p.1 <<< 1) ||| cond (p.2.1 == 0#32) 0#32 1#32 = m at *
  rw [store_round (by omega) (by omega), hk]
  refine (root_round S (x := i.toNat) hi.2 (root_units u6 a1 (by omega)) ?_).symm
  exact near.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, by
    rw [show 4*S.n = 2^25 from rfl]; omega, h3⟩

/-- **`soft32_sqrt` is the square root of binary32.** -/
theorem _root_.AsIf.Math64.Soft32.soft32_sqrt_eq (x : W) : soft32_sqrt x = sqrtf x := by
  have ex := Soft32.mag_eq x
  have ip : 0 < S.inf := S.pos
  have room := S.room
  have differ : (x != x &&& 0x7fffffff#32) = decide (S.sign ≤ x.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, ex]
    have := x.isLt
    rw [show S.sign = 2^31 from rfl]
    omega
  have nonzero : (x &&& 0x7fffffff#32 != 0#32) = !decide (x.toNat % S.sign = 0) := by
    rw [← zero_test]; rfl
  unfold soft32_sqrt sqrtf IEEE754.fsqrt
  dsimp only
  rw [nan_test, inf_test, zero_test, differ, nonzero]
  change _ = BitVec.ofNat 32 (if S.inf < x.toNat % S.sign then _
    else if x.toNat % S.sign = 0 then x.toNat
    else if decide (S.sign ≤ x.toNat) = true then _
    else if x.toNat % S.sign = S.inf then S.inf
    else Grid.root S.n S.q (x.toNat % S.sign) S.last)
  by_cases c1 : S.inf < x.toNat % S.sign
  · rw [decide_eq_true c1, ite_eq_left c1]; rfl
  rw [decide_eq_false c1, ite_eq_right c1, Bool.false_or]
  by_cases c2 : x.toNat % S.sign = 0
  · rw [decide_eq_true c2, ite_eq_left c2, Bool.not_true, Bool.and_false, Bool.cond_false,
      Bool.true_or, Bool.cond_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [decide_eq_false c2, ite_eq_right c2, Bool.not_false, Bool.and_true, Bool.false_or]
  by_cases c3 : S.sign ≤ x.toNat
  · rw [decide_eq_true c3, ite_eq_left rfl]; rfl
  rw [decide_eq_false c3, ite_eq_right (by decide), Bool.cond_false]
  by_cases c4 : x.toNat % S.sign = S.inf
  · rw [decide_eq_true c4, ite_eq_left c4, Bool.cond_true, ← c4,
      Nat.mod_eq_of_lt (Nat.lt_of_not_le c3), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [decide_eq_false c4, ite_eq_right c4, Bool.cond_false, ← ex,
    ← root_eq (by omega) (f := fun _ => rootStep 30) (fun _ _ => rfl),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end AsIf.Math64.SoftQuotient32
