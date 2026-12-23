import AsIf.MathCore.SeluLow
import AsIf.MathCore.SeluMain

/-!
Where `as_if_seluf_cr` multiplies the input by a constant of three words: above zero, and for `-2^-51 < x < 0`.
Every branch rounds one number once, and that number is close to the product.
-/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Alg Grid Fused

set_option exponentiation.threshold 700
set_option maxRecDepth 100000

/-- `y` is a number `S*2^p/2^q` rounded once, and this number is `(c0+c1+c2)*x` with an error below `|x|*E/2^66`. -/
def Once (c0 c1 c2 x y : W) (E : Nat) : Prop := ∃ (S : Int) (p q : Nat), S ≠ 0 ∧
  y.toNat = round F (2^q) (S.natAbs*2^p) + (if S < 0 then 2^31 else 0) ∧
  2^66*(2^149*(S*2^p) - val x*2^q*(val c0 + val c1 + val c2)).natAbs ≤ E*(2^149*(val x*2^q).natAbs)

/-- The constants are between 1.05 and 2. -/
structure Constant (c0 c1 c2 : W) : Prop where
  words : Words c0 c1 c2
  lo : 21*2^149 ≤ 20*(val c0 + val c1 + val c2)
  hi : val c0 + val c1 + val c2 ≤ 2^150

theorem lam_words : Constant 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 := by
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by unfold finite; decide +kernel,
    ⟨0x867d5f, by decide +kernel⟩, ⟨-2*0x956eed, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem la_words : Constant 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 := by
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by unfold finite; decide +kernel,
    ⟨0xe10966, by decide +kernel⟩, ⟨0xc81e06, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

variable {c0 c1 c2 x : W}

/-- The product is neither small nor large compared to `x`. -/
theorem sum_size {x S C : Int} (lo : 21*2^149 ≤ 20*C) (hi : C ≤ 2^150) (n : 2^40*(2^149*S - x*C).natAbs ≤ 2^149*x.natAbs) :
    x.natAbs ≤ S.natAbs ∧ 2^40*S.natAbs ≤ (2^41+1)*x.natAbs ∧ (S < 0 → x < 0) ∧ (x < 0 → S < 0 ∨ S = 0) := by
  have a : (x*C).natAbs = x.natAbs*C.natAbs := Int.natAbs_mul _ _
  have l := Nat.mul_le_mul_left x.natAbs (show 21*2^149 ≤ 20*C.natAbs by omega)
  have h := Nat.mul_le_mul_left x.natAbs (show C.natAbs ≤ 2^150 by omega)
  have C0 : 0 ≤ C := by omega
  have s : (0 ≤ x → 0 ≤ x*C) ∧ (x ≤ 0 → x*C ≤ 0) :=
    ⟨fun h => Int.mul_nonneg h C0, fun h => Int.mul_nonpos_of_nonpos_of_nonneg h C0⟩
  rw [show x.natAbs*(20*C.natAbs) = 20*(x.natAbs*C.natAbs) by grind, ← a] at l
  rw [← a] at h
  clear a
  generalize x*C = y at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem direct (c : Constant c0 c1 c2) (fx : finite x) (low : 2^78 ≤ (val x).natAbs)
    (hi : (val c0).natAbs*(val x).natAbs ≤ 2^149*(2^277 - 2^270)) (hx : (val x).natAbs ≤ 2^278) :
    Once c0 c1 c2 x (asif_selu_mul3_rto c0 c1 c2 x) 1 := by
  have f := front c.words fx low hi
  have r := total_round f low hx
  exact ⟨total c0 c1 c2 x, 0, 0, r.2, by rw [Nat.pow_zero, Nat.mul_one]; exact r.1, by
    rw [show (2:Int)^0 = 1 from rfl, Int.mul_one, Int.mul_one, Nat.one_mul]; exact f.near⟩

/-- `±1` with other bits in the significand. -/
theorem unit_word {one y : W} (h : one = 0x3f800000#32 ∨ one = 0xbf800000#32) :
    (one ||| (y &&& 0x7fffff#32)).toNat = one.toNat + y.toNat % 2^23 ∧ finite (one ||| (y &&& 0x7fffff#32)) ∧
    val (one ||| (y &&& 0x7fffff#32)) = (if 2^31 ≤ one.toNat then -1 else 1)*(((2^23 + y.toNat % 2^23)*2^126 : Nat) : Int) := by
  have hf := frac_eq y
  have t : (one ||| (y &&& 0x7fffff#32)).toNat = one.toNat + y.toNat % 2^23 := by
    rw [or_eq_add (k := 23) (by rw [hf]; omega) (by rcases h with h | h <;> rw [h] <;> decide), hf]
  have o : one.toNat = 0x3f800000 ∨ one.toNat = 0xbf800000 := by
    rcases h with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
  have m : (one ||| (y &&& 0x7fffff#32)).toNat % 2^31 = 0x3f800000 + y.toNat % 2^23 := by omega
  refine ⟨t, by unfold finite; rw [F_sign, F_inf]; omega, ?_⟩
  rw [val_signed, m, value_fields (by omega), show (0x3f800000 + y.toNat % 2^23) % 2^23 = y.toNat % 2^23 by omega,
    show (0x3f800000 + y.toNat % 2^23)/2^23 - 1 = 126 by omega, t]
  rcases o with o | o <;> rw [o]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Int.one_mul]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Int.neg_mul, Int.one_mul]

theorem unit_size {v : Int} {s : Prop} [Decidable s] {Y : Nat} (h : v = (if s then -1 else 1)*((Y*2^126 : Nat) : Int))
    (h1 : 2^23 ≤ Y) (h2 : Y < 2^24) : 2^149 ≤ v.natAbs ∧ v.natAbs ≤ 2^150 - 2^126 := by
  subst h; split <;> omega

/-- The first word of a constant times a number below 2 is far from an overflow. -/
theorem no_top (w : Words c0 c1 c2) {v : Int} (h : v.natAbs ≤ 2^200) :
    (val c0).natAbs*v.natAbs ≤ 2^149*(2^277 - 2^270) := by
  obtain ⟨-, -, -, ⟨m0, h0, m0a, m0b⟩, -, -⟩ := w
  exact Nat.le_trans (Nat.mul_le_mul (show (val c0).natAbs ≤ 2^150 by rw [h0]; omega) h) (by decide)

/-- **A normal input below `2^-71`.** -/
theorem scaled_once (c : Constant c0 c1 c2) {one : W} (h : one = 0x3f800000#32 ∨ one = 0xbf800000#32)
    (sign : 2^31 ≤ one.toNat ↔ 2^31 ≤ x.toNat) (lo : 2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x1c000000) :
    Once c0 c1 c2 x (scaled c0 c1 c2 one (x &&& 0x7fffffff#32)) 1 := by
  obtain ⟨-, fm, vm⟩ := unit_word (one := one) (y := x &&& 0x7fffffff#32) h
  rw [mag_eq] at vm
  unfold scaled
  generalize one ||| (x &&& 0x7fffffff#32 &&& 0x7fffff#32) = m at *
  obtain ⟨q, hq⟩ : ∃ q, x.toNat % 2^31/2^23 + q = 127 := ⟨127 - x.toNat % 2^31/2^23, by omega⟩
  -- The input is `m/2^q`.
  have vx : val x*2^q = val m := by
    rw [vm, val_signed x, value_fields lo]
    have e : (((2^23 + x.toNat % 2^31 % 2^23)*2^(x.toNat % 2^31/2^23 - 1) : Nat) : Int)*2^q =
        (((2^23 + x.toNat % 2^31 % 2^23)*2^126 : Nat) : Int) := by
      have : 2^126 = 2^(x.toNat % 2^31/2^23 - 1)*2^q := by rw [← Nat.pow_add]; congr 1; omega
      rw [this, ← Nat.mul_assoc, Int.natCast_mul _ (2^q), Int.natCast_pow, show ((2:Nat):Int) = 2 from rfl]
    by_cases s : 2^31 ≤ x.toNat
    · rw [ite_eq_left s, ite_eq_left (sign.mpr s), Int.neg_mul, e, Int.neg_mul, Int.one_mul]
    · rw [ite_eq_right s, ite_eq_right (mt sign.mp s), e, Int.one_mul]
  have sm : 2^149 ≤ (val m).natAbs ∧ (val m).natAbs ≤ 2^150 - 2^126 := by
    rw [vm]; split <;> omega
  have f := front c.words fm (by omega) (no_top c.words (by omega))
  have r := total_round f (by omega) (by omega)
  have near := f.near
  have z := sum_size c.lo c.hi (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) near)
  have d : (((x &&& 0x7fffffff#32) >>> 23 - 127#32) <<< 23 : W).toNat = 2^32 - q*2^23 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, exponent, show (127#32 : W).toNat = 127 from rfl]
    omega
  refine ⟨total c0 c1 c2 m, 0, q, r.2, shift_code r.1 (by omega) (by omega) (by omega) d, ?_⟩
  rw [show (2:Int)^0 = 1 from rfl, Int.mul_one, vx, Nat.one_mul]
  exact near

/-- **A subnormal input.** -/
theorem low_once (c : Constant c0 c1 c2) {one : W} (h : one = 0x3f800000#32 ∨ one = 0xbf800000#32)
    (sign : 2^31 ≤ one.toNat ↔ 2^31 ≤ x.toNat) (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 2^23) :
    Once c0 c1 c2 x (low c0 c1 c2 one (x &&& 0x7fffffff#32)) 838861 := by
  have cz := clz_eq (x &&& 0x7fffffff#32)
  rw [mag_eq] at cz
  have l1 := Nat.log2_self_le lo
  have l2 := @Nat.lt_log2_self (x.toNat % 2^31)
  have l3 : (x.toNat % 2^31).log2 < 23 := (Nat.log2_lt lo).mpr hi
  generalize hn : (x.toNat % 2^31).log2 = n at *
  -- The shift.
  have lz : (clz (x &&& 0x7fffffff#32) - 8#32 : W) = BitVec.ofNat 32 (23-n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, cz, toNat_small (n := 23-n) (by omega), show (8#32 : W).toNat = 8 from rfl]
    omega
  have lzn : (BitVec.ofNat 32 (23-n) : W).toNat = 23-n := toNat_small (by omega)
  have sh : ((x &&& 0x7fffffff#32) <<< (23-n) : W).toNat = x.toNat % 2^31*2^(23-n) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mag_eq, Nat.mod_eq_of_lt]
    calc x.toNat % 2^31*2^(23-n) ≤ 2^(n+1)*2^(23-n) := Nat.mul_le_mul_right _ (Nat.le_of_lt l2)
      _ = 2^24 := by rw [← Nat.pow_add]; congr 1; omega
      _ < _ := by decide
  have b1 : 2^23 ≤ x.toNat % 2^31*2^(23-n) := by
    calc 2^23 = 2^n*2^(23-n) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  have b2 : x.toNat % 2^31*2^(23-n) < 2^24 := by
    calc x.toNat % 2^31*2^(23-n) < 2^(n+1)*2^(23-n) := Nat.mul_lt_mul_of_pos_right l2 (Nat.pow_pos (by decide))
      _ = 2^24 := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨-, fm, vm⟩ := unit_word (one := one) (y := (x &&& 0x7fffffff#32) <<< (23-n)) h
  rw [sh, show 2^23 + x.toNat % 2^31*2^(23-n) % 2^23 = x.toNat % 2^31*2^(23-n) by omega] at vm
  unfold low
  dsimp only
  rw [lz, lzn]
  generalize one ||| ((x &&& 0x7fffffff#32) <<< (23-n) &&& 0x7fffff#32) = m at *
  obtain ⟨q, hq⟩ : ∃ q, q = 126+(23-n) := ⟨_, rfl⟩
  have vx : val x*2^q = val m := by
    rw [vm, val_signed x, value_low (by omega)]
    have e : ((x.toNat % 2^31 : Nat) : Int)*2^q = ((x.toNat % 2^31*2^(23-n)*2^126 : Nat) : Int) := by
      rw [hq, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 126, Int.natCast_mul, Int.natCast_pow, show ((2:Nat):Int) = 2 from rfl]
    by_cases s : 2^31 ≤ x.toNat
    · rw [ite_eq_left s, ite_eq_left (sign.mpr s), Int.neg_mul, e, Int.neg_mul, Int.one_mul]
    · rw [ite_eq_right s, ite_eq_right (mt sign.mp s), e, Int.one_mul]
  clear sh l1 l2 lz lzn cz hn
  generalize x.toNat % 2^31*2^(23-n) = Y at vm b1 b2
  have sm := unit_size vm b1 b2
  clear vm b1 b2 h sign hi lo l3
  have f := front c.words fm (by clear vx hq; omega) (no_top c.words (by clear vx hq; omega))
  obtain ⟨p, size, size', fw, thin, near⟩ := f
  have ps := p.small
  obtain ⟨fl, e1, e2⟩ := LogNormPdf.add_bound p.lo fw (by clear p near vx; omega) rfl
  have k : ((-126#32) - BitVec.ofNat 32 (23-n) : W).toInt = ((0:Nat):Int) - (q : Int) := by
    rw [show (-126#32 : W) = BitVec.ofInt 32 (-126) by decide, ← BitVec.ofInt_natCast, ofInt_sub, toInt_ofInt (by omega) (by omega)]
    omega
  unfold total at near
  generalize top c0 c1 m = t at *
  generalize tail c0 c1 c2 m = w at *
  generalize fadd t.lo w = l at *
  have order : 2^10*(val l).natAbs ≤ (val t.hi).natAbs := by clear p near vx; omega
  have code := scale_loose (k := (-126#32) - BitVec.ofNat 32 (23-n)) (p := 0) (q := q) p.hi fl order
    (by clear p near vx; omega) (by clear p near vx; omega) k (by rw [k]; omega) (by rw [k]; omega)
  have small : 100*2^48*(val t.lo + val w - val l).natAbs ≤ 310*(val m).natAbs := by clear p near vx code k; omega
  refine ⟨val t.hi + val l, 0, q, by clear p near vx code k; omega, code, ?_⟩
  rw [show (2:Int)^0 = 1 from rfl, Int.mul_one, vx]
  generalize val m*(val c0 + val c1 + val c2) = P at *
  clear p vx code k order e1 e2 ps size size' thin sm fm fw fl
  omega

/-- **An input from `15*2^124` on**: the product of `x/16` is multiplied by 16. -/
theorem top_once (lo : 0x7f700000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : Once 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 x
    (fmul (asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 (fmul x 0x3d800000#32)) 0x41800000#32) 1 := by
  have c := lam_words
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have vx : val x = (((2^23 + x.toNat % 2^23)*2^253 : Nat) : Int) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_fields (by omega),
      show x.toNat/2^23 - 1 = 253 by omega]
  have f16 : finite (0x3d800000#32 : W) ∧ val 0x3d800000#32 = 2^145 := by unfold finite; decide +kernel
  obtain ⟨g, v⟩ := mul_exact fx f16.1 (y := (((2^23 + x.toNat % 2^23)*2^249 : Nat) : Int)) (by rw [vx, f16.2]; omega)
    (fits_of (2^23 + x.toNat % 2^23) 249 (Int.natAbs_natCast _) (by omega) (by decide))
  change finite (fmul x 0x3d800000#32) at g
  change val (fmul x 0x3d800000#32) = _ at v
  generalize fmul x 0x3d800000#32 = m at *
  have sm : 2^272 ≤ (val m).natAbs ∧ (val m).natAbs < 2^273 := by rw [v]; omega
  have hc : (val (0x3f867d5f#32 : W)).natAbs = 0x867d5f*2^126 := by decide +kernel
  have f := front c.words g (by omega) (by rw [hc]; omega)
  have r := total_round f (by omega) (by omega)
  have near := f.near
  have z := sum_size c.lo c.hi (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) near)
  have pos : ¬ total 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 m < 0 := fun n => by have := z.2.2.1 n; omega
  have code := r.1
  rw [ite_eq_right pos, Nat.add_zero] at code
  refine ⟨total 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 m, 4, 0, r.2, ?_, ?_⟩
  · rw [ite_eq_right pos, Nat.add_zero, sixteen code (by omega) (by omega)]
  · rw [Nat.one_mul, show (2:Int)^0 = 1 from rfl, Int.mul_one, show val x = 16*val m by rw [vx, v]; omega]
    generalize total 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 m = S at *
    rw [show 16*val m*(val 0x3f867d5f#32 + val 0xb3156eed#32 + val 0x260b7e3f#32) =
      16*(val m*(val 0x3f867d5f#32 + val 0xb3156eed#32 + val 0x260b7e3f#32)) by grind]
    generalize val m*(val 0x3f867d5f#32 + val 0xb3156eed#32 + val 0x260b7e3f#32) = P at *
    clear r z code v vx sm hc f
    omega

end AsIf.Selu
