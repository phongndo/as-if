import AsIf.Float.Exact32
import AsIf.MathCore.Word
import AsIf.MathCore.Source

/-!
`asif_mc_scale_df_pow2` rounds `(hi + lo) * 2^k` once. The pair must be normalized:
`hi` is the rounded sum of `hi` and `lo`, and its exponent field is between 50 and 253.
-/

namespace AsIf.MathCore
open Grid Fused EFT EFT.Lane

/-- `asif_df_fast2sum` returns a normalized pair unchanged. -/
theorem fast2sum_id {h l : W} (fh : finite h) (fl : finite l) (n : fadd h l = h) :
    asif_df_fast2sum h l = ⟨h, l⟩ := by
  unfold asif_df_fast2sum
  dsimp only
  rw [n]
  have z : fsub h h = 0#32 := sub_self fh
  rw [z]
  exact congrArg _ (sub_zero fl)

theorem toInt_ofInt {a : Int} (lo : -2^31 ≤ a) (hi : a < 2^31) :
    (BitVec.ofInt 32 a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofInt_sub (a b : Int) :
    BitVec.ofInt 32 a - BitVec.ofInt 32 b = BitVec.ofInt 32 (a-b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

/-- The last steps of the C function, for a normalized pair and the exponent field `e`. -/
def finish (h l e k : W) : W :=
  let sign : W := (h &&& 0x80000000#32)
  cond (BitVec.sle (255#32 - e) k)
      ((sign ||| 0x7f800000#32))
    <|
  cond (BitVec.sle k ((-24#32) - e))
      (sign)
    <|
  let e := (e + k)
  let frac : W := (h &&& 0x7fffff#32)
  cond (BitVec.slt 0#32 e)
      (((sign ||| (e <<< 23)) ||| frac))
    <|
  let m : W := (0x800000#32 ||| frac)
  let shift : W := (1#32 - e)
  let q : W := (m >>> shift.toNat)
  let rem : W := (m - (q <<< shift.toNat))
  let mid : W := (1#32 <<< (shift - 1#32).toNat)
  let up : W := (cond ((l &&& 0x7fffffff#32) == 0#32) (q &&& 1#32) (1#32 ^^^ ((l ^^^ h) >>> 31)))
  let q :=
    cond ((BitVec.ult mid rem) || ((rem == mid) && (up != 0)))
      (let q := (q + 1#32)
      q)
      (q)
  (sign ||| q)

/-- A sum `m*W ± L` with `2*L ≤ W`, rounded to a multiple of `2*M*W`, ties to even. -/
theorem round_low {q T m L W M Q : Nat} (hm : m < 2^24) (hM : 0 < M) (hW : 0 < W)
    (hQ : Q = m / (2*M)) (small : 2*L ≤ W) (grid : 2^q = 2*M*W) {plus : Bool}
    (hT : T = if plus then m*W + L else m*W - L) :
    round F (2^q) T = if M < m % (2*M) ∨ (m % (2*M) = M ∧ if L = 0 then Q % 2 = 1 else plus = true)
      then Q+1 else Q := by
  have split := Nat.div_add_mod m (2*M)
  have lt := Nat.mod_lt m (show 0 < 2*M by omega)
  rw [← hQ] at split
  have hQm : Q ≤ m/2 := by
    rw [hQ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  generalize m % (2*M) = R at *
  have XW : W ≤ M*W := Nat.le_mul_of_pos_left _ hM
  have mW : m*W = 2*(Q*(M*W)) + R*W := by rw [← split]; grind
  have more : M < R → M*W + W ≤ R*W := fun h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have less : R < M → R*W + W ≤ M*W := fun h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have same : R = M → R*W = M*W := fun h => by rw [h]
  have most : R*W + W ≤ 2*(M*W) := by
    rw [← Nat.succ_mul, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ lt
  have at' (i : Nat) (hi : i < 2^24) : 2^q*value F.n i = 2*(i*(M*W)) := by
    rw [value_low hi, grid]; grind
  have inf := F_inf
  have pos : 0 < 2^q := Nat.pow_pos (by decide)
  have s1 : (Q+1)*(M*W) = Q*(M*W) + M*W := Nat.succ_mul _ _
  have s2 : (Q+1+1)*(M*W) = Q*(M*W) + M*W + M*W := by rw [Nat.succ_mul, s1]
  by_cases up : M < R ∨ (R = M ∧ if L = 0 then Q % 2 = 1 else plus = true)
  · rw [ite_eq_left up]
    refine round_eq_of_bracket F pos (by omega) (.inr ?_) ?_
    · unfold Above
      rw [show Q+1-1 = Q by omega, at' _ (by omega), at' _ (by omega), s1]
      generalize Q*(M*W) = Z at *
      generalize M*W = X at *
      generalize R*W = Y at *
      rcases up with gt | ⟨eq, up⟩
      · have := more gt
        left
        cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
      · have := same eq
        by_cases z : L = 0
        · simp only [z, ↓reduceIte] at up
          right
          cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
        · simp only [z, ↓reduceIte] at up
          left
          simp only [up, ↓reduceIte] at hT
          omega
    · unfold Above
      rw [at' _ (by omega), at' _ (by omega), s1, s2]
      generalize Q*(M*W) = Z at *
      generalize M*W = X at *
      generalize R*W = Y at *
      cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
  · have down := up
    rw [ite_eq_right up]
    refine round_eq_of_bracket F pos (by omega) ?_ ?_
    · by_cases z : Q = 0
      · exact .inl z
      right
      unfold Above
      have s3 : Q*(M*W) = (Q-1)*(M*W) + M*W := by
        rw [← Nat.succ_mul]; congr 1; omega
      rw [at' _ (by omega), at' _ (by omega)]
      generalize Q*(M*W) = Z at *
      generalize (Q-1)*(M*W) = Z' at *
      generalize M*W = X at *
      generalize R*W = Y at *
      left
      cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
    · unfold Above
      rw [at' _ (by omega), at' _ (by omega), s1]
      generalize Q*(M*W) = Z at *
      generalize M*W = X at *
      generalize R*W = Y at *
      rcases Nat.lt_trichotomy R M with lt' | eq | gt
      · have := less lt'
        cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
      · have := same eq
        by_cases z : L = 0
        · have even : ¬ Q % 2 = 1 := fun o => up (.inr ⟨eq, by rw [ite_eq_left z]; exact o⟩)
          clear up down
          cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT <;> omega
        · have minus : plus = false := Bool.eq_false_iff.mpr fun o =>
            up (.inr ⟨eq, by rw [ite_eq_right z]; exact o⟩)
          clear up down
          simp only [minus, Bool.false_eq_true, ↓reduceIte] at hT
          omega
      · exact absurd (.inl gt) up

/-- What normalization says about the two parts. `K` is the spacing at `h`. -/
structure Parts (h l : W) (K : Nat) (plus : Bool) : Prop where
  high : (val h).natAbs = (2^23 + h.toNat % 2^23)*K
  small : 2*(val l).natAbs ≤ K
  sum : (val h + val l).natAbs = if plus then (val h).natAbs + (val l).natAbs
    else (val h).natAbs - (val l).natAbs

theorem parts {h l : W} (fh : finite h) (fl : finite l) (n : fadd h l = h)
    (lo : 2 ≤ h.toNat % 2^31 / 2^23) :
    Parts h l (2^(h.toNat % 2^31 / 2^23 - 1)) (decide (h.toNat / 2^31 = l.toNat / 2^31)) ∧
    round F 1 (val h + val l).natAbs = h.toNat % 2^31 := by
  have r := (add_result fh fl).spec (by unfold fadd at n; rw [n]; exact fh)
  rw [show EFT.Lane.add h l = h from n] at r
  have ch := val_code h
  have cl := val_code l
  have code : round F 1 (val h + val l).natAbs = h.toNat % 2^31 := by
    apply value_inj
    rw [r.mag, ch.1]
  have err := r.error
  rw [code, show val h + val l - val h = val l by omega] at err
  have err : 2*(val l).natAbs ≤ 2^(h.toNat % 2^31 / 2^23 - 1) := err
  have high : (val h).natAbs = (2^23 + h.toNat % 2^23)*2^(h.toNat % 2^31 / 2^23 - 1) := by
    rw [ch.1, value_fields (by omega)]
    congr 2; omega
  have big : 2^(h.toNat % 2^31 / 2^23 - 1) ≤ (val h).natAbs := by
    rw [high]; exact Nat.le_mul_of_pos_left _ (by omega)
  have := h.isLt
  have := l.isLt
  refine ⟨⟨high, err, ?_⟩, code⟩
  generalize 2^(h.toNat % 2^31 / 2^23 - 1) = K at *
  by_cases sh : h.toNat < 2^31 <;> by_cases sl : l.toNat < 2^31
  · have := ch.2.1 sh
    have := cl.2.1 sl
    rw [show decide (h.toNat / 2^31 = l.toNat / 2^31) = true by simp; omega]
    simp only [↓reduceIte]; omega
  · have := ch.2.1 sh
    have := cl.2.2 (by omega)
    rw [show decide (h.toNat / 2^31 = l.toNat / 2^31) = false by simp; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := ch.2.2 (by omega)
    have := cl.2.1 sl
    rw [show decide (h.toNat / 2^31 = l.toNat / 2^31) = false by simp; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := ch.2.2 (by omega)
    have := cl.2.2 (by omega)
    rw [show decide (h.toNat / 2^31 = l.toNat / 2^31) = true by simp; omega]
    simp only [↓reduceIte]; omega

theorem finish_spec {h l e k : W} {p q : Nat} (fh : finite h) (fl : finite l)
    (n : fadd h l = h) (he : e.toNat = h.toNat % 2^31 / 2^23) (lo : 2 ≤ e.toNat)
    (hi : e.toNat ≤ 253) (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    (finish h l e k).toNat =
      h.toNat/2^31*2^31 + round F (2^q) ((val h + val l).natAbs*2^p) := by
  obtain ⟨⟨high, small, sum⟩, code⟩ := parts fh fl n (by omega)
  have inf := F_inf
  have bounds := round_bounds code (by omega) (by omega)
  have cut := (round_correct F (Nat.pow_pos (by decide) : 0 < 2^q) ((val h + val l).natAbs*2^p)).2
  have top := (round_correct F (Nat.pow_pos (by decide) : 0 < 2^q) ((val h + val l).natAbs*2^p)).1
  have shift := @round_shift _ _ p q code (by omega)
  dsimp only at bounds
  rw [← he] at high small bounds
  have m : h.toNat % 2^31 % 2^23 = h.toNat % 2^23 := by omega
  rw [m] at bounds
  have es : e = BitVec.ofInt 32 e.toNat := by simp
  have ks : k = BitVec.ofInt 32 ((p:Int)-q) := by rw [← hk]; simp
  have c1 : BitVec.sle (255#32 - e) k = decide ((255:Int) - e.toNat ≤ (p:Int) - q) := by
    have : (255#32 - e).toInt = (255:Int) - e.toNat := by
      conv => lhs; rw [es]
      rw [show (255#32 : W) = BitVec.ofInt 32 255 by decide, ofInt_sub]
      exact toInt_ofInt (by omega) (by omega)
    rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, hk, this, decide_eq_true_eq]
  have c2 : BitVec.sle k ((-24#32) - e) = decide ((p:Int) - q ≤ -24 - e.toNat) := by
    have : ((-24#32) - e).toInt = (-24:Int) - e.toNat := by
      conv => lhs; rw [es]
      rw [show (-24#32 : W) = BitVec.ofInt 32 (-24) by decide, ofInt_sub]
      exact toInt_ofInt (by omega) (by omega)
    rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, hk, this, decide_eq_true_eq]
  have sum' : e + k = BitVec.ofInt 32 ((e.toNat : Int) + ((p:Int) - q)) := by
    conv => lhs; rw [es, ks]
    rw [← BitVec.ofInt_add]
  have c3 : BitVec.slt 0#32 (e + k) = decide ((0:Int) < e.toNat + ((p:Int) - q)) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, sum', toInt_ofInt (by omega) (by omega),
      decide_eq_true_eq, show (0#32 : W).toInt = 0 by decide]
  have lt := h.isLt
  have hs := sign_eq h
  have hf := frac_eq h
  unfold finish
  dsimp only
  rw [c1, c2, c3]
  generalize (val h + val l).natAbs = T at *
  generalize e.toNat = E at *
  by_cases over : (255:Int) - E ≤ (p:Int) - q
  · simp only [over, decide_true, cond_t]
    rw [or_eq_add (k := 31) (by decide) (by rw [hs]; omega), hs]
    refine congrArg (h.toNat/2^31*2^31 + ·) ?_
    rw [inf] at top cut
    have := (cut 0x7f7fffff (by omega)).mpr (by
      have a : value F.n 0x7f7fffff = (2^24-1)*2^253 := by decide +kernel
      have b : value F.n (0x7f7fffff+1) = 2^24*2^253 := by decide +kernel
      unfold Above
      rw [a, b]
      have grow : 2^254*2^q ≤ 2^(E-1)*2^p := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have scaled := Nat.mul_le_mul_right (2^p) bounds.2.2
      rw [Nat.add_mul, Nat.mul_assoc 4, Nat.mul_assoc (2^23), Nat.mul_assoc 4] at scaled
      generalize 2^(E-1)*2^p = Y at *
      generalize T*2^p = Z at *
      generalize 2^q = V at *
      have : (0x7f7fffff : Nat) % 2 = 1 := by decide
      omega)
    exact Nat.le_antisymm (by have : (0x7f800000#32 : W).toNat = 0x7f800000 := rfl
                              omega) (by have : (0x7f800000#32 : W).toNat = 0x7f800000 := rfl
                                         omega)
  simp only [over, decide_false, cond_f]
  by_cases under : (p:Int) - q ≤ -24 - E
  · simp only [under, decide_true, cond_t]
    rw [hs]
    have : ¬ 0 < round F (2^q) (T*2^p) := by
      intro pos
      have := (cut 0 (by omega)).mp pos
      unfold Above at this
      rw [value_low (by omega), value_low (by omega)] at this
      have grow : 2^24*(2^(E-1)*2^p)*2 ≤ 2^q := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have scaled := Nat.mul_le_mul_right (2^p) bounds.1
      have mant : (2^23 + h.toNat % 2^23)*2^(E-1)*2^p + 2^(E-1)*2^p ≤ 2^24*(2^(E-1)*2^p) := by
        rw [Nat.mul_assoc, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have : 0 < 2^(E-1)*2^p := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2] at scaled
      generalize 2^(E-1)*2^p = Y at *
      generalize (2^23 + h.toNat % 2^23)*2^(E-1)*2^p = X at *
      generalize T*2^p = Z at *
      omega
    omega
  simp only [under, decide_false, cond_f]
  by_cases normal : (0:Int) < E + ((p:Int) - q)
  · simp only [normal, decide_true, cond_t]
    obtain ⟨N, hN⟩ : ∃ N : Nat, (E:Int) + ((p:Int) - q) = N := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    have new : ((e + k) <<< 23).toNat = N*2^23 := by
      rw [sum', hN, BitVec.toNat_shiftLeft, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have a : (h &&& 0x80000000#32 ||| (e + k) <<< 23).toNat = h.toNat/2^31*2^31 + N*2^23 := by
      rw [or_eq_add (k := 31) (by rw [new]; omega) (by rw [hs]; omega), hs, new]
    rw [or_eq_add (k := 23) (by rw [hf]; omega) (by rw [a]; omega), a, hf,
      shift (c' := N*2^23 + h.toNat % 2^23) (by omega) (by omega) (by omega) (by omega)]
    omega
  simp only [normal, decide_false, cond_f]
  obtain ⟨t, ht, t1, t2⟩ : ∃ t : Nat, E + p + t = q + 1 ∧ 1 ≤ t ∧ t ≤ 24 :=
    ⟨q + 1 - E - p, by omega, by omega, by omega⟩
  have hm : (0x800000#32 ||| h &&& 0x7fffff#32).toNat = 2^23 + h.toNat % 2^23 := by
    rw [or_eq_add (k := 23) (by rw [hf]; omega) (by decide), hf]; rfl
  have hshift : 1#32 - (e + k) = BitVec.ofNat 32 t := by
    rw [sum', show (1#32 : W) = BitVec.ofInt 32 1 by decide, ofInt_sub,
      show (1 : Int) - (E + ((p:Int) - q)) = (t : Nat) by omega, BitVec.ofInt_natCast]
  have shift1 : (BitVec.ofNat 32 t - 1#32 : W).toNat = t-1 := by
    rw [BitVec.toNat_sub, toNat_small (n := t) (by omega), show (1#32 : W).toNat = 1 from rfl]
    omega
  rw [hshift, toNat_small (by omega), shift1]
  generalize 0x800000#32 ||| h &&& 0x7fffff#32 = m at *
  have grid : 2^q = 2*2^(t-1)*(2^(E-1)*2^p) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]
    exact congrArg (2^·) (by omega)
  have two : 2*2^(t-1) = 2^t := by
    rw [← Nat.pow_succ']; exact congrArg (2^·) (by omega)
  have mid24 : 2^(t-1) ≤ 2^23 := Nat.pow_le_pow_right (by decide) (by omega)
  have mid0 : 0 < 2^(t-1) := Nat.pow_pos (by decide)
  have low := round_low (q := q) (T := T*2^p) (m := m.toNat) (L := (val l).natAbs*2^p)
    (W := 2^(E-1)*2^p) (M := 2^(t-1)) (Q := m.toNat/2^t) (plus := decide (h.toNat/2^31 = l.toNat/2^31))
    (by omega) mid0 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (by rw [two]) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ small) grid (by
      rw [sum, high, hm, ← Nat.mul_assoc]
      split
      · rw [Nat.add_mul]
      · rw [Nat.sub_mul])
  rw [low, two]
  have hq : (m >>> t).toNat = m.toNat/2^t := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hr : (m - m >>> t <<< t).toNat = m.toNat % 2^t := by
    have split := Nat.div_add_mod m.toNat (2^t)
    have := m.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hq, Nat.shiftLeft_eq, Nat.mul_comm (m.toNat/2^t)]
    generalize 2^t*(m.toNat/2^t) = Y at *
    omega
  have hmid : (1#32 <<< (t-1) : W).toNat = 2^(t-1) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#32 : W).toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt mid24 (by decide))
  have zero : ((l &&& 0x7fffffff#32) == 0#32) = decide ((val l).natAbs*2^p = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, Nat.mul_eq_zero, Nat.pow_eq_zero, (val_code l).1]
    rw [← BitVec.toNat_inj, mag_eq]
    have z : value F.n 0 = 0 := value_low (by decide)
    constructor
    · intro h; left; rw [h]; exact z
    · rintro (h | h)
      · exact value_inj (h.trans z.symm)
      · omega
  have up : ((cond ((l &&& 0x7fffffff#32) == 0#32) (m >>> t &&& 1#32)
      (1#32 ^^^ (l ^^^ h) >>> 31)) != 0) =
      decide (if (val l).natAbs*2^p = 0 then m.toNat/2^t % 2 = 1
        else decide (h.toNat/2^31 = l.toNat/2^31) = true) := by
    rw [zero]
    by_cases z : (val l).natAbs*2^p = 0
    · simp only [z, decide_true, cond_t, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [← BitVec.toNat_inj, and_low _ (k := 1) rfl, hq]
      change ¬ _ = 0 ↔ _
      omega
    · simp only [z, decide_false, cond_f, ↓reduceIte]
      have := l.isLt
      have top (x : W) : x.toNat/2^31 = if x.msb then 1 else 0 := by
        have := x.isLt
        rw [BitVec.msb_eq_decide]
        by_cases c : 2^31 ≤ x.toNat <;> simp [c] <;> omega
      have bits : 1#32 ^^^ (l ^^^ h) >>> 31 = if h.msb = l.msb then 1#32 else 0#32 := by
        have : (l ^^^ h) >>> 31 = if h.msb = l.msb then 0#32 else 1#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, top, BitVec.msb_xor]
          cases h.msb <;> cases l.msb <;> rfl
        rw [this]
        split <;> rfl
      rw [bits, top, top]
      cases h.msb <;> cases l.msb <;> rfl
  have test : (BitVec.ult (1#32 <<< (t-1)) (m - m >>> t <<< t) ||
      ((m - m >>> t <<< t) == 1#32 <<< (t-1)) && ((cond ((l &&& 0x7fffffff#32) == 0#32)
        (m >>> t &&& 1#32) (1#32 ^^^ (l ^^^ h) >>> 31)) != 0)) =
      decide (2^(t-1) < m.toNat % 2^t ∨ (m.toNat % 2^t = 2^(t-1) ∧
        if (val l).natAbs*2^p = 0 then m.toNat/2^t % 2 = 1
          else decide (h.toNat/2^31 = l.toNat/2^31) = true)) := by
    have a : BitVec.ult (1#32 <<< (t-1)) (m - m >>> t <<< t) = decide (2^(t-1) < m.toNat % 2^t) := by
      unfold BitVec.ult; rw [hr, hmid]
    have b : ((m - m >>> t <<< t) == 1#32 <<< (t-1)) = decide (m.toNat % 2^t = 2^(t-1)) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [← BitVec.toNat_inj, hr, hmid]
    rw [up, a, b, Bool.decide_or, Bool.decide_and]
  rw [test]
  have Qs : m.toNat/2^t ≤ m.toNat/2 := by
    rw [← two, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  by_cases up : 2^(t-1) < m.toNat % 2^t ∨ (m.toNat % 2^t = 2^(t-1) ∧
      if (val l).natAbs*2^p = 0 then m.toNat/2^t % 2 = 1
        else decide (h.toNat/2^31 = l.toNat/2^31) = true)
  · rw [ite_eq_left up, decide_eq_true up, cond_t]
    have : (m >>> t + 1#32).toNat = m.toNat/2^t + 1 := by
      rw [BitVec.toNat_add, hq]
      change (_ + 1) % 2^32 = _
      omega
    rw [or_eq_add (k := 31) (by rw [this]; omega) (by rw [hs]; omega), hs, this]
  · rw [ite_eq_right up, decide_eq_false up, cond_f,
      or_eq_add (k := 31) (by rw [hq]; omega) (by rw [hs]; omega), hs, hq]

theorem scale_eq {h l k : W} (n : asif_df_fast2sum h l = ⟨h, l⟩)
    (order : BitVec.ult (h &&& 0x7fffffff#32) (l &&& 0x7fffffff#32) = false)
    (hz : ((h &&& 0x7fffffff#32) == 0#32) = false)
    (e255 : ((h &&& 0x7fffffff#32) >>> 23 == 255#32) = false)
    (e254 : ((h &&& 0x7fffffff#32) >>> 23 == 254#32) = false)
    (e50 : BitVec.slt ((h &&& 0x7fffffff#32) >>> 23) 50#32 = false) :
    asif_mc_scale_df_pow2 ⟨h, l⟩ k = finish h l ((h &&& 0x7fffffff#32) >>> 23) k := by
  unfold asif_mc_scale_df_pow2
  simp only [order, cond_f, e255, hz, e50, or_f, e254, n, BitVec.sub_zero]
  unfold finish
  cases BitVec.ule 25#32 ((l &&& 0x7fffffff#32) >>> 23)
  · rw [cond_f]
  · rw [cond_t]

/-- **The scaling step rounds once**: the result is the word nearest to `(hi + lo) * 2^k`,
ties to even, with gradual underflow and overflow to infinity. -/
theorem scale_spec {h l k : W} {p q : Nat} (fh : finite h) (fl : finite l) (n : fadd h l = h)
    (lo : 50 ≤ h.toNat % 2^31 / 2^23) (hi : h.toNat % 2^31 / 2^23 ≤ 253)
    (hk : k.toInt = (p:Int) - q) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    (asif_mc_scale_df_pow2 ⟨h, l⟩ k).toNat =
      h.toNat/2^31*2^31 + round F (2^q) ((val h + val l).natAbs*2^p) := by
  have he : ((h &&& 0x7fffffff#32) >>> 23).toNat = h.toNat % 2^31 / 2^23 := by
    rw [BitVec.toNat_ushiftRight, mag_eq, Nat.shiftRight_eq_div_pow]
  have ne {a : Nat} (ha : a < 2^32) (d : h.toNat % 2^31 / 2^23 ≠ a) :
      ((h &&& 0x7fffffff#32) >>> 23 == BitVec.ofNat 32 a) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e, toNat_small ha] at he
    exact d he.symm
  obtain ⟨⟨high, small, _⟩, _⟩ := parts fh fl n (by omega)
  rw [scale_eq (fast2sum_id fh fl n) ?_ ?_ (ne (by decide) (by omega)) (ne (by decide) (by omega)) ?_,
    finish_spec fh fl n he (by omega) (by omega) hk k1 k2]
  · have le : (val l).natAbs ≤ (val h).natAbs := by
      have := Nat.le_mul_of_pos_left (2^(h.toNat % 2^31 / 2^23 - 1))
        (show 0 < 2^23 + h.toNat % 2^23 by omega)
      omega
    rw [(val_code l).1, (val_code h).1, value_le] at le
    unfold BitVec.ult
    rw [mag_eq, mag_eq]
    exact decide_eq_false (by omega)
  · rw [beq_eq_false_iff_ne]
    intro z
    have := congrArg BitVec.toNat z
    rw [mag_eq, show (0#32 : W).toNat = 0 from rfl] at this
    omega
  · rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_lt (by omega),
      he, show (50#32 : W).toInt = 50 by decide]
    omega

end AsIf.MathCore
