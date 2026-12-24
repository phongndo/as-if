import AsIf.Float.Exact32
import AsIf.Math64.Limbs
import AsIf.Math64.Source.PowfNear
import AsIf.Math64.Wide

/-!
The integers in the exact slow path of `powf`, `kernels/math64/powf_near.h`: the parts of a binary32
number, and the test for `x^y = z` as an equation of natural numbers.
-/

namespace AsIf.Math64.PowfNear
open AsIf.Grid AsIf.EFT.Lane

/-! Signed words without overflow. -/

theorem bmod_small {v : Int} {w : Nat} (h1 : -w ≤ v*2) (h2 : v*2 < w) : v.bmod w = v :=
  Int.bmod_eq_of_le_mul_two h1 h2

theorem add_int {a b : W} (h1 : -2^30 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2^30) :
    (a+b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, bmod_small] <;> omega

theorem sub_int {a b : W} (h1 : -2^30 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2^30) :
    (a-b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub, bmod_small] <;> omega

theorem nat_int {a : W} (h : a.toNat < 2^31) : a.toInt = a.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

/-- `__builtin_ctzll` splits off the largest power of two. -/
theorem ctzll_spec {x : W64} (h : x ≠ 0#64) : (ctzll x).toNat < 64 ∧
    x.toNat = (x >>> (ctzll x).toNat).toNat * 2^(ctzll x).toNat ∧
    (x >>> (ctzll x).toNat).toNat % 2 = 1 := by
  have pos : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  obtain ⟨i, hi⟩ : ∃ i, (List.range 64).find? x.toNat.testBit = some i := by
    rcases c : (List.range 64).find? x.toNat.testBit with _ | i
    · rw [List.find?_range_eq_none] at c
      refine absurd (Nat.eq_of_testBit_eq fun i => ?_) pos
      rw [Nat.zero_testBit]
      by_cases l : i < 64
      · simpa using c i l
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact ⟨i, rfl⟩
  have t : (ctzll x).toNat = i := by
    have := (List.find?_range_eq_some.mp hi).2.1
    rw [List.mem_range] at this
    unfold ctzll
    rw [hi, Option.getD_some, BitVec.toNat_ofNat]
    omega
  obtain ⟨bit, mem, low⟩ := List.find?_range_eq_some.mp hi
  rw [List.mem_range] at mem
  rw [t, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have z : x.toNat % 2^i = 0 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases l : j < i
    · simpa [l] using low j l
    · simp [l]
  refine ⟨mem, ?_, ?_⟩
  · have := Nat.div_add_mod x.toNat (2^i)
    rw [z, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  · have := bit
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at this
    exact this

/-- The parts of a finite number without a sign. `value` counts units of `2^-149`. -/
theorem split32_spec {u : W} (h : u.toNat < 0x7f800000) :
    (asif_m64_split32 u).m.toNat < 2^24 ∧ -149 ≤ (asif_m64_split32 u).e.toInt ∧
    (asif_m64_split32 u).e.toInt ≤ 104 ∧
    ((asif_m64_split32 u).e.toInt = -149 ∨ 2^23 ≤ (asif_m64_split32 u).m.toNat) ∧
    value F.n u.toNat =
      (asif_m64_split32 u).m.toNat * 2^((asif_m64_split32 u).e.toInt + 149).toNat ∧
    spacing F.n u.toNat = 2^((asif_m64_split32 u).e.toInt + 149).toNat := by
  have hb : (u >>> 23).toNat = u.toNat / 2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hf : (u &&& 0x7fffff#32).toNat = u.toNat % 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
  unfold asif_m64_split32
  dsimp only
  by_cases c : u >>> 23 = 0#32
  · have z : u.toNat / 2^23 = 0 := by rw [← hb, c]; rfl
    have l : u.toNat < 2^23 := by omega
    rw [c, beq_self_eq_true, Bool.cond_true]
    dsimp only
    rw [BitVec.toNat_setWidth, hf, show (-149#32).toInt = -149 by decide, value_low (by omega)]
    refine ⟨by omega, by decide, by decide, .inl rfl, ?_, ?_⟩
    · rw [show ((-149:Int) + 149).toNat = 0 by decide]
      omega
    · rw [F_n, spacing, z]
      rfl
  · have z : u.toNat / 2^23 ≠ 0 := fun e => c (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))
    rw [beq_false_of_ne c, Bool.cond_false]
    dsimp only
    have o : ((u &&& 0x7fffff#32) ||| 0x800000#32).toNat = u.toNat % 2^23 + 2^23 := by
      rw [BitVec.toNat_or, hf]
      have := Nat.two_pow_add_eq_or_of_lt (i := 23) (b := u.toNat % 2^23) (by omega) 1
      rw [Nat.or_comm]
      rw [Nat.mul_one] at this
      rw [show (0x800000#32).toNat = 2^23 by rfl, ← this]
      omega
    have e : ((u >>> 23) - 150#32).toInt = (u.toNat/2^23 : Nat) - (150:Int) := by
      have c150 : (150#32).toInt = 150 := by decide
      have i := nat_int (a := u >>> 23) (by omega)
      rw [sub_int (by omega) (by omega), i, c150, hb]
    rw [BitVec.toNat_setWidth, o, e, value_fields (by omega),
      show (u.toNat % 2^23 + 2^23) % 2^64 = u.toNat % 2^23 + 2^23 by omega]
    rw [show ((u.toNat/2^23 : Nat) - (150:Int) + 149).toNat = u.toNat/2^23 - 1 by omega,
      Nat.add_comm (2^23)]
    exact ⟨by omega, by omega, by omega, .inr (by omega), rfl, rfl⟩

/-- The same number with 58 bits. -/
theorem lead_spec {v : Sbinary} (h0 : v.m ≠ 0#64) (h : v.m.toNat < 2^58)
    (lo : -2^20 ≤ v.e.toInt) (hi : v.e.toInt ≤ 2^20) :
    ∃ s : Nat, s ≤ 57 ∧ (asif_m64_lead v).m.toNat = v.m.toNat * 2^s ∧
      2^57 ≤ (asif_m64_lead v).m.toNat ∧ (asif_m64_lead v).m.toNat < 2^58 ∧
      (asif_m64_lead v).e.toInt = v.e.toInt + 57 - s := by
  have pos : v.m.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
  have c := clzll_eq v.m
  have l1 := Nat.log2_self_le pos
  have l2 := @Nat.lt_log2_self v.m.toNat
  have l3 : v.m.toNat.log2 < 58 := (Nat.log2_lt pos).mpr h
  generalize v.m.toNat.log2 = g at *
  have s : (clzll v.m - 6#32).toNat = 57 - g := by
    rw [BitVec.toNat_sub, c, show (6#32).toNat = 6 by rfl]; omega
  have p : 2^g * 2^(57-g) = 2^57 := by rw [← Nat.pow_add]; congr 1; omega
  have a1 : 2^57 ≤ v.m.toNat * 2^(57-g) := by rw [← p]; exact Nat.mul_le_mul_right _ l1
  have a2 : v.m.toNat * 2^(57-g) < 2^58 := by
    have := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos (57-g))
    rw [Nat.pow_succ, Nat.mul_right_comm, p] at this
    omega
  have m : (asif_m64_lead v).m.toNat = v.m.toNat * 2^(57-g) := by
    unfold asif_m64_lead
    dsimp only
    rw [s, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨57-g, by omega, m, by omega, by omega, ?_⟩
  unfold asif_m64_lead
  dsimp only
  have c63 : (63#32).toInt = 63 := by decide
  have i := nat_int (a := clzll v.m) (by omega)
  have a := add_int (a := v.e) (b := 63#32) (by omega) (by omega)
  rw [sub_int (by omega) (by omega), a, i, c63, c]
  omega

/-! The powers. -/

theorem big_one {size : Nat} (h : 0 < size) : big (set (limbs size) 0#32 1#64) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, size = n+1 := ⟨size-1, by omega⟩
  show (1#64).toNat + 2^64 * big (limbs n) = 1
  rw [big_limbs]
  rfl

/-- A power in an array of `size` limbs. -/
theorem pow_loop {c : W64} {s n size : Nat} (h0 : 0 < size) (hc : c.toNat < 2^s)
    (hn : s*n ≤ 64*size) :
    let r := loop (fun _ u => (asif_m64_mul_limb u size c).2) n (set (limbs size) 0#32 1#64)
    r.length = size ∧ big r = c.toNat^n := by
  have p (i : Nat) (hi : i ≤ n) : c.toNat^i < 2^(64*size) ∨ i = 0 := by
    by_cases z : i = 0
    · exact .inr z
    · refine .inl (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hc z) ?_)
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.mul_le_mul_left s hi) hn)
  refine loop_ind (fun i (r : List W64) => r.length = size ∧ big r = c.toNat^i)
    ⟨by simp [set], big_one h0⟩ ?_
  rintro i hi r ⟨l, e⟩
  obtain ⟨l', h⟩ := mul_limb_spec c l
  refine ⟨l', ?_⟩
  rw [e, ← Nat.pow_succ] at h
  rcases p (i+1) hi with q | q
  · have z : (asif_m64_mul_limb r size c).1.toNat = 0 := by
      refine Nat.eq_zero_of_not_pos fun pos => ?_
      have := Nat.le_mul_of_pos_right (2^(64*size)) pos
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans this (Nat.le_add_left _ _)) (h ▸ q))
        (Nat.lt_irrefl _)
    rw [z, Nat.mul_zero, Nat.add_zero] at h
    exact h
  · omega

/-- The bits in which two arrays differ. -/
theorem rest_loop {u w : List W64} {size : Nat} (hu : u.length = size) (hw : w.length = size) :
    loop (fun i (r : W64) => r ||| (nth u i ^^^ nth w i)) size 0#64 = 0#64 ↔ big u = big w := by
  have h : ∀ n, loop (fun i (r : W64) => r ||| (nth u i ^^^ nth w i)) n 0#64 = 0#64 ↔
      ∀ i < n, nth u i = nth w i := by
    intro n
    induction n with
    | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ n ih =>
      show loop _ n 0#64 ||| (nth u n ^^^ nth w n) = 0#64 ↔ _
      rw [BitVec.or_eq_zero_iff, ih, BitVec.xor_eq_zero_iff]
      constructor
      · rintro ⟨a, b⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | l
        · exact a i l
        · rw [l]; exact b
      · exact fun a => ⟨fun i hi => a i (by omega), a n (by omega)⟩
  rw [h]
  constructor
  · intro e
    congr 1
    refine List.ext_getElem (by omega) fun i h1 h2 => ?_
    rw [← nth_eq u h1, ← nth_eq w h2]
    exact e i (by omega)
  · intro e i _
    rw [big_inj (by omega) e]

/-! The test for a tie. -/

/-- The equation that the test decides, for `x = a * 2^b`, `|y| = n / 2^r` and `z = m * 2^e`. -/
def Tie (a : Nat) (b : Int) (minus : Bool) (n r m : Nat) (e : Int) : Prop :=
  (if minus then -(b*n) else b*n) = e * 2^r ∧
    (a = 1 ∧ m = 1 ∨ a ≠ 1 ∧ minus = false ∧ n ≤ 16 ∧ r ≤ 3 ∧ a^n = m^(2^r))

theorem mul_int {p q : W64} (h1 : -2^20 ≤ p.toInt) (h2 : p.toInt ≤ 2^20) (h3 : 0 ≤ q.toInt)
    (h4 : q.toInt ≤ 2^40) : (p*q).toInt = p.toInt * q.toInt := by
  have a : p.toInt * q.toInt ≤ 2^20 * 2^40 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right h2 h3)
      (Int.mul_le_mul_of_nonneg_left h4 (by decide))
  have b : -(2^20 * 2^40) ≤ p.toInt * q.toInt := by
    have := Int.mul_le_mul_of_nonneg_right h1 h3
    have := Int.mul_le_mul_of_nonneg_left h4 (show (0:Int) ≤ 2^20 by decide)
    omega
  rw [BitVec.toInt_mul, bmod_small] <;> omega

theorem tie_spec {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (x1 : x.m.toNat < 2^24)
    (x2 : -149 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 104) (y0 : y.m ≠ 0#64) (y1 : y.m.toNat < 2^24)
    (y2 : -149 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 104) (z1 : z.m.toNat < 2^25)
    (z2 : -150 ≤ z.e.toInt) (z3 : z.e.toInt ≤ 103) :
    ∃ (a i o j : Nat), x.m.toNat = a * 2^i ∧ a % 2 = 1 ∧ y.m.toNat = o * 2^j ∧ o % 2 = 1 ∧
      i < 24 ∧ j < 24 ∧
      (asif_m64_powf_tie x minus y z ≠ 0#32 ↔ -7 ≤ y.e.toInt + j ∧ y.e.toInt + j ≤ 8 ∧
        Tie a (x.e.toInt + i) (minus != 0#32) (o * 2^(y.e.toInt + j).toNat)
          (-(y.e.toInt + j)).toNat z.m.toNat z.e.toInt) := by
  obtain ⟨tx, ex, ox⟩ := ctzll_spec x0
  obtain ⟨ty, ey, oy⟩ := ctzll_spec y0
  have small {m a t : Nat} (h : m = a * 2^t) (l : m < 2^24) (o : a % 2 = 1) :
      t < 24 ∧ a < 2^24 := by
    have p := Nat.two_pow_pos t
    refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt ?_ l), ?_⟩
    · rw [h]; exact Nat.le_mul_of_pos_left _ (by omega)
    · exact Nat.lt_of_le_of_lt (by rw [h]; exact Nat.le_mul_of_pos_right _ p) l
  obtain ⟨tx, ax⟩ := small ex x1 ox
  obtain ⟨ty, ay⟩ := small ey y1 oy
  refine ⟨_, _, _, _, ex, ox, ey, oy, tx, ty, ?_⟩
  unfold asif_m64_powf_tie
  dsimp only
  have eb : (x.e + ctzll x.m).toInt = x.e.toInt + (ctzll x.m).toNat := by
    have i := nat_int (a := ctzll x.m) (by omega)
    rw [add_int (by omega) (by omega), i]
  have ek : (y.e + ctzll y.m).toInt = y.e.toInt + (ctzll y.m).toNat := by
    have i := nat_int (a := ctzll y.m) (by omega)
    rw [add_int (by omega) (by omega), i]
  rw [← ek, ← eb]
  have b1 : -149 ≤ (x.e + ctzll x.m).toInt := by omega
  have b2 : (x.e + ctzll x.m).toInt ≤ 127 := by omega
  clear eb ek ex ey
  generalize x.e + ctzll x.m = b at *
  generalize y.e + ctzll y.m = k at *
  generalize x.m >>> (ctzll x.m).toNat = a at *
  generalize y.m >>> (ctzll y.m).toNat = o at *
  have s1 : BitVec.slt 8#32 k = decide (8 < k.toInt) := by
    rw [BitVec.slt_eq_decide, show (8#32).toInt = 8 by decide]
  have s2 : BitVec.slt k (-7#32) = decide (k.toInt < -7) := by
    rw [BitVec.slt_eq_decide, show (-7#32).toInt = -7 by decide]
  have s3 : BitVec.slt 0#32 k = decide (0 < k.toInt) := by
    rw [BitVec.slt_eq_decide, show (0#32).toInt = 0 by decide]
  rw [s1, s2, s3]
  by_cases c1 : 8 < k.toInt ∨ k.toInt < -7
  · rw [show (decide (8 < k.toInt) || decide (k.toInt < -7)) = true by simpa using c1,
      Bool.cond_true]
    constructor
    · exact fun h => absurd rfl h
    · omega
  rw [show (decide (8 < k.toInt) || decide (k.toInt < -7)) = false by simpa using c1,
    Bool.cond_false]
  have hk : 0 ≤ k.toInt → k.toNat = k.toInt.toNat := by
    intro h; have l := k.isLt; have := BitVec.toInt_eq_toNat_cond k; split at this <;> omega
  have hr : (cond (decide (0 < k.toInt)) 0#32 (-k)).toNat = (-k.toInt).toNat := by
    by_cases c : 0 < k.toInt
    · rw [decide_eq_true c, Bool.cond_true]; show 0 = _; omega
    · rw [decide_eq_false c, Bool.cond_false, BitVec.toNat_neg]
      have l := k.isLt; have := BitVec.toInt_eq_toNat_cond k; split at this <;> omega
  have hn : (cond (decide (0 < k.toInt)) (o <<< k.toNat) o).toNat = o.toNat * 2^k.toInt.toNat ∧
      o.toNat * 2^k.toInt.toNat < 2^32 := by
    have p : 2^k.toInt.toNat ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
    have q : o.toNat * 2^k.toInt.toNat ≤ (2^24-1) * 2^8 := Nat.mul_le_mul (by omega) p
    refine ⟨?_, by omega⟩
    by_cases c : 0 < k.toInt
    · rw [decide_eq_true c, Bool.cond_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hk (by omega)]
      omega
    · rw [decide_eq_false c, Bool.cond_false, show k.toInt.toNat = 0 by omega, Nat.pow_zero,
        Nat.mul_one]
  obtain ⟨hn, n1⟩ := hn
  have hs : BitVec.slt 3#32 (cond (decide (0 < k.toInt)) 0#32 (-k)) =
      decide (3 < (-k.toInt).toNat) := by
    rw [BitVec.slt_eq_decide, show (3#32).toInt = 3 by decide,
      BitVec.toInt_eq_toNat_of_lt (by omega), hr]
    congr 1
    exact propext (by omega)
  rw [hs, hr]
  have r7 : (-k.toInt).toNat ≤ 7 := by omega
  have n0 : 0 < o.toNat * 2^k.toInt.toNat := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  rw [← hn] at n1 n0 ⊢
  clear hn hs hr hk s1 s2 s3
  generalize cond (decide (0 < k.toInt)) (o <<< k.toNat) o = n at *
  generalize (-k.toInt).toNat = r at *
  have hp : (1#64 <<< r).toNat = 2^r := by
    have : 2^r ≤ 2^7 := Nat.pow_le_pow_right (by decide) r7
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl]
    omega
  have p7 : 2^r ≤ 2^7 := Nat.pow_le_pow_right (by decide) r7
  have hi : (1#64 <<< r).toInt = 2^r := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), hp]; push_cast; rfl
  have left : (BitVec.signExtend 64 b * n).toInt = b.toInt * n.toNat := by
    have e : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
    have f : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by decide)
    rw [mul_int, e, f] <;> omega
  have right : (BitVec.signExtend 64 z.e * 1#64 <<< r).toInt = z.e.toInt * 2^r := by
    have f : (BitVec.signExtend 64 z.e).toInt = z.e.toInt :=
      BitVec.toInt_signExtend_of_le (by decide)
    have g : (1#64 <<< r).toInt = (2^r : Nat) := by rw [hi]; push_cast; rfl
    rw [mul_int, hi, f] <;> omega
  have nl : (-(BitVec.signExtend 64 b * n)).toInt = -(b.toInt * n.toNat) := by
    have a : b.toInt * n.toNat ≤ 127 * n.toNat := Int.mul_le_mul_of_nonneg_right b2 (by omega)
    have c : -149 * n.toNat ≤ b.toInt * n.toNat := Int.mul_le_mul_of_nonneg_right b1 (by omega)
    rw [BitVec.toInt_neg, left, bmod_small] <;> omega
  have eq : cond (minus != 0#32) (-(BitVec.signExtend 64 b * n)) (BitVec.signExtend 64 b * n) =
      BitVec.signExtend 64 z.e * 1#64 <<< r ↔ (if (minus != 0#32) = true then
        -(b.toInt * n.toNat) else b.toInt * n.toNat) = z.e.toInt * 2^r := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg BitVec.toInt h
      rw [right] at this
      rw [← this]
      cases (minus != 0#32)
      · exact left.symm
      · exact nl.symm
    · apply BitVec.eq_of_toInt_eq
      rw [right, ← h]
      cases (minus != 0#32)
      · exact left
      · exact nl
  unfold Tie
  have kk : -7 ≤ k.toInt ∧ k.toInt ≤ 8 := by omega
  by_cases c2 : (if (minus != 0#32) = true then -(b.toInt * n.toNat) else b.toInt * n.toNat) =
      z.e.toInt * 2^r
  case neg =>
    rw [bne_iff_ne.mpr (fun h => c2 (eq.mp h)), Bool.cond_true]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.2.2.1 c2⟩
  rw [bne_eq_false_iff_eq.mpr (eq.mpr c2), Bool.cond_false]
  have bits (p : Bool) : bit p ≠ 0#32 ↔ p = true := by cases p <;> decide
  by_cases c3 : a = 1#64
  · rw [c3, beq_self_eq_true, Bool.cond_true, bits, beq_iff_eq]
    have o1 : (1#64).toNat = 1 := rfl
    constructor
    · intro h; exact ⟨kk.1, kk.2, c2, .inl ⟨rfl, by rw [h]; rfl⟩⟩
    · rintro ⟨-, -, -, h | h⟩
      · exact BitVec.eq_of_toNat_eq h.2
      · exact absurd rfl h.1
  have c3' : a.toNat ≠ 1 := fun e => c3 (BitVec.eq_of_toNat_eq e)
  rw [beq_false_of_ne c3, Bool.cond_false]
  have s4 : BitVec.ult 16#64 n = decide (16 < n.toNat) := by
    rw [BitVec.ult_eq_decide]; rfl
  rw [s4]
  by_cases c4 : minus ≠ 0#32 ∨ 16 < n.toNat ∨ 3 < r
  · rw [show (minus != 0#32 || decide (16 < n.toNat) || decide (3 < r)) = true by
      simpa [or_assoc] using c4, Bool.cond_true]
    refine ⟨fun h => absurd rfl h, ?_⟩
    rintro ⟨-, -, -, h | ⟨-, h1, h2, h3, -⟩⟩
    · exact absurd h.1 c3'
    · have m0 : minus = 0#32 := by simpa using h1
      rcases c4 with c | c | c
      · exact absurd m0 c
      · omega
      · omega
  rw [show (minus != 0#32 || decide (16 < n.toNat) || decide (3 < r)) = false by
    simpa [and_assoc] using c4, Bool.cond_false]
  have m0 : minus = 0#32 := Classical.byContradiction fun h => c4 (.inl h)
  have p3 : 2^r ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨l1, g1⟩ := pow_loop (c := a) (s := 24) (n := n.toNat) (size := 8) (by decide) ax
    (by omega)
  obtain ⟨l2, g2⟩ := pow_loop (c := z.m) (s := 25) (n := 2^r) (size := 8) (by decide) z1 (by omega)
  rw [bits, beq_iff_eq, hp]
  refine (rest_loop l1 l2).trans ?_
  rw [g1, g2]
  constructor
  · exact fun h => ⟨kk.1, kk.2, c2, .inr ⟨c3', by rw [m0]; rfl, by omega, by omega, h⟩⟩
  · rintro ⟨-, -, -, h | h⟩
    · exact absurd h.1 c3'
    · exact h.2.2.2.2

end AsIf.Math64.PowfNear
