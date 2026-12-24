import AsIf.Math64.Source.HyperSide
import AsIf.Math64.TrigSide

/-!
The functions of `kernels/math64/hyper_side.h` as arithmetic of natural numbers, for any number `n`
of limbs. The number 1 in fixed point is `one n = 2^(64*(n-1))`, as in `TrigSide.lean`. What these
numbers have to do with the exponential is in `real/AsIfReal/Math64/HyperSide.lean`.
-/

namespace AsIf.Math64.HyperSide
open TrigSide

set_option exponentiation.threshold 600

variable {n : Nat} {r w z : List W64}

/-! The logarithm of 2 -/

/-- `m` terms of `1/(2j+1) + (1/(2j+3) + ...)/9`, in units of `1/u`. -/
def twoSum (u : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, j => twoSum u m (j+1)/9 + u/(2*j+1)

/-- `ln 2`, from the table for up to 8 limbs. -/
def twoNat (n : Nat) : Nat :=
  if n ≤ 8 then big ASIF_M64_LN2 / 2^(64*(8-n)) else twoSum (one n) (21*n) 0 * 2 / 3

theorem twoSum_le (u m j : Nat) : twoSum u m j ≤ 2*u := by
  induction m generalizing j with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have a := ih (j+1)
    have b := Nat.div_le_self u (2*j+1)
    rw [twoSum]
    omega

theorem table_lt : big ASIF_M64_LN2 < 2^448 := by decide +kernel

theorem twoNat_le (hn : 0 < n) : twoNat n ≤ 2 * one n := by
  unfold twoNat
  split
  · next h =>
    have : big ASIF_M64_LN2 / 2^(64*(8-n)) < one n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), one, ← Nat.pow_add,
        show 64*(n-1) + 64*(8-n) = 448 by omega]
      exact table_lt
    omega
  · have := twoSum_le (one n) (21*n) 0
    omega

theorem ln_two_sum_spec (hn : 0 < n) (hr : r.length = n) :
    (asif_m64_ln_two_sum r n).length = n ∧
      big (asif_m64_ln_two_sum r n) = twoSum (one n) (21*n) 0 * 2 / 3 := by
  have top := one_top hn
  have p1 := one_pos n
  have key : let s := loop (fun k (t, p) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * (((21 * n) - 1) - i)) + 1))
      let (_, p) := (asif_m64_div_limb p n 9#64)
      let (_, p) := (asif_m64_add p t n)
      (t, p)) (21*n) (limbs n, asif_m64_whole r 0#64 n)
      s.1.length = n ∧ s.2.length = n ∧ big s.2 = twoSum (one n) (21*n) (21*n - 21*n) := by
    refine loop_ind (fun k (s : List W64 × List W64) => s.1.length = n ∧ s.2.length = n ∧
      big s.2 = twoSum (one n) k (21*n - k)) ?_ ?_
    · obtain ⟨l, e⟩ := whole_spec 0#64 hn hr
      exact ⟨limbs_length n, l, by rw [e]; simp [twoSum]⟩
    · rintro k hk ⟨t, p⟩ ⟨lt, lp, e⟩
      dsimp only at lt lp e ⊢
      obtain ⟨l1, e1⟩ := whole_spec 1#64 hn lt
      obtain ⟨l2, e2⟩ := divSize_spec (2 * ((21*n - 1) - k) + 1) l1
      obtain ⟨l3, e3, -⟩ := div_limb_spec 9#64 (by decide) lp
      have j : 21*n - k = (21*n - 1 - k) + 1 := by omega
      have j' : 21*n - (k+1) = 21*n - 1 - k := by omega
      rw [e, j, show (9#64).toNat = 9 from rfl] at e3
      rw [e1, show (1#64).toNat = 1 from rfl, Nat.one_mul] at e2
      have b1 := twoSum_le (one n) k (21*n - 1 - k + 1)
      have b2 := Nat.div_le_self (one n) (2 * ((21*n - 1) - k) + 1)
      obtain ⟨l4, e4⟩ := add_exact l3 l2 (by rw [e3, e2, top]; omega)
      exact ⟨l2, l4, by rw [e4, e3, e2, j', twoSum]⟩
  rw [Nat.sub_self] at key
  obtain ⟨-, l, e⟩ := key
  have b := twoSum_le (one n) (21*n) 0
  unfold asif_m64_ln_two_sum
  dsimp only
  obtain ⟨l1, e1⟩ := mul_limb_exact 2#64 l (by
    rw [e, top, show (2#64).toNat = 2 from rfl]; omega)
  obtain ⟨l2, e2, -⟩ := div_limb_spec 3#64 (by decide) l1
  refine ⟨l2, ?_⟩
  rw [e1, e] at e2
  exact e2

theorem ln_two_spec (hn : 0 < n) (hr : r.length = n) :
    (asif_m64_ln_two r n).length = n ∧ big (asif_m64_ln_two r n) = twoNat n := by
  unfold asif_m64_ln_two twoNat
  by_cases h : n ≤ 8
  · rw [ite_eq_left h, show Nat.ble n 8 = true from Nat.ble_eq.mpr h]
    obtain ⟨l, e⟩ := part_spec (a := ASIF_M64_LN2) (8-n) hr
    refine ⟨l, ?_⟩
    change big (asif_m64_part r ASIF_M64_LN2 (8-n) n) = _
    rw [e, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le table_lt (Nat.pow_le_pow_right (by omega) (by omega))
  · have f : Nat.ble n 8 = false := by
      cases c : Nat.ble n 8
      · rfl
      · exact absurd (Nat.ble_eq.mp c) h
    rw [ite_eq_right h, f]
    exact ln_two_sum_spec hn hr

/-! The multiple of `ln 2` -/

/-- The integer part of a number in fixed point. -/
theorem nth_top {l : List W64} (hn : 0 < n) (hl : l.length = n) :
    (nth l (n-1)).toNat = big l / one n := by
  have d := big_drop l (by omega : n-1 ≤ l.length)
  have t := big_lt (l.take (n-1))
  rw [List.length_take, Nat.min_eq_left (by omega)] at t
  rw [drop_next l (by omega), show n-1+1 = n by omega, List.drop_eq_nil_of_le (by omega), big_one]
    at d
  rw [d, one, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt t, Nat.add_zero]

/-- `floor(5909/4096 * x)`. -/
def splitNat (n x : Nat) : Nat := x * 5909 / one n / 4096

theorem splitNat_lt {x : Nat} (lt : x < 2048 * one n) : splitNat n x < 2955 := by
  have p := one_pos n
  unfold splitNat
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos p (by omega))]
  omega

theorem split_spec (hn : 0 < n) (hr : r.length = n) (lt : big r < 2048 * one n)
    (le : twoNat n * splitNat n (big r) ≤ big r) :
    (asif_m64_ln_split r n).1.toNat = splitNat n (big r) ∧
      (asif_m64_ln_split r n).2.length = n ∧
      big (asif_m64_ln_split r n).2 = big r - twoNat n * splitNat n (big r) := by
  have top := one_top hn
  have p1 := one_pos n
  have small := splitNat_lt lt
  unfold asif_m64_ln_split
  dsimp only
  rw [copy_eq (limbs_length n) hr]
  obtain ⟨l1, e1⟩ := mul_limb_exact 0x1715#64 hr (by
    rw [top, show (0x1715#64).toNat = 5909 from rfl]; omega)
  rw [show (0x1715#64).toNat = 5909 from rfl] at e1
  have q : (nth (asif_m64_mul_limb r n 0x1715#64).2 (n-1) >>> 12 &&& 0xfff#64).toNat =
      splitNat n (big r) := by
    rw [BitVec.toNat_and, show (0xfff#64).toNat = 2^12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nth_top hn l1, e1]
    exact Nat.mod_eq_of_lt (by
      rw [show big r * 5909 / one n / 2^12 = splitNat n (big r) from rfl]; omega)
  generalize nth (asif_m64_mul_limb r n 0x1715#64).2 (n-1) >>> 12 &&& 0xfff#64 = c at q ⊢
  obtain ⟨l2, e2⟩ := ln_two_spec hn l1
  obtain ⟨l3, e3⟩ := mul_limb_exact c l2 (by
    rw [e2, q]
    exact Nat.lt_of_le_of_lt le (by omega))
  rw [e2, q] at e3
  refine ⟨?_, (sub_spec hr l3).1, ?_⟩
  · rw [BitVec.toNat_setWidth, q]
    omega
  · rw [sub_exact hr l3 (by rw [e3]; exact le), e3]

/-! The exponential -/

/-- `m` steps of `1 ± x/(j+1) * (1 ± x/(j+2) * ...)`. -/
def expSum (minus : Bool) (u x : Nat) : Nat → Nat → Nat
  | 0, _ => u
  | m+1, j => cond minus (u - expSum minus u x m (j+1) * x / u / (j+1))
      (u + expSum minus u x m (j+1) * x / u / (j+1))

theorem expSum_le {minus : Bool} {u x : Nat} (hu : 0 < u) (hx : 2*x ≤ u) (m j : Nat) :
    expSum minus u x m j ≤ 2*u ∧ expSum minus u x m (j+1) * x / u / (j+1) ≤ u := by
  have step : ∀ y, y ≤ 2*u → y * x / u / (j+1) ≤ u := by
    intro y hy
    refine Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_of_le_mul ?_)
    calc y * x ≤ 2*u*x := Nat.mul_le_mul_right _ hy
      _ = u*(2*x) := by rw [Nat.mul_comm 2 u, Nat.mul_assoc]
      _ ≤ u*u := Nat.mul_le_mul_left _ hx
  have all : ∀ m j, expSum minus u x m j ≤ 2*u := by
    intro m
    induction m with
    | zero => intro j; rw [expSum]; omega
    | succ m ih =>
      intro j
      have h : expSum minus u x m (j+1) * x / u / (j+1) ≤ u := by
        refine Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_of_le_mul ?_)
        calc expSum minus u x m (j+1) * x ≤ 2*u*x := Nat.mul_le_mul_right _ (ih _)
          _ = u*(2*x) := by rw [Nat.mul_comm 2 u, Nat.mul_assoc]
          _ ≤ u*u := Nat.mul_le_mul_left _ hx
      rw [expSum]
      cases minus
      · rw [Bool.cond_false]; omega
      · rw [Bool.cond_true]; exact Nat.le_trans (Nat.sub_le _ _) (by omega)
  exact ⟨all m j, step _ (all m (j+1))⟩

/-- `j` squares. -/
def squares (u w : Nat) : Nat → Nat
  | 0 => w
  | j+1 => squares u w j * squares u w j / u

/-- The number whose squares give the exponential of `r`. -/
def expStart (minus : Bool) (n r : Nat) : Nat := expSum minus (one n) (r/2^8) (6*n) 0

/-- `e^r` or `e^-r`. -/
def expNat (minus : Bool) (n r : Nat) : Nat := squares (one n) (expStart minus n r) 8

theorem exp_limbs_spec (minus : W) (hn : 0 < n) (hw : w.length = n) (hr : r.length = n)
    (le : big r ≤ one n)
    (small : ∀ j ≤ 8, squares (one n) (expStart (minus != 0#32) n (big r)) j ≤ 3 * one n) :
    (asif_m64_exp_limbs w r minus n).length = n ∧
      big (asif_m64_exp_limbs w r minus n) = expNat (minus != 0#32) n (big r) := by
  have top := one_top hn
  have p1 := one_pos n
  unfold asif_m64_exp_limbs
  dsimp only
  rw [copy_eq (limbs_length n) hr]
  obtain ⟨lx, ex⟩ := shr_spec 8#32 hr
  rw [show (8#32).toNat = 8 from rfl] at ex
  generalize asif_m64_shr r n 8#32 = x at lx ex ⊢
  have hx : 2 * big x ≤ one n := by omega
  have key : let s := loop (fun k (t, v, w) =>
      let i : Nat := k
      let (t, v) := (asif_m64_fixed_mul t v w x n)
      let t := (divSize t n ((6 * n) - i))
      let w := (asif_m64_whole w 1#64 n)
      let w :=
        cond (minus != 0#32)
          (let (_, w) := (asif_m64_sub w t n)
          w)
          (let (_, w) := (asif_m64_add w t n)
          w)
      (t, v, w)) (6*n) (limbs n, limbs (2*n), asif_m64_whole w 1#64 n)
      s.1.length = n ∧ s.2.1.length = 2*n ∧ s.2.2.length = n ∧
        big s.2.2 = expSum (minus != 0#32) (one n) (big x) (6*n) (6*n - 6*n) := by
    refine loop_ind (fun k (s : List W64 × List W64 × List W64) => s.1.length = n ∧
      s.2.1.length = 2*n ∧ s.2.2.length = n ∧
      big s.2.2 = expSum (minus != 0#32) (one n) (big x) k (6*n - k)) ?_ ?_
    · obtain ⟨l, e⟩ := whole_spec 1#64 hn hw
      exact ⟨limbs_length n, limbs_length _, l, by rw [e]; simp [expSum]⟩
    · rintro k hk ⟨t, v, w⟩ ⟨lt, lv, lw, h⟩
      dsimp only at lt lv lw h ⊢
      have j : 6*n - k = (6*n - 1 - k) + 1 := by omega
      have j' : 6*n - (k+1) = 6*n - 1 - k := by omega
      rw [j] at h ⊢
      rw [j']
      obtain ⟨hw, -⟩ := expSum_le (minus := minus != 0#32) p1 hx k (6*n - 1 - k + 1)
      obtain ⟨-, hs⟩ := expSum_le (minus := minus != 0#32) p1 hx k (6*n - 1 - k)
      obtain ⟨l1, l1', e1⟩ := fixed_mul_spec lt lv lw lx (mul_small hn (by omega) (by omega))
      obtain ⟨l2, e2⟩ := divSize_spec (6*n - 1 - k + 1) l1
      obtain ⟨l3, e3⟩ := whole_spec 1#64 hn lw
      rw [e1, h] at e2
      rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at e3
      rw [← e2] at hs
      rw [expSum, ← e2]
      cases minus != 0#32
      · rw [Bool.cond_false, Bool.cond_false]
        obtain ⟨l4, e4⟩ := add_exact l3 l2 (by rw [e3, top]; omega)
        exact ⟨l2, l1', l4, by rw [e4, e3]⟩
      · rw [Bool.cond_true, Bool.cond_true]
        exact ⟨l2, l1', (sub_spec l3 l2).1, by rw [sub_exact l3 l2 (by rw [e3]; exact hs), e3]⟩
  rw [Nat.sub_self] at key
  generalize loop _ (6*n) (limbs n, limbs (2*n), asif_m64_whole w 1#64 n) = s at key ⊢
  obtain ⟨t, v, w'⟩ := s
  obtain ⟨lt, lv, lw, h⟩ := key
  dsimp only at lt lv lw h ⊢
  rw [ex] at h
  have key := loop_ind (n := 8) (s := (t, w', v)) (f := fun k (t, w, v) =>
      let i : Nat := k
      let t := (asif_m64_copy t w n)
      let (w, v) := (asif_m64_fixed_mul w v t t n)
      (t, w, v))
    (fun k (s : List W64 × List W64 × List W64) => s.1.length = n ∧ s.2.1.length = n ∧
      s.2.2.length = 2*n ∧ big s.2.1 = squares (one n) (expStart (minus != 0#32) n (big r)) k)
    ⟨lt, lw, lv, h⟩ ?_
  · exact ⟨key.2.1, key.2.2.2⟩
  · rintro k hk ⟨t, w, v⟩ ⟨lt, lw, lv, h⟩
    dsimp only at lt lw lv h ⊢
    rw [copy_eq lt lw]
    have b := small k (by omega)
    rw [← h] at b
    obtain ⟨l1, l1', e1⟩ := fixed_mul_spec lw lv lw lw (mul_small hn (by omega) (by omega))
    exact ⟨lw, l1, l1', by rw [e1, h, squares]⟩

/-! The number `z` -/

/-- `2^-k * zm * 2^ze`, or a quarter of `zm` if that is `zm/2` or more. -/
def levelNat (n zm : Nat) (ze : Int) (k : Nat) : Nat :=
  zm * one n / 2^(if (k:Int) - 2 < ze then 2 else ((k:Int) - ze).toNat)

theorem level_spec (zm : W64) (ze k : W) (hn : 0 < n) (hz : z.length = n) (hk : k.toNat < 2955) :
    (asif_m64_hyper_level z zm ze k n).length = n ∧
      big (asif_m64_hyper_level z zm ze k n) = levelNat n zm.toNat ze.toInt k.toNat := by
  have sub : (k - 2#32).toInt = (k.toNat : Int) - 2 := by
    rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by omega), show (2#32).toInt = 2 from rfl,
      Int.bmod_def]
    omega
  obtain ⟨l, e⟩ := dyadic_spec zm (cond (BitVec.slt (k - 2#32) ze) 2#32 (k - ze)) hn hz
  refine ⟨l, e.trans ?_⟩
  unfold levelNat
  congr 2
  by_cases h : (k.toNat : Int) - 2 < ze.toInt
  · rw [ite_eq_left h, show BitVec.slt (k - 2#32) ze = true by simp [BitVec.slt, sub, h]]
    rfl
  · rw [ite_eq_right h, show BitVec.slt (k - 2#32) ze = false by simp [BitVec.slt, sub, h],
      Bool.cond_false, BitVec.toNat_sub]
    have := ze.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    split at h <;> split <;> omega

theorem levelNat_le (n k : Nat) {zm : Nat} (ze : Int) (h : zm < 2^64) :
    levelNat n zm ze k ≤ 2^62 * one n := by
  have two : 2^2 ≤ 2^(if (k:Int) - 2 < ze then 2 else ((k:Int) - ze).toNat) :=
    Nat.pow_le_pow_right (by omega) (by split <;> omega)
  have a := Nat.div_le_div_left (a := zm * one n) two (by omega)
  have b : zm * one n ≤ 2^64 * one n := Nat.mul_le_mul_right _ (by omega)
  unfold levelNat
  omega

/-! The comparison -/

/-- The argument in fixed point, twice for `tanh`. -/
def argNat (kind : W) (n m s : Nat) : Nat :=
  if 3 < kind.toNat then m * one n / 2^s * 2 else m * one n / 2^s

/-- What the numbers must satisfy so that nothing is lost. This is a fact about `ln 2` and the
exponential, not a condition. -/
structure Fits (n x : Nat) : Prop where
  lt : x < 2048 * one n
  le : twoNat n * splitNat n x ≤ x
  rest : x - twoNat n * splitNat n x ≤ one n
  up : ∀ j ≤ 8, squares (one n) (expStart false n (x - twoNat n * splitNat n x)) j ≤ 3 * one n
  down : ∀ j ≤ 8, squares (one n) (expStart true n (x - twoNat n * splitNat n x)) j ≤ 2 * one n

/-- The comparison for each function, from the remainder `r` of the argument and its `k`. -/
def hyperNat (kind : W) (n r k zm : Nat) (ze : Int) : W :=
  if kind = 0#32 then
    sideNat (expNat false n r) (levelNat n zm ze k + one n / 2^k)
  else if kind = 1#32 then
    sideNat (one n) (levelNat n zm ze 0 + expNat true n r / 2^k)
  else if kind = 2#32 then
    sideNat (expNat false n r / 2) (levelNat n zm ze k + expNat true n r / 2^(2*k+1))
  else if kind = 3#32 then
    sideNat (expNat false n r / 2 + expNat true n r / 2^(2*k+1)) (levelNat n zm ze k)
  else sideNat (one n) (levelNat n zm ze 0 + expNat true n r / 2^k +
    levelNat n zm ze 0 * (expNat true n r / 2^k) / one n)

/-- The end of the program: `x` against `z + y + p`. -/
theorem end_spec {x y z p : List W64} (lx : x.length = n) (ly : y.length = n)
    (lz : z.length = n) (lp : p.length = n)
    (small : big z + big y + big p < 2^(64*n)) :
    asif_m64_order x (asif_m64_add (asif_m64_add z y n).2 p n).2 n =
      sideNat (big x) (big z + big y + big p) := by
  obtain ⟨l1, e1⟩ := add_exact lz ly (by omega)
  obtain ⟨l2, e2⟩ := add_exact l1 lp (by rw [e1]; exact small)
  rw [order_spec lx l2, e2, e1]

theorem side_expm1 (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) :
    asif_m64_hyper_side 0#32 m s zm ze n =
      let q := asif_m64_ln_split (asif_m64_dyadic (limbs n) m s n) n
      asif_m64_order (asif_m64_exp_limbs (limbs n) q.2 0#32 n)
        (asif_m64_add (asif_m64_add (asif_m64_hyper_level (limbs n) zm ze q.1 n)
          (asif_m64_dyadic (limbs n) 1#64 q.1 n) n).2 (limbs n) n).2 n := rfl

theorem side_rest (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) :
    asif_m64_hyper_side 1#32 m s zm ze n =
      let q := asif_m64_ln_split (asif_m64_dyadic (limbs n) m s n) n
      asif_m64_order (asif_m64_whole (limbs n) 1#64 n)
        (asif_m64_add (asif_m64_add (asif_m64_hyper_level (limbs n) zm ze 0#32 n)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 1#32 n) n q.1) n).2 (limbs n) n).2 n :=
  rfl

theorem side_sinh (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) :
    asif_m64_hyper_side 2#32 m s zm ze n =
      let q := asif_m64_ln_split (asif_m64_dyadic (limbs n) m s n) n
      asif_m64_order (asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 0#32 n) n 1#32)
        (asif_m64_add (asif_m64_add (asif_m64_hyper_level (limbs n) zm ze q.1 n)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 1#32 n) n (2#32 * q.1 + 1#32)) n).2
          (limbs n) n).2 n := rfl

theorem side_cosh (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) :
    asif_m64_hyper_side 3#32 m s zm ze n =
      let q := asif_m64_ln_split (asif_m64_dyadic (limbs n) m s n) n
      asif_m64_order (asif_m64_add (asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 0#32 n) n 1#32)
          (asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 1#32 n) n (2#32 * q.1 + 1#32)) n).2
        (asif_m64_add (asif_m64_hyper_level (limbs n) zm ze q.1 n) (limbs n) n).2 n := rfl

theorem side_tanh {kind : W} (h : 3 < kind.toNat) (m : W64) (s : W) (zm : W64) (ze : W) (n : Nat) :
    asif_m64_hyper_side kind m s zm ze n =
      let q := asif_m64_ln_split (asif_m64_mul_limb (asif_m64_dyadic (limbs n) m s n) n 2#64).2 n
      let z := asif_m64_hyper_level (limbs n) zm ze 0#32 n
      let y := asif_m64_shr (asif_m64_exp_limbs (limbs n) q.2 1#32 n) n q.1
      asif_m64_order (asif_m64_whole (limbs n) 1#64 n) (asif_m64_add (asif_m64_add z y n).2
        (asif_m64_fixed_mul (limbs n) (limbs (2*n)) z y n).1 n).2 n := by
  have ne (c : W) (hc : c.toNat ≤ 3) : (kind == c) = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    omega
  unfold asif_m64_hyper_side
  rw [show BitVec.ult 3#32 kind = true by simpa [BitVec.ult] using h, ne 0#32 (by decide),
    ne 2#32 (by decide), ne 3#32 (by decide)]
  rfl

theorem hyper_side_spec (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) (hn : 0 < n)
    (h : Fits n (argNat kind n m.toNat s.toNat)) :
    asif_m64_hyper_side kind m s zm ze n =
      let x := argNat kind n m.toNat s.toNat
      hyperNat kind n (x - twoNat n * splitNat n x) (splitNat n x) zm.toNat ze.toInt := by
  have top := one_top hn
  have p1 := one_pos n
  obtain ⟨lm, em⟩ := dyadic_spec m s hn (limbs_length n)
  -- The arrays that hold the argument, the remainder and the two exponentials.
  have parts {r : List W64} (lr : r.length = n) (h : Fits n (big r)) :
      ∃ (k : W) (r' : List W64), asif_m64_ln_split r n = (k, r') ∧ k.toNat = splitNat n (big r) ∧
        k.toNat < 2955 ∧
        ((asif_m64_exp_limbs (limbs n) r' 0#32 n).length = n ∧
          big (asif_m64_exp_limbs (limbs n) r' 0#32 n) =
            expNat false n (big r - twoNat n * splitNat n (big r)) ∧
          expNat false n (big r - twoNat n * splitNat n (big r)) ≤ 3 * one n) ∧
        ((asif_m64_exp_limbs (limbs n) r' 1#32 n).length = n ∧
          big (asif_m64_exp_limbs (limbs n) r' 1#32 n) =
            expNat true n (big r - twoNat n * splitNat n (big r)) ∧
          expNat true n (big r - twoNat n * splitNat n (big r)) ≤ 2 * one n) := by
    obtain ⟨a, b, c⟩ := split_spec hn lr h.lt h.le
    have hk := splitNat_lt h.lt
    refine ⟨(asif_m64_ln_split r n).1, (asif_m64_ln_split r n).2, rfl, a, by rw [a]; exact hk,
      ?_, ?_⟩
    · obtain ⟨l, e⟩ := exp_limbs_spec 0#32 hn (limbs_length n) b (by rw [c]; exact h.rest)
        (by rw [c]; exact h.up)
      rw [c] at e
      exact ⟨l, e, h.up 8 (by omega)⟩
    · obtain ⟨l, e⟩ := exp_limbs_spec 1#32 hn (limbs_length n) b (by rw [c]; exact h.rest)
        (by rw [c]; exact fun j hj => Nat.le_trans (h.down j hj) (by omega))
      rw [c] at e
      exact ⟨l, e, h.down 8 (by omega)⟩
  have zl (k : Nat) := levelNat_le n k ze.toInt zm.isLt
  have twice {k : W} (hk : k.toNat < 2955) : (2#32 * k + 1#32).toNat = 2 * k.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#32).toNat = 2 from rfl,
      show (1#32).toNat = 1 from rfl]
    omega
  have b0 := big_limbs n
  dsimp only
  by_cases k0 : kind = 0#32
  · subst k0
    rw [argNat, ite_eq_right (by decide)] at h ⊢
    rw [← em] at h ⊢
    obtain ⟨k, r', e, ek, hk, ⟨la, ea, ba⟩, -⟩ := parts lm h
    obtain ⟨lz, ez⟩ := level_spec zm ze k hn (limbs_length n) hk
    obtain ⟨ly, ey⟩ := dyadic_spec 1#64 k hn (limbs_length n)
    rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at ey
    have := Nat.div_le_self (one n) (2^k.toNat)
    have := zl k.toNat
    rw [side_expm1, e, hyperNat, ite_eq_left rfl]
    dsimp only
    rw [end_spec la ly lz (limbs_length n) (by rw [ez, ey, b0, top]; omega), ez, ey, ea, b0, ek,
      Nat.add_zero]
  by_cases k1 : kind = 1#32
  · subst k1
    rw [argNat, ite_eq_right (by decide)] at h ⊢
    rw [← em] at h ⊢
    obtain ⟨k, r', e, ek, hk, -, ⟨lb, eb, bb⟩⟩ := parts lm h
    obtain ⟨lz, ez⟩ := level_spec zm ze 0#32 hn (limbs_length n) (by decide)
    obtain ⟨ly, ey⟩ := shr_spec k lb
    obtain ⟨lx, ex⟩ := whole_spec 1#64 hn (limbs_length n)
    rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at ex
    rw [eb] at ey
    rw [show (0#32).toNat = 0 from rfl] at ez
    have := Nat.div_le_self (expNat true n (big (asif_m64_dyadic (limbs n) m s n) - twoNat n *
      splitNat n (big (asif_m64_dyadic (limbs n) m s n)))) (2^k.toNat)
    have := zl 0
    rw [side_rest, e, hyperNat, ite_eq_right (by decide), ite_eq_left rfl]
    dsimp only
    rw [end_spec lx ly lz (limbs_length n) (by rw [ez, ey, b0, top]; omega), ez, ey, ex, b0, ek,
      Nat.add_zero]
  by_cases k2 : kind = 2#32
  · subst k2
    rw [argNat, ite_eq_right (by decide)] at h ⊢
    rw [← em] at h ⊢
    obtain ⟨k, r', e, ek, hk, ⟨la, ea, ba⟩, ⟨lb, eb, bb⟩⟩ := parts lm h
    obtain ⟨lz, ez⟩ := level_spec zm ze k hn (limbs_length n) hk
    obtain ⟨lx, ex⟩ := shr_spec 1#32 la
    obtain ⟨ly, ey⟩ := shr_spec (2#32 * k + 1#32) lb
    rw [ea, show (1#32).toNat = 1 from rfl, Nat.pow_one] at ex
    rw [eb, twice hk] at ey
    have := Nat.div_le_self (expNat true n (big (asif_m64_dyadic (limbs n) m s n) - twoNat n *
      splitNat n (big (asif_m64_dyadic (limbs n) m s n)))) (2^(2*k.toNat+1))
    have := zl k.toNat
    rw [side_sinh, e, hyperNat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    dsimp only
    rw [end_spec lx ly lz (limbs_length n) (by rw [ez, ey, b0, top]; omega), ez, ey, ex, b0, ek,
      Nat.add_zero]
  by_cases k3 : kind = 3#32
  · subst k3
    rw [argNat, ite_eq_right (by decide)] at h ⊢
    rw [← em] at h ⊢
    obtain ⟨k, r', e, ek, hk, ⟨la, ea, ba⟩, ⟨lb, eb, bb⟩⟩ := parts lm h
    obtain ⟨lz, ez⟩ := level_spec zm ze k hn (limbs_length n) hk
    obtain ⟨lx, ex⟩ := shr_spec 1#32 la
    obtain ⟨ly, ey⟩ := shr_spec (2#32 * k + 1#32) lb
    rw [ea, show (1#32).toNat = 1 from rfl, Nat.pow_one] at ex
    rw [eb, twice hk] at ey
    have := Nat.div_le_self (expNat true n (big (asif_m64_dyadic (limbs n) m s n) - twoNat n *
      splitNat n (big (asif_m64_dyadic (limbs n) m s n)))) (2^(2*k.toNat+1))
    have := zl k.toNat
    rw [side_cosh, e, hyperNat, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
    dsimp only
    obtain ⟨l1, e1⟩ := add_exact lx ly (by rw [ex, ey, top]; omega)
    obtain ⟨l2, e2⟩ := add_exact lz (limbs_length n) (by rw [ez, b0, top]; omega)
    rw [b0, Nat.add_zero] at e2
    rw [order_spec l1 l2, e1, e2, ez, ey, ex, ek]
  have big3 : 3 < kind.toNat := by
    have ne (c : W) (hc : kind ≠ c) : kind.toNat ≠ c.toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have a0 := ne _ k0
    have a1 := ne _ k1
    have a2 := ne _ k2
    have a3 := ne _ k3
    simp only [BitVec.toNat_ofNat] at a0 a1 a2 a3
    omega
  rw [argNat, ite_eq_left big3] at h ⊢
  obtain ⟨lm, em'⟩ := mul_limb_exact 2#64 lm (by
    have := h.lt
    rw [em, show (2#64).toNat = 2 from rfl, top]
    omega)
  rw [em, show (2#64).toNat = 2 from rfl] at em'
  rw [side_tanh big3]
  rw [← em'] at h ⊢
  generalize (asif_m64_mul_limb (asif_m64_dyadic (limbs n) m s n) n 2#64).2 = r at lm h ⊢
  obtain ⟨k, r', e, ek, hk, -, ⟨lb, eb, bb⟩⟩ := parts lm h
  obtain ⟨lz, ez⟩ := level_spec zm ze 0#32 hn (limbs_length n) (by decide)
  obtain ⟨ly, ey⟩ := shr_spec k lb
  obtain ⟨lx, ex⟩ := whole_spec 1#64 hn (limbs_length n)
  rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at ex
  rw [eb] at ey
  rw [show (0#32).toNat = 0 from rfl] at ez
  have le := Nat.div_le_self (expNat true n (big r - twoNat n * splitNat n (big r))) (2^k.toNat)
  have z0 := zl 0
  rw [e, hyperNat, ite_eq_right k0, ite_eq_right k1, ite_eq_right k2, ite_eq_right k3]
  dsimp only
  rw [← ez] at z0
  have yb : big (asif_m64_shr (asif_m64_exp_limbs (limbs n) r' 1#32 n) n k) ≤ 2 * one n := by
    rw [ey]; omega
  have prod := Nat.mul_le_mul z0 yb
  have prod' : big (asif_m64_hyper_level (limbs n) zm ze 0#32 n) *
      big (asif_m64_shr (asif_m64_exp_limbs (limbs n) r' 1#32 n) n k) ≤ one n * (2^63 * one n) := by
    refine Nat.le_trans prod (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm (one n)]
  obtain ⟨lp, -, ep⟩ := fixed_mul_spec (limbs_length n) (limbs_length (2*n)) lz ly (by
    refine Nat.lt_of_le_of_lt prod' (Nat.mul_lt_mul_of_pos_left ?_ p1)
    rw [top]; omega)
  have pb := Nat.div_le_of_le_mul prod'
  rw [← ep] at pb
  rw [end_spec lx ly lz lp (by rw [top]; omega), ep, ez, ey, ex, ek]

/-! The loop -/

/-- The first number of limbs. -/
def startLimbs (s ze : W) : Nat := max s.toNat (-ze.toInt).toNat / 64 + 4

theorem hyper_above_eq (fuel : Nat) (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) :
    asif_m64_hyper_above fuel kind m s zm ze =
      doubling (asif_m64_hyper_side kind m s zm ze) fuel (startLimbs s ze) := by
  have low : (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32).toNat = (-ze.toInt).toNat := by
    have := ze.isLt
    by_cases h : ze.toInt < 0
    · rw [show BitVec.slt ze 0#32 = true by simpa [BitVec.slt] using h, Bool.cond_true,
        BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
      rw [BitVec.toInt_eq_toNat_cond] at h ⊢
      split at h <;> split <;> omega
    · rw [show BitVec.slt ze 0#32 = false by simpa [BitVec.slt] using h, Bool.cond_false,
        show (0#32).toNat = 0 from rfl]
      omega
  have start : (udiv (cond (BitVec.ult (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32) s) s
      (cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32)) 64#32).toNat + 4 = startLimbs s ze := by
    rw [udiv, BitVec.toNat_udiv, show (64#32).toNat = 64 from rfl, startLimbs]
    congr 2
    rw [← low]
    generalize cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32 = c
    by_cases h : c.toNat < s.toNat
    · rw [show BitVec.ult c s = true by simpa [BitVec.ult] using h, Bool.cond_true]
      omega
    · rw [show BitVec.ult c s = false by simpa [BitVec.ult] using h, Bool.cond_false]
      omega
  rw [← start]
  rfl

end AsIf.Math64.HyperSide
