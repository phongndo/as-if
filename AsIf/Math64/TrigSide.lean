import AsIf.Math64.Limbs
import AsIf.Math64.Source.TrigSide

/-!
The functions of `kernels/math64/trig_side.h` as arithmetic of natural numbers, for any number `n`
of limbs. The number 1 in fixed point is `one n = 2^(64*(n-1))`. What these numbers have to do with
the sine and the cosine is in `real/AsIfReal/Math64/TrigSide.lean`.
-/

namespace AsIf.Math64.TrigSide

variable {n : Nat} {r a b : List W64}

/-! Fixed point -/

/-- The number 1 with `n` limbs, of which the last one is the integer part. -/
def one (n : Nat) : Nat := 2^(64*(n-1))

theorem one_pos (n : Nat) : 0 < one n := Nat.two_pow_pos _

theorem one_top (h : 0 < n) : 2^(64*n) = 2^64 * one n := by
  unfold one
  rw [← Nat.pow_add]
  congr 1
  omega

theorem one_big (h : 2 ≤ n) : 2^64 ≤ one n := Nat.pow_le_pow_right (by omega) (by omega)

theorem nth_set_same {l : List W64} {i : Nat} (x : W64) (h : i < l.length) :
    nth (setNth l i x) i = x := by simp [nth, setNth, h]

theorem nth_set_other {l : List W64} {i j : Nat} (x : W64) (h : j ≠ i) :
    nth (setNth l i x) j = nth l j := by
  simp [nth, setNth, List.getElem?_set_ne (Ne.symm h)]

/-- Limbs in the middle of an array. -/
theorem part_spec (low : Nat) (hr : r.length = n) :
    (asif_m64_part r a low n).length = n ∧
      big (asif_m64_part r a low n) = big a / 2^(64*low) % 2^(64*n) := by
  have key : (asif_m64_part r a low n).length = n ∧
      ∀ j < n, nth (asif_m64_part r a low n) j = nth a (low + j) := by
    unfold asif_m64_part
    refine loop_ind (fun k s => s.length = n ∧ ∀ j < k, nth s j = nth a (low + j))
      ⟨hr, by omega⟩ ?_
    rintro k hk s ⟨l, h⟩
    refine ⟨by simp [setNth, l], fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · rw [nth_set_other _ (by omega), h j lt]
    · rw [nth_set_same _ (by omega)]
  refine ⟨key.1, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_big, testBit_big]
  by_cases h : i/64 < n
  · rw [key.2 _ h, show (i + 64*low)/64 = low + i/64 by omega, show (i + 64*low)%64 = i%64 by omega]
    simp [show i < 64*n by omega]
  · rw [nth_over _ (by omega)]
    simp [show ¬ i < 64*n by omega]

theorem whole_spec (c : W64) (h : 0 < n) (hr : r.length = n) :
    (asif_m64_whole r c n).length = n ∧ big (asif_m64_whole r c n) = c.toNat * one n := by
  unfold asif_m64_whole
  dsimp only
  have zero : loop (fun k r => setNth r k 0#64) n r = limbs n := by
    refine Eq.trans (loop_ind (fun k s => s = limbs k ++ r.drop k) (by simp [limbs]) ?_) ?_
    · rintro k hk _ rfl
      have := setNth_mid (limbs k) (r.drop (k+1)) (nth r k) 0#64
      rw [limbs_length] at this
      rw [drop_next r (by omega), this, limbs, limbs, List.replicate_succ']
    · rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have split : limbs (m+1) = limbs m ++ 0#64 :: [] := by
    rw [limbs, limbs, List.replicate_succ']
  have set := setNth_mid (limbs m) [] 0#64 c
  rw [limbs_length] at set
  rw [zero, split, Nat.add_sub_cancel, set]
  refine ⟨by simp, ?_⟩
  rw [List.append_nil, big_append, big_limbs, big_one, limbs_length, one, Nat.add_sub_cancel,
    Nat.zero_add, Nat.mul_comm]

/-- The number `c / 2^s`. -/
theorem dyadic_spec (c : W64) (s : W) (h : 0 < n) (hr : r.length = n) :
    (asif_m64_dyadic r c s n).length = n ∧
      big (asif_m64_dyadic r c s n) = c.toNat * one n / 2^s.toNat := by
  obtain ⟨l, e⟩ := whole_spec c h hr
  obtain ⟨l2, e2⟩ := shr_spec s l
  exact ⟨l2, by rw [asif_m64_dyadic, e2, e]⟩

/-- A product with a limb that leaves no carry. -/
theorem mul_limb_exact (c : W64) (hr : r.length = n) (small : big r * c.toNat < 2^(64*n)) :
    (asif_m64_mul_limb r n c).2.length = n ∧ big (asif_m64_mul_limb r n c).2 = big r * c.toNat := by
  obtain ⟨l, e⟩ := mul_limb_spec c hr
  refine ⟨l, ?_⟩
  rcases Nat.eq_zero_or_pos (asif_m64_mul_limb r n c).1.toNat with z | p
  · rw [← e, z, Nat.mul_zero, Nat.add_zero]
  · have := Nat.mul_le_mul_left (2^(64*n)) p
    omega

/-- A sum that leaves no carry. -/
theorem add_exact (hr : r.length = n) (ha : a.length = n) (small : big r + big a < 2^(64*n)) :
    (asif_m64_add r a n).2.length = n ∧ big (asif_m64_add r a n).2 = big r + big a := by
  obtain ⟨l, -, e⟩ := add_spec hr ha
  refine ⟨l, ?_⟩
  rcases Nat.eq_zero_or_pos (asif_m64_add r a n).1.toNat with z | p
  · rw [← e, z, Nat.mul_zero, Nat.add_zero]
  · have := Nat.mul_le_mul_left (2^(64*n)) p
    omega

/-- The product of two numbers in fixed point, rounded down. -/
theorem fixed_mul_spec {w : List W64} (hr : r.length = n) (hw : w.length = 2*n)
    (ha : a.length = n) (hb : b.length = n) (small : big a * big b < one n * 2^(64*n)) :
    (asif_m64_fixed_mul r w a b n).1.length = n ∧ (asif_m64_fixed_mul r w a b n).2.length = 2*n ∧
      big (asif_m64_fixed_mul r w a b n).1 = big a * big b / one n := by
  obtain ⟨l, e⟩ := mul_spec hw ha hb
  obtain ⟨l2, e2⟩ := part_spec (r := r) (a := asif_m64_mul w a b n) (n-1) hr
  refine ⟨l2, l, ?_⟩
  unfold asif_m64_fixed_mul
  dsimp only
  rw [e2, e, ← one, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul small

/-! The comparison -/

theorem far_spec {d : List W64} (hd : d.length = n) :
    loop (fun k far => far ||| nth d (1 + k)) (n-1) 0#64 = 0#64 ↔ big d < 2^64 := by
  have key := loop_ind (n := n-1) (s := 0#64) (f := fun k far => far ||| nth d (1 + k))
    (fun k far => far = 0#64 ↔ ∀ j < k, nth d (1 + j) = 0#64) (by simp) ?_
  · rw [key]
    constructor
    · intro h
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rw [testBit_big]
      by_cases lt : i/64 < n
      · have := h (i/64 - 1) (by omega)
        rw [show 1 + (i/64 - 1) = i/64 by omega] at this
        rw [this]
        simp
      · rw [nth_over _ (by omega)]
        simp
    · intro h j hj
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      have := testBit_big d (64*(1+j) + i)
      rw [show (64*(1+j) + i)/64 = 1+j by omega, show (64*(1+j) + i)%64 = i by omega] at this
      rw [← this, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
        (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  · intro k hk far h
    rw [BitVec.or_eq_zero_iff, h]
    constructor
    · rintro ⟨p, q⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact p j lt
      · exact q
    · exact fun p => ⟨fun j hj => p j (by omega), p k (by omega)⟩

/-- A comparison that ignores a difference below `2^64` units: 1 for above, 2 for below. -/
def sideNat (x y : Nat) : W := if y + 2^64 ≤ x then 1#32 else if x + 2^64 ≤ y then 2#32 else 0#32

theorem order_spec (ha : a.length = n) (hb : b.length = n) :
    asif_m64_order a b n = sideNat (big a) (big b) := by
  unfold asif_m64_order sideNat
  dsimp only
  rw [copy_eq (limbs_length n) ha]
  obtain ⟨l1, -, -⟩ := sub_spec ha hb
  rw [copy_eq l1 hb]
  obtain ⟨l2, -, -⟩ := sub_spec hb ha
  rw [sub_borrow ha hb]
  by_cases lt : big a < big b
  · have e := sub_exact hb ha (by omega)
    have f := far_spec l2
    rw [e] at f
    rw [ite_eq_left lt]
    simp only [show (1#64 != 0#64) = true from rfl, Bool.cond_true]
    by_cases h : big a + 2^64 ≤ big b
    · have z := mt f.mp (by omega)
      rw [ite_eq_right (by omega), ite_eq_left h]
      simp [z]
    · have z := f.mpr (by omega)
      rw [ite_eq_right (by omega), ite_eq_right h, z]
      rfl
  · have e := sub_exact ha hb (by omega)
    have f := far_spec l1
    rw [e] at f
    rw [ite_eq_right lt]
    simp only [show (0#64 != 0#64) = false from rfl, Bool.cond_false]
    by_cases h : big b + 2^64 ≤ big a
    · have z := mt f.mp (by omega)
      rw [ite_eq_left h]
      simp [z]
    · have z := f.mpr (by omega)
      rw [ite_eq_right h, ite_eq_right (by omega), z]
      rfl

/-! The arctangent series and `π`. The steps go from the last term to the first. -/

/-- `m` terms of `1/(2j+1) - (1/(2j+3) - ...)/q2`, in units of `1/u`. -/
def arcNat (u q2 : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, j => u/(2*j+1) - arcNat u q2 m (j+1)/q2

theorem arcNat_le (u q2 m j : Nat) : arcNat u q2 m j ≤ u/(2*j+1) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact Nat.sub_le _ _

theorem arcNat_next (u q2 m j : Nat) : arcNat u q2 m (j+1)/q2 ≤ u/(2*j+1) :=
  Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (arcNat_le u q2 m (j+1))
    (Nat.div_le_div_left (by omega) (by omega)))

theorem one_lt_top (h : 0 < n) : one n < 2^(64*n) := by
  have := one_pos n
  rw [one_top h]
  omega

theorem arctan_spec (q2 : W64) (terms : Nat) (hn : 0 < n) (hq : 0 < q2.toNat) (hr : r.length = n) :
    (asif_m64_arctan r q2 terms n).length = n ∧
      big (asif_m64_arctan r q2 terms n) = arcNat (one n) q2.toNat terms 0 := by
  have key : let s := loop (fun k (t, s) =>
      let i : Nat := k
      let t := (asif_m64_whole t 1#64 n)
      let t := (divSize t n ((2 * ((terms - 1) - i)) + 1))
      let (_, s) := (asif_m64_div_limb s n q2)
      let (_, t) := (asif_m64_sub t s n)
      let s := (asif_m64_copy s t n)
      (t, s)) terms (limbs n, asif_m64_whole r 0#64 n)
      s.1.length = n ∧ s.2.length = n ∧
        big s.2 = arcNat (one n) q2.toNat terms (terms - terms) := by
    refine loop_ind (fun k (s : List W64 × List W64) => s.1.length = n ∧ s.2.length = n ∧
      big s.2 = arcNat (one n) q2.toNat k (terms - k)) ?_ ?_
    · obtain ⟨l, e⟩ := whole_spec 0#64 hn hr
      exact ⟨limbs_length n, l, by rw [e]; simp [arcNat]⟩
    · rintro k hk ⟨t, s⟩ ⟨lt, ls, e⟩
      dsimp only at lt ls e ⊢
      obtain ⟨l1, e1⟩ := whole_spec 1#64 hn lt
      obtain ⟨l2, e2⟩ := divSize_spec (2 * ((terms - 1) - k) + 1) l1
      obtain ⟨l3, e3, -⟩ := div_limb_spec q2 hq ls
      have j : terms - k = (terms - 1 - k) + 1 := by omega
      have j' : terms - (k+1) = terms - 1 - k := by omega
      rw [e, j] at e3
      rw [e1, show (1#64).toNat = 1 from rfl, Nat.one_mul] at e2
      obtain ⟨l4, -, -⟩ := sub_spec l2 l3
      have e4 := sub_exact l2 l3 (by rw [e2, e3]; exact arcNat_next _ _ _ _)
      rw [copy_eq l3 l4]
      exact ⟨l4, l4, by rw [e4, e2, e3, j', arcNat]⟩
  rw [Nat.sub_self] at key
  exact key.2

/-- `16 atan(1/5) - 4 atan(1/239)`. -/
def piNat (n : Nat) : Nat :=
  arcNat (one n) 25 (14*n) 0 * 16 / 5 - arcNat (one n) 57121 (5*n) 0 * 4 / 239

theorem arcNat_ge (u q2 m : Nat) (h : 2 ≤ q2) : u/2 ≤ arcNat u q2 (m+1) 0 := by
  have a := arcNat_le u q2 m 1
  have b : arcNat u q2 m (0+1) / q2 ≤ arcNat u q2 m (0+1) / 2 := Nat.div_le_div_left h (by omega)
  simp only [Nat.zero_add] at b
  simp only [arcNat, Nat.zero_add, Nat.mul_zero, Nat.div_one]
  omega

theorem piNat_order (hn : 0 < n) :
    arcNat (one n) 57121 (5*n) 0 * 4 / 239 ≤ arcNat (one n) 25 (14*n) 0 * 16 / 5 := by
  have a := arcNat_le (one n) 57121 (5*n) 0
  have b := arcNat_ge (one n) 25 (14*n-1) (by omega)
  rw [show 14*n-1+1 = 14*n by omega] at b
  simp only [Nat.mul_zero, Nat.zero_add, Nat.div_one] at a
  have := one_pos n
  omega

theorem pi_spec (hn : 0 < n) (hr : r.length = n) :
    (asif_m64_pi r n).length = n ∧ big (asif_m64_pi r n) = piNat n := by
  have top := one_top hn
  have := one_pos n
  unfold asif_m64_pi
  dsimp only
  obtain ⟨l1, e1⟩ := arctan_spec 25#64 (14*n) hn (by decide) hr
  have b1 := arcNat_le (one n) 25 (14*n) 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.div_one] at b1
  rw [show (25#64).toNat = 25 from rfl] at e1
  obtain ⟨l2, e2⟩ := mul_limb_exact 16#64 l1 (by
    rw [e1, top, show (16#64).toNat = 16 from rfl]; omega)
  obtain ⟨l3, e3, -⟩ := div_limb_spec 5#64 (by decide) l2
  obtain ⟨m1, f1⟩ := arctan_spec 57121#64 (5*n) hn (by decide) (limbs_length n)
  have b2 := arcNat_le (one n) 57121 (5*n) 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.div_one] at b2
  rw [show (57121#64).toNat = 57121 from rfl] at f1
  obtain ⟨m2, f2⟩ := mul_limb_exact 4#64 m1 (by
    rw [f1, top, show (4#64).toNat = 4 from rfl]; omega)
  obtain ⟨m3, f3, -⟩ := div_limb_spec 239#64 (by decide) m2
  rw [e2, e1, show (16#64).toNat = 16 from rfl, show (5#64).toNat = 5 from rfl] at e3
  rw [f2, f1, show (4#64).toNat = 4 from rfl, show (239#64).toNat = 239 from rfl] at f3
  refine ⟨(sub_spec l3 m3).1, ?_⟩
  have e := sub_exact l3 m3 (by rw [e3, f3]; exact piNat_order hn)
  rw [e3, f3] at e
  exact e

theorem piNat_le (n : Nat) : piNat n ≤ 4 * one n := by
  have b := arcNat_le (one n) 25 (14*n) 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.div_one] at b
  unfold piNat
  omega

/-! The sine and the cosine -/

/-- `m` steps of `1 - q/((e+1)(e+2)) * (1 - q/((e+3)(e+4)) * ...)`, from the step `j`. -/
def tailNat (u q e : Nat) : Nat → Nat → Nat
  | 0, _ => u
  | m+1, j => u - tailNat u q e m (j+1) * q / u / (2*j+e+1) / (2*j+e+2)

theorem tailNat_le (u q e m j : Nat) : tailNat u q e m j ≤ u := by
  cases m with
  | zero => exact Nat.le_refl _
  | succ m => exact Nat.sub_le _ _

theorem tailNat_next {u q e : Nat} (m j : Nat) (hu : 0 < u) (hq : q ≤ 10*u) (he : 2 ≤ e) :
    tailNat u q e m (j+1) * q / u / (2*j+e+1) / (2*j+e+2) ≤ u := by
  have a : tailNat u q e m (j+1) * q / u ≤ q := by
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ (tailNat_le _ _ _ _ _)
  have b : 3*4 ≤ (2*j+e+1)*(2*j+e+2) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.div_div_eq_div_mul]
  have c := Nat.div_le_div_left (a := tailNat u q e m (j+1) * q / u) b (by omega)
  omega

theorem mul_small {x y : Nat} (hn : 0 < n) (hx : x ≤ 10 * one n) (hy : y ≤ 10 * one n) :
    x * y < one n * 2^(64*n) := by
  have := one_pos n
  have h : x * y ≤ one n * (100 * one n) := by
    calc x * y ≤ (10 * one n) * (10 * one n) := Nat.mul_le_mul hx hy
      _ = one n * (100 * one n) := by
        rw [show 10 * one n * (10 * one n) = (10*10) * (one n * one n) by
          rw [Nat.mul_mul_mul_comm], Nat.mul_left_comm (one n)]
  refine Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left ?_ this)
  rw [one_top hn]
  omega

theorem tail_spec {q : List W64} (e : Nat) (hn : 0 < n) (hr : r.length = n) (hq : q.length = n)
    (he : 2 ≤ e) (small : big q ≤ 10 * one n) :
    (asif_m64_tail r q e n).length = n ∧
      big (asif_m64_tail r q e n) = tailNat (one n) (big q) e (12*n) 0 := by
  have key : let s := loop (fun k (t, v, w) =>
      let i : Nat := k
      let j : Nat := ((2 * (((12 * n) - 1) - i)) + e)
      let (t, v) := (asif_m64_fixed_mul t v w q n)
      let t := (divSize t n (j + 1))
      let t := (divSize t n (j + 2))
      let w := (asif_m64_whole w 1#64 n)
      let (_, w) := (asif_m64_sub w t n)
      (t, v, w)) (12*n) (limbs n, limbs (2*n), asif_m64_whole r 1#64 n)
      s.1.length = n ∧ s.2.1.length = 2*n ∧ s.2.2.length = n ∧
        big s.2.2 = tailNat (one n) (big q) e (12*n) (12*n - 12*n) := by
    refine loop_ind (fun k (s : List W64 × List W64 × List W64) => s.1.length = n ∧
      s.2.1.length = 2*n ∧ s.2.2.length = n ∧
      big s.2.2 = tailNat (one n) (big q) e k (12*n - k)) ?_ ?_
    · obtain ⟨l, e⟩ := whole_spec 1#64 hn hr
      exact ⟨limbs_length n, limbs_length _, l, by rw [e]; simp [tailNat]⟩
    · rintro k hk ⟨t, v, w⟩ ⟨lt, lv, lw, h⟩
      dsimp only at lt lv lw h ⊢
      have hw := tailNat_le (one n) (big q) e k (12*n - k)
      rw [← h] at hw
      obtain ⟨l1, l1', e1⟩ := fixed_mul_spec lt lv lw hq (mul_small hn (by omega) small)
      obtain ⟨l2, e2⟩ := divSize_spec (2 * (12*n - 1 - k) + e + 1) l1
      obtain ⟨l3, e3⟩ := divSize_spec (2 * (12*n - 1 - k) + e + 2) l2
      obtain ⟨l4, e4⟩ := whole_spec 1#64 hn lw
      have j : 12*n - k = (12*n - 1 - k) + 1 := by omega
      have j' : 12*n - (k+1) = 12*n - 1 - k := by omega
      rw [e2, e1, h, j] at e3
      rw [show (1#64).toNat = 1 from rfl, Nat.one_mul] at e4
      have e5 := sub_exact l4 l3 (by
        rw [e3, e4]; exact tailNat_next _ _ (one_pos n) small he)
      exact ⟨l3, l1', (sub_spec l4 l3).1, by rw [e5, e4, e3, j', tailNat]⟩
  rw [Nat.sub_self] at key
  exact key.2.2

/-- `1 - cos t`. -/
def cosNat (n t : Nat) : Nat :=
  let q := t*t/one n
  q * tailNat (one n) q 2 (12*n) 0 / one n / 2

/-- `t - sin t`. -/
def sinNat (n t : Nat) : Nat :=
  let q := t*t/one n
  t*q/one n/6 * tailNat (one n) q 3 (12*n) 0 / one n

theorem square_le {u t : Nat} (hu : 0 < u) (h : t*t ≤ 10*(u*u)) : t ≤ 4*u ∧ t*t/u ≤ 10*u := by
  constructor
  · refine Decidable.byContradiction fun c => ?_
    have : (4*u)*(4*u) ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
    rw [show 4*u*(4*u) = 16*(u*u) by rw [Nat.mul_mul_mul_comm]] at this
    have := Nat.mul_pos hu hu
    omega
  · refine Nat.div_le_of_le_mul ?_
    rwa [Nat.mul_left_comm]

theorem square_spec {t q v : List W64} (hn : 0 < n) (ht : t.length = n) (hq : q.length = n)
    (hv : v.length = 2*n) (small : big t * big t ≤ 10 * (one n * one n)) :
    (asif_m64_fixed_mul q v t t n).1.length = n ∧ (asif_m64_fixed_mul q v t t n).2.length = 2*n ∧
      big (asif_m64_fixed_mul q v t t n).1 = big t * big t / one n := by
  obtain ⟨h, -⟩ := square_le (one_pos n) small
  exact fixed_mul_spec hq hv ht ht (mul_small hn (by omega) (by omega))

theorem cos_rest_spec {t : List W64} (hn : 0 < n) (hr : r.length = n) (ht : t.length = n)
    (small : big t * big t ≤ 10 * (one n * one n)) :
    (asif_m64_cos_rest r t n).length = n ∧ big (asif_m64_cos_rest r t n) = cosNat n (big t) := by
  unfold asif_m64_cos_rest
  dsimp only
  obtain ⟨l1, l1', e1⟩ := square_spec hn ht (limbs_length n) (limbs_length (2*n)) small
  obtain ⟨-, hq⟩ := square_le (one_pos n) small
  rw [← e1] at hq
  obtain ⟨l2, e2⟩ := tail_spec 2 hn (limbs_length n) l1 (by omega) hq
  have hw := tailNat_le (one n) (big (asif_m64_fixed_mul (limbs n) (limbs (2*n)) t t n).1) 2
    (12*n) 0
  rw [← e2] at hw
  obtain ⟨l3, -, e3⟩ := fixed_mul_spec hr l1' l1 l2 (mul_small hn hq (by omega))
  obtain ⟨l4, e4, -⟩ := div_limb_spec 2#64 (by decide) l3
  refine ⟨l4, ?_⟩
  rw [e4, e3, e2, e1]
  rfl

theorem sin_rest_spec {t : List W64} (hn : 0 < n) (hr : r.length = n) (ht : t.length = n)
    (small : big t * big t ≤ 10 * (one n * one n)) :
    (asif_m64_sin_rest r t n).length = n ∧ big (asif_m64_sin_rest r t n) = sinNat n (big t) := by
  unfold asif_m64_sin_rest
  dsimp only
  obtain ⟨l1, l1', e1⟩ := square_spec hn ht (limbs_length n) (limbs_length (2*n)) small
  obtain ⟨h4, hq⟩ := square_le (one_pos n) small
  rw [← e1] at hq
  obtain ⟨l2, e2⟩ := tail_spec 3 hn (limbs_length n) l1 (by omega) hq
  have hw := tailNat_le (one n) (big (asif_m64_fixed_mul (limbs n) (limbs (2*n)) t t n).1) 3
    (12*n) 0
  rw [← e2] at hw
  obtain ⟨l3, l3', e3⟩ := fixed_mul_spec (limbs_length n) l1' ht l1
    (mul_small hn (by omega) hq)
  obtain ⟨l4, e4, -⟩ := div_limb_spec 6#64 (by decide) l3
  have hc : big (asif_m64_div_limb (asif_m64_fixed_mul (limbs n)
      (asif_m64_fixed_mul (limbs n) (limbs (2*n)) t t n).2 t
      (asif_m64_fixed_mul (limbs n) (limbs (2*n)) t t n).1 n).1 n 6#64).2 ≤ 10 * one n := by
    rw [e4, e3, show (6#64).toNat = 6 from rfl]
    have : big t * big (asif_m64_fixed_mul (limbs n) (limbs (2*n)) t t n).1 / one n ≤
        40 * one n := by
      refine Nat.div_le_of_le_mul ?_
      refine Nat.le_trans (Nat.mul_le_mul h4 hq) (Nat.le_of_eq ?_)
      rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm (one n)]
    omega
  obtain ⟨l5, -, e5⟩ := fixed_mul_spec hr l3' l4 l2 (mul_small hn hc (by omega))
  refine ⟨l5, ?_⟩
  rw [e5, e4, e3, e2, e1]
  rfl

theorem cosNat_le {t : Nat} (small : t*t ≤ 10*(one n * one n)) : cosNat n t ≤ 5 * one n := by
  obtain ⟨-, hq⟩ := square_le (one_pos n) small
  have : t*t/one n * tailNat (one n) (t*t/one n) 2 (12*n) 0 / one n ≤ t*t/one n :=
    Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (one n)]
      exact Nat.mul_le_mul_left _ (tailNat_le _ _ _ _ _))
  unfold cosNat
  dsimp only
  omega

theorem sinNat_le {t : Nat} (small : t*t ≤ 10*(one n * one n)) : sinNat n t ≤ 7 * one n := by
  obtain ⟨h4, hq⟩ := square_le (one_pos n) small
  have a : t*(t*t/one n)/one n ≤ 40 * one n := by
    refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul h4 hq) (Nat.le_of_eq ?_))
    rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm (one n)]
  have : t*(t*t/one n)/one n/6 * tailNat (one n) (t*t/one n) 3 (12*n) 0 / one n ≤
      t*(t*t/one n)/one n/6 :=
    Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (one n)]
      exact Nat.mul_le_mul_left _ (tailNat_le _ _ _ _ _))
  unfold sinNat
  dsimp only
  omega

/-! The comparisons -/

/-- The comparison of `cos t` or `sin t` with `y`. -/
def angleNat (cosine : Bool) (n t y : Nat) : W :=
  cond cosine (sideNat (one n) (cosNat n t + y)) (sideNat t (sinNat n t + y))

theorem scaled_le (c : W64) (s : Nat) (h : c.toNat < 2^62) :
    c.toNat * one n / 2^s ≤ 2^62 * one n :=
  Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_right _ (by omega))

theorem angle_side_eq (cosine : W) (t : List W64) (ym : W64) (yk : W) (n : Nat) :
    asif_m64_angle_side cosine t ym yk n = cond (cosine != 0#32)
      (asif_m64_order (asif_m64_whole (limbs n) 1#64 n) (asif_m64_add
        (asif_m64_cos_rest (limbs n) t n) (asif_m64_dyadic (limbs n) ym yk n) n).2 n)
      (asif_m64_order (asif_m64_copy (limbs n) t n) (asif_m64_add
        (asif_m64_sin_rest (limbs n) t n) (asif_m64_dyadic (limbs n) ym yk n) n).2 n) := by
  unfold asif_m64_angle_side
  cases cosine != 0#32 <;> rfl

theorem angle_side_spec {t : List W64} (cosine : W) (ym : W64) (yk : W) (hn : 0 < n)
    (ht : t.length = n) (hy : ym.toNat < 2^62) (small : big t * big t ≤ 10 * (one n * one n)) :
    asif_m64_angle_side cosine t ym yk n =
      angleNat (cosine != 0#32) n (big t) (ym.toNat * one n / 2^yk.toNat) := by
  have top := one_top hn
  have := one_pos n
  have hy := scaled_le (n := n) ym yk.toNat hy
  obtain ⟨ly, ey⟩ := dyadic_spec ym yk hn (limbs_length n)
  rw [angle_side_eq]
  unfold angleNat
  cases cosine != 0#32
  · rw [Bool.cond_false, Bool.cond_false, copy_eq (limbs_length n) ht]
    obtain ⟨l, e⟩ := sin_rest_spec hn (limbs_length n) ht small
    have le := sinNat_le small
    obtain ⟨l2, e2⟩ := add_exact l ly (by rw [e, ey, top]; omega)
    rw [order_spec ht l2, e2, e, ey]
  · rw [Bool.cond_true, Bool.cond_true]
    obtain ⟨l1, e1⟩ := whole_spec 1#64 hn (limbs_length n)
    obtain ⟨l, e⟩ := cos_rest_spec hn (limbs_length n) ht small
    have le := cosNat_le small
    obtain ⟨l2, e2⟩ := add_exact l ly (by rw [e, ey, top]; omega)
    rw [order_spec l1 l2, e2, e, ey, e1, show (1#64).toNat = 1 from rfl, Nat.one_mul]

theorem sinpi_side_spec (cosine : W) (m : W64) (s : W) (ym : W64) (yk : W) (hn : 0 < n)
    (hm : m.toNat < 2^62) (hy : ym.toNat < 2^62)
    (small : (piNat n * m.toNat / 2^s.toNat) * (piNat n * m.toNat / 2^s.toNat) ≤
      10 * (one n * one n)) :
    asif_m64_sinpi_side cosine m s ym yk n = angleNat (cosine != 0#32) n
      (piNat n * m.toNat / 2^s.toNat) (ym.toNat * one n / 2^yk.toNat) := by
  have top := one_top hn
  have p := piNat_le n
  have := one_pos n
  obtain ⟨l1, e1⟩ := pi_spec hn (limbs_length n)
  obtain ⟨l2, e2⟩ := mul_limb_exact m l1 (by
    rw [e1, top]
    calc piNat n * m.toNat ≤ (4 * one n) * (2^62 - 1) := Nat.mul_le_mul p (by omega)
      _ < 2^64 * one n := by omega)
  obtain ⟨l3, e3⟩ := shr_spec s l2
  rw [e2, e1] at e3
  unfold asif_m64_sinpi_side
  dsimp only
  rw [angle_side_spec cosine ym yk hn l3 hy (by rw [e3]; exact small), e3]

/-! The reduction by quarter turns -/

/-- The number of limbs that `asif_m64_quarter` adds. -/
def guardLimbs (up : W) : Nat := up.toNat/64 + 1

/-- The remainder comes from a division of integers without error. -/
theorem quarter_spec {t : List W64} (m : W64) (up down : W) (hn : 0 < n) (ht : t.length = n)
    (start : m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat <
      piNat (n + guardLimbs up) / 2) :
    ∃ q r, m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat * 2^up.toNat =
        q * (piNat (n + guardLimbs up) / 2) + r ∧ r < piNat (n + guardLimbs up) / 2 ∧
      (asif_m64_quarter t m up down n).1.toNat = q % 4 ∧
      (asif_m64_quarter t m up down n).2.length = n ∧
      big (asif_m64_quarter t m up down n).2 = r / 2^(64 * guardLimbs up) := by
  unfold asif_m64_quarter
  dsimp only
  rw [show (udiv up 64#32).toNat + 1 = guardLimbs up by rw [udiv, BitVec.toNat_udiv]; rfl]
  generalize hl : n + guardLimbs up = l at start ⊢
  have hl0 : 0 < l := by omega
  have top := one_top hl0
  have := one_pos l
  obtain ⟨lp, ep⟩ := pi_spec hl0 (limbs_length l)
  obtain ⟨lh, eh⟩ := shr_spec 1#32 lp
  rw [ep, show (1#32).toNat = 1 from rfl, Nat.pow_one] at eh
  have hp := piNat_le l
  obtain ⟨lr, er⟩ := dyadic_spec m (down + 53#32) hl0 (limbs_length l)
  rw [← er] at start ⊢
  generalize asif_m64_dyadic (limbs l) m (down + 53#32) l = r0 at lr start ⊢
  generalize asif_m64_shr (asif_m64_pi (limbs l) l) l 1#32 = h at lh eh ⊢
  rw [← eh] at start ⊢
  have hh : big h ≤ 2 * one l := by omega
  have key := loop_ind (n := up.toNat) (s := (limbs l, r0, 0#32)) (f := fun k (d, r, q) =>
      let i : Nat := k
      let d := (asif_m64_copy d r l)
      let (_, r) := (asif_m64_add r d l)
      let d := (asif_m64_copy d r l)
      let (r1, d) := (asif_m64_sub d h l)
      let less : W64 := r1
      let q := (2#32 * q)
      let (r, q) :=
        cond (less == 0#64)
          (let r := (asif_m64_copy r d l)
          let q := (q + 1#32)
          (r, q))
          ((r, q))
      (d, r, q))
    (fun k (s : List W64 × List W64 × W) => s.1.length = l ∧ s.2.1.length = l ∧
      ∃ q, big r0 * 2^k = q * big h + big s.2.1 ∧ big s.2.1 < big h ∧ s.2.2.toNat = q % 2^32)
    ⟨limbs_length l, lr, 0, by simp, start, by simp⟩ ?_
  · obtain ⟨-, lr', q, e, lt, eq⟩ := key
    refine ⟨q, _, e, lt, ?_, ?_⟩
    · have : ∀ x : W, (x &&& 3#32).toNat = x.toNat % 4 := by
        intro x
        rw [BitVec.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 2
      rw [this, eq]
      omega
    · refine ⟨(part_spec (guardLimbs up) ht).1, ?_⟩
      rw [(part_spec (guardLimbs up) ht).2, Nat.mod_eq_of_lt]
      refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, show 64*guardLimbs up + 64*n = 64*l by omega]
      refine Nat.lt_trans lt ?_
      rw [top]
      omega
  · rintro k hk ⟨d, r, q⟩ ⟨ld, lr, c, e, lt, eq⟩
    dsimp only at ld lr e lt eq ⊢
    rw [copy_eq ld lr]
    obtain ⟨l1, e1⟩ := add_exact lr lr (by rw [top]; omega)
    generalize (asif_m64_add r r l).2 = r' at l1 e1 ⊢
    rw [copy_eq lr l1]
    obtain ⟨l2, -, -⟩ := sub_spec l1 lh
    rw [sub_borrow l1 lh]
    have dbl : big r0 * 2^(k+1) = 2*c*big h + 2*big r := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, e, Nat.add_mul, Nat.mul_comm 2 c, Nat.mul_right_comm,
        Nat.mul_comm (big r)]
    by_cases s : big r' < big h
    · rw [ite_eq_left s]
      simp only [show (1#64 == 0#64) = false from rfl, Bool.cond_false]
      refine ⟨l2, l1, 2*c, by rw [dbl, e1]; omega, s, ?_⟩
      rw [BitVec.toNat_mul, eq, show (2#32).toNat = 2 from rfl]
      omega
    · have e2 := sub_exact l1 lh (by omega)
      rw [ite_eq_right s]
      simp only [show (0#64 == 0#64) = true from rfl, Bool.cond_true]
      rw [copy_eq l1 l2]
      refine ⟨l2, l2, 2*c+1, by rw [dbl, e2, e1, Nat.add_mul (2*c)]; omega, by omega, ?_⟩
      rw [BitVec.toNat_add, BitVec.toNat_mul, eq, show (2#32).toNat = 2 from rfl,
        show (1#32).toNat = 1 from rfl]
      omega

theorem other_spec (q cosine : W) :
    (((q &&& 1#32) ^^^ (bit (cosine != 0#32))) != 0#32) =
      ((q.toNat % 4 % 2 == 1) != (cosine != 0#32)) := by
  have a : (q &&& 1#32).toNat = q.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  have b : q.toNat % 4 % 2 = q.toNat % 2 := by omega
  rw [b]
  rcases (by omega : q.toNat % 2 = 0 ∨ q.toNat % 2 = 1) with h | h
  · have : q &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [a, h]; rfl)
    rw [this, h]
    cases cosine != 0#32 <;> rfl
  · have : q &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [a, h]; rfl)
    rw [this, h]
    cases cosine != 0#32 <;> rfl

theorem trig_side_spec (cosine : W) (m : W64) (up down : W) (ym : W64) (yk : W) (hn : 0 < n)
    (hy : ym.toNat < 2^62)
    (start : m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat <
      piNat (n + guardLimbs up) / 2)
    (small : (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) *
      (piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up)) ≤ 10 * (one n * one n)) :
    ∃ q r, m.toNat * one (n + guardLimbs up) / 2^(down + 53#32).toNat * 2^up.toNat =
        q * (piNat (n + guardLimbs up) / 2) + r ∧ r < piNat (n + guardLimbs up) / 2 ∧
      asif_m64_trig_side cosine m up down ym yk n =
        angleNat ((q % 2 == 1) != (cosine != 0#32)) n (r / 2^(64 * guardLimbs up))
          (ym.toNat * one n / 2^yk.toNat) := by
  obtain ⟨q, r, e, lt, hq, lt', et⟩ :=
    quarter_spec (t := limbs n) m up down hn (limbs_length n) start
  refine ⟨q, r, e, lt, ?_⟩
  unfold asif_m64_trig_side
  dsimp only
  have le : r / 2^(64 * guardLimbs up) ≤ piNat (n + guardLimbs up) / 2 / 2^(64 * guardLimbs up) :=
    Nat.div_le_div_right (by omega)
  rw [angle_side_spec _ ym yk hn lt' hy (by
    rw [et]; exact Nat.le_trans (Nat.mul_le_mul le le) small), other_spec, et, hq,
    show q % 4 % 4 % 2 = q % 2 by omega]

/-! The comparison of a quotient with a tangent -/

/-- `b + a (y - sin y)` against `b (1 - cos y) + a y`, or `b + a y` against
`b (1 - cos y) + a (y - sin y)`. -/
def atan2Nat (left : Bool) (n b kb a ka y : Nat) : W :=
  cond left
    (sideNat (b * one n / 2^kb + y * a / 2^ka) (cosNat n y * b / 2^kb + sinNat n y * a / 2^ka))
    (sideNat (b * one n / 2^kb + sinNat n y * a / 2^ka) (cosNat n y * b / 2^kb + y * a / 2^ka))

theorem atan2_side_eq (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64) (yk : W) (n : Nat)
    (t s c o : List W64) (ht : asif_m64_dyadic (limbs n) ym yk n = t)
    (hs : asif_m64_shr (asif_m64_mul_limb (asif_m64_sin_rest (limbs n) t n) n a).2 n ka = s)
    (hc : asif_m64_shr (asif_m64_mul_limb (asif_m64_cos_rest (limbs n) t n) n b).2 n kb = c)
    (ho : asif_m64_dyadic (limbs n) b kb n = o) :
    asif_m64_atan2_side b kb a ka left ym yk n =
      let t := asif_m64_shr (asif_m64_mul_limb t n a).2 n ka
      cond (left != 0#32)
        (asif_m64_order (asif_m64_add o t n).2 (asif_m64_add c s n).2 n)
        (asif_m64_order (asif_m64_add o s n).2 (asif_m64_add c t n).2 n) := by
  subst ht hs hc ho
  unfold asif_m64_atan2_side
  cases left != 0#32 <;> rfl

theorem atan2_side_spec (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64) (yk : W) (hn : 0 < n)
    (hb : b.toNat < 2^53) (ha : a.toNat < 2^53)
    (small : (ym.toNat * one n / 2^yk.toNat) * (ym.toNat * one n / 2^yk.toNat) ≤
      10 * (one n * one n)) :
    asif_m64_atan2_side b kb a ka left ym yk n = atan2Nat (left != 0#32) n b.toNat kb.toNat a.toNat
      ka.toNat (ym.toNat * one n / 2^yk.toNat) := by
  have top := one_top hn
  have := one_pos n
  obtain ⟨lt, et⟩ := dyadic_spec ym yk hn (limbs_length n)
  rw [← et] at small ⊢
  rw [atan2_side_eq b kb a ka left ym yk n _ _ _ _ rfl rfl rfl rfl]
  unfold atan2Nat
  dsimp only
  generalize asif_m64_dyadic (limbs n) ym yk n = t at lt et small ⊢
  obtain ⟨h4, -⟩ := square_le (one_pos n) small
  have hs := sinNat_le small
  have hc := cosNat_le small
  -- Every product stays below `2^57`.
  have bound {x : Nat} (c : W64) (hx : x ≤ 7 * one n) (hc : c.toNat < 2^53) :
      x * c.toNat ≤ 2^56 * one n := by
    calc x * c.toNat ≤ (7 * one n) * 2^53 := Nat.mul_le_mul hx (by omega)
      _ ≤ 2^56 * one n := by omega
  obtain ⟨ls, es⟩ := sin_rest_spec hn (limbs_length n) lt small
  obtain ⟨lc, ec⟩ := cos_rest_spec hn (limbs_length n) lt small
  obtain ⟨lo, eo⟩ := dyadic_spec b kb hn (limbs_length n)
  have bs := bound a hs ha
  have bc := bound b (by omega : cosNat n (big t) ≤ 7 * one n) hb
  have bt := bound a (by omega : big t ≤ 7 * one n) ha
  have bo := bound b (by omega : one n ≤ 7 * one n) hb
  rw [Nat.mul_comm] at bo
  obtain ⟨lc1, ec1⟩ := mul_limb_exact b lc (by rw [ec, top]; omega)
  obtain ⟨lc2, ec2⟩ := shr_spec kb lc1
  obtain ⟨lt1, et1⟩ := mul_limb_exact a lt (by rw [top]; omega)
  obtain ⟨lt2, et2⟩ := shr_spec ka lt1
  obtain ⟨ls1, es1⟩ := mul_limb_exact a ls (by rw [es, top]; omega)
  obtain ⟨ls2, es2⟩ := shr_spec ka ls1
  rw [ec1, ec] at ec2
  rw [et1] at et2
  rw [es1, es] at es2
  have ds := Nat.div_le_self (sinNat n (big t) * a.toNat) (2^ka.toNat)
  have dc := Nat.div_le_self (cosNat n (big t) * b.toNat) (2^kb.toNat)
  have dt := Nat.div_le_self (big t * a.toNat) (2^ka.toNat)
  have d1 := Nat.div_le_self (b.toNat * one n) (2^kb.toNat)
  cases left != 0#32
  · rw [Bool.cond_false, Bool.cond_false]
    obtain ⟨m1, f1⟩ := add_exact lo ls2 (by rw [eo, es2, top]; omega)
    obtain ⟨m2, f2⟩ := add_exact lc2 lt2 (by rw [ec2, et2, top]; omega)
    rw [order_spec m1 m2, f1, f2, eo, es2, ec2, et2]
  · rw [Bool.cond_true, Bool.cond_true]
    obtain ⟨m1, f1⟩ := add_exact lo lt2 (by rw [eo, et2, top]; omega)
    obtain ⟨m2, f2⟩ := add_exact lc2 ls2 (by rw [ec2, es2, top]; omega)
    rw [order_spec m1 m2, f1, f2, eo, es2, ec2, et2]

/-! Doubling the number of limbs -/

/-- `for (n = start;; n = 2*n) { side = f(n); if (side != 0) return side & 1; }` -/
def doubling (f : Nat → W) (fuel start : Nat) : Option W :=
  searchM (fun (n : Nat) => cond (f n != 0#32) (some (some (f n &&& 1#32))) (some none))
    (fun (n : Nat) => 2 * n) fuel start

/-- A result comes from some number of limbs that tells. -/
theorem doubling_sound {f : Nat → W} {fuel start : Nat} {r : W}
    (h : doubling f fuel start = some r) : ∃ n, start ≤ n ∧ f n ≠ 0#32 ∧ r = f n &&& 1#32 := by
  induction fuel generalizing start with
  | zero => cases h
  | succ fuel ih =>
    unfold doubling searchM at h
    cases e : f start != 0#32
    · simp only [e, Bool.cond_false] at h
      obtain ⟨n, a, b⟩ := ih h
      exact ⟨n, by omega, b⟩
    · simp only [e, Bool.cond_true] at h
      exact ⟨start, Nat.le_refl _, by simpa using e, by simpa using h.symm⟩

/-- If all large numbers of limbs tell, then the loop ends. -/
theorem doubling_ends {f : Nat → W} {start : Nat} (hs : 0 < start)
    (h : ∃ m, ∀ n, m ≤ n → f n ≠ 0#32) :
    ∃ enough, ∀ fuel, enough ≤ fuel → ∃ r, doubling f fuel start = some r := by
  obtain ⟨m, h⟩ := h
  suffices ∀ k start, m ≤ start + k → 0 < start → ∃ r, doubling f (k+1) start = some r by
    obtain ⟨r, e⟩ := this m start (by omega) hs
    exact ⟨m+1, fun fuel le => ⟨r, searchM_mono e le⟩⟩
  intro k
  induction k with
  | zero =>
    intro start le _
    have e : (f start != 0#32) = true := by simpa using h start le
    exact ⟨f start &&& 1#32, by simp [doubling, searchM, e]⟩
  | succ k ih =>
    intro start le hs
    cases e : f start != 0#32
    · obtain ⟨r, h⟩ := ih (2*start) (by omega) (by omega)
      refine ⟨r, ?_⟩
      rw [doubling, searchM]
      simp only [e, Bool.cond_false]
      exact h
    · exact ⟨f start &&& 1#32, by simp [doubling, searchM, e]⟩

theorem start_eq (yk : W) : (udiv yk 64#32).toNat + 5 = yk.toNat/64 + 5 := by
  rw [udiv, BitVec.toNat_udiv]
  rfl

theorem sinpi_above_eq (fuel : Nat) (cosine : W) (m : W64) (s : W) (ym : W64) (yk : W) :
    asif_m64_sinpi_above fuel cosine m s ym yk =
      doubling (asif_m64_sinpi_side cosine m s ym yk) fuel (yk.toNat/64 + 5) := by
  rw [← start_eq]; rfl

theorem trig_above_eq (fuel : Nat) (cosine : W) (m : W64) (up down : W) (ym : W64) (yk : W) :
    asif_m64_trig_above fuel cosine m up down ym yk =
      doubling (asif_m64_trig_side cosine m up down ym yk) fuel (yk.toNat/64 + 5) := by
  rw [← start_eq]; rfl

theorem atan2_above_eq (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64) (yk : W) :
    asif_m64_atan2_above fuel b kb a ka left ym yk =
      doubling (asif_m64_atan2_side b kb a ka left ym yk) fuel (yk.toNat/64 + 5) := by
  rw [← start_eq]; rfl

end AsIf.Math64.TrigSide
