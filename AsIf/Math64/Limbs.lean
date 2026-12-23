import AsIf.Math64.Source.Limbs

/-!
The limb arithmetic of `kernels/math64/limbs.h` is arithmetic of natural numbers. Every theorem
holds for any number of limbs. A function that changes the first `n` limbs of a longer array keeps
the others, which the theorems with the ending `_on` say.
-/

namespace AsIf.Math64

variable {n : Nat} {r a b : List W64}

/-! Loops and lists -/

/-- What holds at the start and survives each step holds at the end. -/
theorem loop_ind {σ : Type} {f : Nat → σ → σ} {s : σ} (P : Nat → σ → Prop) (start : P 0 s)
    (step : ∀ k < n, ∀ t, P k t → P (k+1) (f k t)) : P n (loop f n s) := by
  have : ∀ k ≤ n, P k (loop f k s) := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih => exact fun h => step k (by omega) _ (ih (by omega))
  exact this n (Nat.le_refl n)

theorem default_limb : (default : W64) = 0#64 := rfl

theorem nth_eq {k : Nat} (l : List W64) (h : k < l.length) : nth l k = l[k] := by
  simp [nth, List.getD_eq_getElem?_getD, h]

theorem nth_over {k : Nat} (l : List W64) (h : l.length ≤ k) : nth l k = 0#64 := by
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, default_limb]

theorem nth_mid (p t : List W64) (x : W64) : nth (p ++ x :: t) p.length = x := by simp [nth]

theorem setNth_mid (p t : List W64) (x y : W64) :
    setNth (p ++ x :: t) p.length y = (p ++ [y]) ++ t := by simp [setNth]

theorem drop_next {k : Nat} (l : List W64) (h : k < l.length) :
    l.drop k = nth l k :: l.drop (k+1) := by
  rw [List.drop_eq_getElem_cons h, nth_eq l h]

theorem take_next {k : Nat} (l : List W64) (h : k < l.length) :
    l.take (k+1) = l.take k ++ [nth l k] := by
  rw [List.take_succ_eq_append_getElem h, nth_eq l h]

/-! The number in an array -/

@[simp] theorem big_nil : big [] = 0 := rfl
@[simp] theorem big_cons (x : W64) (l : List W64) : big (x :: l) = x.toNat + 2^64 * big l := rfl
theorem big_one (x : W64) : big [x] = x.toNat := by simp

theorem big_append (l t : List W64) : big (l ++ t) = big l + 2^(64*l.length) * big t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, big_cons, ih, List.length_cons]
    rw [show 64*(l.length+1) = 64 + 64*l.length by omega, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

theorem big_lt (l : List W64) : big l < 2^(64*l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := x.isLt
    rw [big_cons, List.length_cons, show 64*(l.length+1) = 64 + 64*l.length by omega, Nat.pow_add]
    omega

theorem big_take_next {k : Nat} (l : List W64) (h : k < l.length) :
    big (l.take (k+1)) = big (l.take k) + 2^(64*k) * (nth l k).toNat := by
  rw [take_next l h, big_append, big_one, List.length_take, Nat.min_eq_left (by omega)]

theorem big_drop {k : Nat} (l : List W64) (h : k ≤ l.length) :
    big l = big (l.take k) + 2^(64*k) * big (l.drop k) := by
  conv => lhs; rw [← List.take_append_drop k l, big_append]
  rw [List.length_take, Nat.min_eq_left h]

@[simp] theorem ofBig_length (n v : Nat) : (ofBig n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [ofBig, ih]

/-- The array of `n` limbs holds a number modulo `2^(64*n)`. -/
theorem big_ofBig (n v : Nat) : big (ofBig n v) = v % 2^(64*n) := by
  induction n generalizing v with
  | zero => simp [ofBig, Nat.mod_one]
  | succ n ih =>
    rw [ofBig, big_cons, ih, BitVec.toNat_ofNat, show 64*(n+1) = 64 + 64*n by omega, Nat.pow_add,
      Nat.mod_mul]

theorem ofBig_big (l : List W64) : ofBig l.length (big l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := x.isLt
    rw [List.length_cons, ofBig, big_cons, show (x.toNat + 2^64*big l) / 2^64 = big l by omega, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

/-- Two arrays of one length are equal if they hold the same number. -/
theorem big_inj (h : a.length = b.length) (e : big a = big b) : a = b := by
  rw [← ofBig_big a, ← ofBig_big b, h, e]

/-- The bits of the number are the bits of the limbs. -/
theorem testBit_big (l : List W64) (i : Nat) :
    (big l).testBit i = (nth l (i/64)).getLsbD (i%64) := by
  induction l generalizing i with
  | nil => simp [nth, default_limb]
  | cons x l ih =>
    have := x.isLt
    rw [big_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ this]
    split
    · next h => simp [nth, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, BitVec.getLsbD]
    · next h =>
      rw [ih, show i/64 = (i-64)/64 + 1 by omega, show i%64 = (i-64)%64 by omega]
      simp [nth]

/-! Products of limbs -/

theorem low_high (t : W128) :
    (t.setWidth 64).toNat + 2^64 * ((t >>> 64).setWidth 64).toNat = t.toNat := by
  have := t.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem mul_add_toNat (x c y : W64) :
    (x.setWidth 128 * c.setWidth 128 + y.setWidth 128).toNat = x.toNat*c.toNat + y.toNat := by
  have hx := x.isLt
  have hc := c.isLt
  have hy := y.isLt
  have : x.toNat*c.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := c.toNat) (by omega),
    Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.mod_eq_of_lt (a := x.toNat*c.toNat) (by omega)]
  omega

theorem mul_add_add_toNat (x c y z : W64) :
    (x.setWidth 128 * c.setWidth 128 + y.setWidth 128 + z.setWidth 128).toNat =
      x.toNat*c.toNat + y.toNat + z.toNat := by
  have hx := x.isLt
  have hc := c.isLt
  have hy := y.isLt
  have hz := z.isLt
  have : x.toNat*c.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toNat_add, mul_add_toNat, BitVec.toNat_setWidth]
  omega

/-! The functions -/

/-- Fresh memory holds zero. -/
@[simp] theorem big_limbs (n : Nat) : big (limbs n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show limbs (n+1) = 0#64 :: limbs n from rfl, big_cons, ih]
    rfl

@[simp] theorem limbs_length (n : Nat) : (limbs n).length = n := by simp [limbs]

theorem copy_on (hr : n ≤ r.length) (ha : n ≤ a.length) :
    asif_m64_copy r a n = a.take n ++ r.drop n := by
  unfold asif_m64_copy
  refine loop_ind (fun k s => s = a.take k ++ r.drop k) (by simp) ?_
  rintro k hk _ rfl
  have e : (a.take k).length = k := by simp; omega
  conv => lhs; dsimp only; rw [drop_next r (by omega)]
  rw [take_next a (by omega)]
  conv => lhs; arg 2; rw [← e]
  rw [setNth_mid]

/-- `r = a`. -/
theorem copy_eq (hr : r.length = n) (ha : a.length = n) : asif_m64_copy r a n = a := by
  rw [copy_on (by omega) (by omega), List.drop_eq_nil_of_le (by omega),
    List.take_of_length_le (by omega), List.append_nil]

theorem mul_limb_on (c : W64) (hr : n ≤ r.length) :
    ∃ p, (asif_m64_mul_limb r n c).2 = p ++ r.drop n ∧ p.length = n ∧
      big p + 2^(64*n) * (asif_m64_mul_limb r n c).1.toNat = big (r.take n) * c.toNat := by
  unfold asif_m64_mul_limb
  refine loop_ind (fun k (s : List W64 × W64) => ∃ p, s.1 = p ++ r.drop k ∧ p.length = k ∧
    big p + 2^(64*k) * s.2.toNat = big (r.take k) * c.toNat) ⟨[], by simp⟩ ?_
  rintro k hk ⟨_, carry⟩ ⟨p, rfl, rfl, e⟩
  dsimp only at e ⊢
  rw [drop_next r (by omega), nth_mid, setNth_mid]
  refine ⟨_, rfl, by simp, ?_⟩
  have m := mul_add_toNat (nth r p.length) c carry
  rw [← low_high] at m
  rw [big_append, big_one, big_take_next r (by omega), Nat.mul_add 64, Nat.pow_add]
  grind

/-- `r * c` in `n` limbs and a carry. -/
theorem mul_limb_spec (c : W64) (hr : r.length = n) :
    (asif_m64_mul_limb r n c).2.length = n ∧
      big (asif_m64_mul_limb r n c).2 + 2^(64*n) * (asif_m64_mul_limb r n c).1.toNat =
        big r * c.toNat := by
  obtain ⟨p, e, l, h⟩ := mul_limb_on (n := n) c (by omega : n ≤ r.length)
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at e
  rw [List.take_of_length_le (by omega)] at h
  rw [e]
  exact ⟨l, h⟩

theorem div_limb_on (d : W64) (hd : 0 < d.toNat) (hr : n ≤ r.length) :
    ∃ q, (asif_m64_div_limb r n d).2 = q ++ r.drop n ∧ q.length = n ∧
      big (r.take n) = big q * d.toNat + (asif_m64_div_limb r n d).1.toNat ∧
      (asif_m64_div_limb r n d).1.toNat < d.toNat := by
  unfold asif_m64_div_limb
  have key := loop_ind (n := n) (s := (r, 0#64)) (f := fun k (r, rest) =>
      let i : Nat := k
      let t : W128 :=
        ((BitVec.setWidth 128 rest) <<< 64) ||| (BitVec.setWidth 128 (nth r ((n - 1) - i)))
      let r := setNth r ((n - 1) - i) (BitVec.setWidth 64 (udiv t (BitVec.setWidth 128 d)))
      let rest := (BitVec.setWidth 64 (urem t (BitVec.setWidth 128 d)))
      (r, rest)) (fun k (s : List W64 × W64) => ∃ q, s.1 = r.take (n-k) ++ (q ++ r.drop n) ∧
    q.length = k ∧ big ((r.take n).drop (n-k)) = big q * d.toNat + s.2.toNat ∧
    s.2.toNat < d.toNat) ⟨[], by simp [hd]⟩ ?_
  · obtain ⟨q, e, l, h, lt⟩ := key
    rw [Nat.sub_self] at e h
    exact ⟨q, by simpa using e, l, by simpa using h, lt⟩
  · rintro k hk ⟨_, rest⟩ ⟨q, rfl, l, e, lt⟩
    dsimp only at e lt ⊢
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n-k-1, by omega⟩
    have hm' : n - (k+1) = m := by omega
    have hm'' : n - 1 - k = m := by omega
    rw [hm] at e ⊢
    rw [hm', hm'']
    have lm : (r.take m).length = m := by simp; omega
    have at_m := nth_mid (r.take m) (q ++ r.drop n) (nth r m)
    have set_m := setNth_mid (r.take m) (q ++ r.drop n) (nth r m)
    rw [lm] at at_m set_m
    rw [take_next r (by omega), List.append_assoc, List.singleton_append, at_m, set_m]
    generalize ht : (rest.setWidth 128 <<< 64 ||| (nth r m).setWidth 128 : W128) = t
    have hx := (nth r m).isLt
    have hc := rest.isLt
    have hdl := d.isLt
    have tv : t.toNat = 2^64 * rest.toNat + (nth r m).toNat := by
      rw [← ht, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := rest.toNat) (by omega),
        Nat.mod_eq_of_lt (a := (nth r m).toNat) (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
    have dv : (d.setWidth 128).toNat = d.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have ql : t.toNat / d.toNat < 2^64 := by
      rw [Nat.div_lt_iff_lt_mul hd, tv]
      have := Nat.mul_le_mul_left (2^64) (Nat.succ_le_of_lt lt)
      omega
    have rl := Nat.mod_lt t.toNat hd
    have qv : (BitVec.setWidth 64 (udiv t (d.setWidth 128))).toNat = t.toNat / d.toNat := by
      rw [udiv, BitVec.toNat_setWidth, BitVec.toNat_udiv, dv, Nat.mod_eq_of_lt ql]
    have rv : (BitVec.setWidth 64 (urem t (d.setWidth 128))).toNat = t.toNat % d.toNat := by
      rw [urem, BitVec.toNat_setWidth, BitVec.toNat_umod, dv, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_ :: q, by rw [List.append_assoc]; rfl, by simp [l], ?_, by rw [rv]; exact rl⟩
    have at_n : nth (r.take n) m = nth r m := by
      simp only [nth, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega)]
    rw [drop_next (r.take n) (by simp; omega), big_cons, e, big_cons, qv, rv, at_n]
    have := Nat.div_add_mod t.toNat d.toNat
    grind

/-- Quotient and remainder by a limb. -/
theorem div_limb_spec (d : W64) (hd : 0 < d.toNat) (hr : r.length = n) :
    (asif_m64_div_limb r n d).2.length = n ∧
      big (asif_m64_div_limb r n d).2 = big r / d.toNat ∧
      (asif_m64_div_limb r n d).1.toNat = big r % d.toNat := by
  obtain ⟨q, e, l, h, lt⟩ := div_limb_on (n := n) d hd (by omega : n ≤ r.length)
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at e
  rw [List.take_of_length_le (by omega)] at h
  rw [e, h]
  refine ⟨l, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

/-- The model of `asif_m64_div_size` is what its C code computes with `asif_m64_div_limb`, for
every size that fits in a limb. -/
theorem divSize_eq_div_limb {d : Nat} (hd : 0 < d) (lt : d < 2^64) (hr : n ≤ r.length) :
    divSize r n d = (asif_m64_div_limb r n (BitVec.ofNat 64 d)).2 := by
  have dv : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  obtain ⟨q, e, l, h, small⟩ := div_limb_on (n := n) (BitVec.ofNat 64 d) (by omega) hr
  rw [dv] at h small
  rw [e, divSize, h, Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt small, Nat.add_zero, ← l,
    ofBig_big]

/-- Division by a size. -/
theorem divSize_spec (d : Nat) (hr : r.length = n) :
    (divSize r n d).length = n ∧ big (divSize r n d) = big r / d := by
  have lt := big_lt r
  have := Nat.div_le_self (big r) d
  rw [divSize, List.drop_eq_nil_of_le (by omega), List.append_nil,
    List.take_of_length_le (by omega), big_ofBig, Nat.mod_eq_of_lt (by rw [← hr]; omega)]
  exact ⟨by simp, rfl⟩

/-- `r + a` in `n` limbs and a carry. -/
theorem add_spec (hr : r.length = n) (ha : a.length = n) :
    (asif_m64_add r a n).2.length = n ∧ (asif_m64_add r a n).1.toNat ≤ 1 ∧
      big (asif_m64_add r a n).2 + 2^(64*n) * (asif_m64_add r a n).1.toNat = big r + big a := by
  have key : ∃ p, (asif_m64_add r a n).2 = p ++ r.drop n ∧ p.length = n ∧
      (asif_m64_add r a n).1.toNat ≤ 1 ∧
      big p + 2^(64*n) * (asif_m64_add r a n).1.toNat = big (r.take n) + big (a.take n) := by
    unfold asif_m64_add
    refine loop_ind (fun k (s : List W64 × W64) => ∃ p, s.1 = p ++ r.drop k ∧ p.length = k ∧
      s.2.toNat ≤ 1 ∧ big p + 2^(64*k) * s.2.toNat = big (r.take k) + big (a.take k))
      ⟨[], by simp⟩ ?_
    rintro k hk ⟨_, carry⟩ ⟨p, rfl, rfl, c, e⟩
    dsimp only at c e ⊢
    rw [drop_next r (by omega), nth_mid, setNth_mid]
    have hx := (nth r p.length).isLt
    have hy := (nth a p.length).isLt
    generalize ht : ((nth r p.length).setWidth 128 + (nth a p.length).setWidth 128 +
      carry.setWidth 128 : W128) = t
    have tv : t.toNat = (nth r p.length).toNat + (nth a p.length).toNat + carry.toNat := by
      rw [← ht]
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    have m := low_high t
    have lo := (t.setWidth 64).isLt
    refine ⟨_, rfl, by simp, by omega, ?_⟩
    rw [big_append, big_one, big_take_next r (by omega), big_take_next a (by omega), Nat.mul_add 64,
      Nat.pow_add]
    grind
  obtain ⟨p, e, l, c, h⟩ := key
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at e
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
  rw [e]
  exact ⟨l, c, h⟩

/-- `r - a` modulo `2^(64*n)`, and whether a borrow is left. -/
theorem sub_spec (hr : r.length = n) (ha : a.length = n) :
    (asif_m64_sub r a n).2.length = n ∧ (asif_m64_sub r a n).1.toNat ≤ 1 ∧
      big (asif_m64_sub r a n).2 + big a = big r + 2^(64*n) * (asif_m64_sub r a n).1.toNat := by
  have key : ∃ p, (asif_m64_sub r a n).2 = p ++ r.drop n ∧ p.length = n ∧
      (asif_m64_sub r a n).1.toNat ≤ 1 ∧
      big p + big (a.take n) = big (r.take n) + 2^(64*n) * (asif_m64_sub r a n).1.toNat := by
    unfold asif_m64_sub
    refine loop_ind (fun k (s : List W64 × W64) => ∃ p, s.1 = p ++ r.drop k ∧ p.length = k ∧
      s.2.toNat ≤ 1 ∧ big p + big (a.take k) = big (r.take k) + 2^(64*k) * s.2.toNat)
      ⟨[], by simp⟩ ?_
    rintro k hk ⟨_, borrow⟩ ⟨p, rfl, rfl, c, e⟩
    dsimp only at c e ⊢
    rw [drop_next r (by omega), nth_mid, setNth_mid]
    have hx := (nth r p.length).isLt
    have hy := (nth a p.length).isLt
    generalize ht : ((nth r p.length).setWidth 128 - (nth a p.length).setWidth 128 -
      borrow.setWidth 128 : W128) = t
    have tv : t.toNat = (2^128 + (nth r p.length).toNat - (nth a p.length).toNat -
        borrow.toNat) % 2^128 := by
      rw [← ht]
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
      omega
    have m := low_high t
    have lo := (t.setWidth 64).isLt
    have hv := ((t >>> 64).setWidth 64).isLt
    have b : ((t >>> 64).setWidth 64 &&& 1#64 : W64).toNat =
        ((t >>> 64).setWidth 64).toNat % 2 := by
      rw [BitVec.toNat_and]
      exact Nat.and_one_is_mod _
    have s : (t.setWidth 64).toNat + (nth a p.length).toNat + borrow.toNat =
        (nth r p.length).toNat + 2^64 * ((t >>> 64).setWidth 64 &&& 1#64 : W64).toNat := by
      rw [b]
      omega
    refine ⟨_, rfl, by simp, by rw [b]; omega, ?_⟩
    rw [big_append, big_one, big_take_next r (by omega), big_take_next a (by omega), Nat.mul_add 64,
      Nat.pow_add]
    grind
  obtain ⟨p, e, l, c, h⟩ := key
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at e
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
  rw [e]
  exact ⟨l, c, h⟩

/-- The borrow says which number is larger. -/
theorem sub_borrow (hr : r.length = n) (ha : a.length = n) :
    (asif_m64_sub r a n).1 = if big r < big a then 1#64 else 0#64 := by
  obtain ⟨l, c, e⟩ := sub_spec hr ha
  have lt := big_lt (asif_m64_sub r a n).2
  have la := big_lt a
  rw [l] at lt
  rw [ha] at la
  apply BitVec.eq_of_toNat_eq
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c with z | z <;> rw [z] at e ⊢ <;> split <;>
    first | rfl | (simp only [Nat.mul_one, Nat.mul_zero] at e; omega)

/-- A difference that is not negative is exact. -/
theorem sub_exact (hr : r.length = n) (ha : a.length = n) (le : big a ≤ big r) :
    big (asif_m64_sub r a n).2 = big r - big a := by
  obtain ⟨-, -, e⟩ := sub_spec hr ha
  rw [sub_borrow hr ha, ite_eq_right (by omega)] at e
  simp at e
  omega

/-- `floor(r / 2^s)`. -/
theorem shr_spec (s : W) (hr : r.length = n) :
    (asif_m64_shr r n s).length = n ∧ big (asif_m64_shr r n s) = big r / 2^s.toNat := by
  have qv : (udiv s 64#32).toNat = s.toNat / 64 := by rw [udiv, BitVec.toNat_udiv]; rfl
  have bv : (urem s 64#32).toNat = s.toNat % 64 := by rw [urem, BitVec.toNat_umod]; rfl
  have key : (asif_m64_shr r n s).length = n ∧ ∀ j < n, ∀ i < 64,
      (nth (asif_m64_shr r n s) j).getLsbD i = (big r).testBit (64*j + i + s.toNat) := by
    unfold asif_m64_shr
    dsimp only
    generalize hq : (udiv s 64#32).toNat = q
    generalize hb : urem s 64#32 = b
    rw [hq] at qv
    rw [hb] at bv
    have key := loop_ind (n := n) (s := r) (f := fun k r =>
      setNth r k (cond (b == 0#32) (cond (Nat.blt (k + q) n) (nth r (k + q)) 0#64)
        ((cond (Nat.blt (k + q) n) (nth r (k + q)) 0#64) >>> b.toNat |||
        (cond (Nat.blt (k + q + 1) n) (nth r (k + q + 1)) 0#64) <<< (64#32 - b).toNat)))
      (fun k t => t.length = n ∧ (∀ j, k ≤ j → nth t j = nth r j) ∧ ∀ j < k, ∀ i < 64,
        (nth t j).getLsbD i = (big r).testBit (64*j + i + s.toNat))
      ⟨hr, fun _ _ => rfl, by omega⟩ ?_
    · exact ⟨key.1, key.2.2⟩
    · rintro k hk t ⟨l, same, done⟩
      have out : ∀ j, (cond (Nat.blt j n) (nth r j) 0#64) = nth r j := by
        intro j
        cases h : Nat.blt j n
        · have : n ≤ j := by
            have : ¬ j < n := fun lt => by rw [Nat.blt_eq.mpr lt] at h; cases h
            omega
          rw [nth_over r (by omega)]
          rfl
        · rfl
      have other : ∀ j x, j ≠ k → nth (setNth t k x) j = nth t j := by
        intro j x h
        simp [nth, setNth, List.getElem?_set_ne (Ne.symm h)]
      have here : ∀ x, nth (setNth t k x) k = x := by
        intro x
        simp [nth, setNth, l, hk]
      refine ⟨by simp [setNth, l], fun j h => ?_, fun j h i hi => ?_⟩
      · rw [other j _ (by omega)]
        exact same j (by omega)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
        · rw [other j _ (by omega)]
          exact done j h i hi
        · rw [here, same _ (by omega), same _ (by omega), out, out, testBit_big]
          by_cases z : b = 0#32
          · have : b.toNat = 0 := by rw [z]; rfl
            simp only [z, beq_self_eq_true, Bool.cond_true]
            rw [show (64*j + i + s.toNat)/64 = j + q by omega,
              show (64*j + i + s.toNat)%64 = i by omega]
          · have : b.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
            have sv : (64#32 - b).toNat = 64 - b.toNat := by
              rw [BitVec.toNat_sub, show (64#32).toNat = 64 from rfl]
              omega
            rw [show (b == 0#32) = false by simp [z], Bool.cond_false, sv, BitVec.getLsbD_or,
              BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
            by_cases c : i + b.toNat < 64
            · rw [show (64*j + i + s.toNat)/64 = j + q by omega,
                show (64*j + i + s.toNat)%64 = b.toNat + i by omega]
              simp [show i < 64 - b.toNat by omega]
            · rw [show (64*j + i + s.toNat)/64 = j + q + 1 by omega,
                show (64*j + i + s.toNat)%64 = i - (64 - b.toNat) by omega,
                BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ b.toNat + i)]
              simp [hi, show ¬ i < 64 - b.toNat by omega]
  refine ⟨key.1, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [Nat.testBit_div_two_pow, testBit_big]
  by_cases h : i/64 < n
  · rw [key.2 _ h _ (by omega), show 64*(i/64) + i%64 + s.toNat = i + s.toNat by omega]
  · rw [nth_over _ (by omega : (asif_m64_shr r n s).length ≤ i/64)]
    have : big r < 2^(i + s.toNat) := Nat.lt_of_lt_of_le (big_lt r)
      (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow this]
    simp

/-- The product of the numbers in the first `n` limbs. -/
theorem mul_on (hr : r.length = 2*n) (ha : n ≤ a.length) (hb : n ≤ b.length) :
    (asif_m64_mul r a b n).length = 2*n ∧
      big (asif_m64_mul r a b n) = big (a.take n) * big (b.take n) := by
  unfold asif_m64_mul
  dsimp only
  have zero : loop (fun k r => setNth r k 0#64) (2*n) r = limbs (2*n) := by
    refine Eq.trans (loop_ind (fun k s => s = limbs k ++ r.drop k) (by simp [limbs]) ?_) ?_
    · rintro k hk _ rfl
      have := setNth_mid (limbs k) (r.drop (k+1)) (nth r k) 0#64
      rw [limbs_length] at this
      rw [drop_next r (by omega), this, limbs, limbs, List.replicate_succ']
    · rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [zero]
  have key := loop_ind (n := n) (s := limbs (2*n)) (f := fun k r =>
      let i : Nat := k
      let carry : W64 := 0#64
      let (r, carry) := loop (fun k (r, carry) =>
          let j : Nat := k
          let t : W128 := (((BitVec.setWidth 128 (nth a i)) * (BitVec.setWidth 128 (nth b j))) +
            (BitVec.setWidth 128 (nth r (i + j)))) + (BitVec.setWidth 128 carry)
          let r := setNth r (i + j) (BitVec.setWidth 64 t)
          let carry := (BitVec.setWidth 64 (t >>> 64))
          (r, carry)
        ) n (r, carry)
      let r := setNth r (i + n) carry
      r) (fun k s => ∃ p, s = p ++ limbs (n-k) ∧ p.length = n+k ∧
        big p = big (a.take k) * big (b.take n))
      ⟨limbs n, by simp [limbs, List.replicate_append_replicate, Nat.two_mul], by simp, by simp⟩ ?_
  · obtain ⟨p, e, l, h⟩ := key
    rw [Nat.sub_self, show limbs 0 = [] from rfl, List.append_nil] at e
    exact ⟨by rw [e]; omega, by rw [e]; exact h⟩
  · rintro k hk _ ⟨p, rfl, l, e⟩
    dsimp only
    have inner := loop_ind (n := n) (s := (p ++ limbs (n-k), 0#64)) (f := fun j (r, carry) =>
          let t : W128 := (((BitVec.setWidth 128 (nth a k)) * (BitVec.setWidth 128 (nth b j))) +
            (BitVec.setWidth 128 (nth r (k + j)))) + (BitVec.setWidth 128 carry)
          let r := setNth r (k + j) (BitVec.setWidth 64 t)
          let carry := (BitVec.setWidth 64 (t >>> 64))
          (r, carry))
        (fun j (s : List W64 × W64) => ∃ m, s.1 = p.take k ++ m ++ (p.drop (k+j) ++ limbs (n-k)) ∧
          m.length = j ∧ big m + 2^(64*j) * s.2.toNat =
            big ((p.drop k).take j) + (nth a k).toNat * big (b.take j))
        ⟨[], by simp [← List.append_assoc]⟩ ?_
    · revert inner
      generalize loop _ n (p ++ limbs (n-k), 0#64) = s
      obtain ⟨s, carry⟩ := s
      rintro ⟨m, rfl, lm, h⟩
      dsimp only at h ⊢
      have lp : (p.take k ++ m).length = k + n := by simp; omega
      have := setNth_mid (p.take k ++ m) (limbs (n-(k+1))) 0#64 carry
      rw [lp] at this
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, show n-k = (n-(k+1))+1 by omega,
        show limbs ((n-(k+1))+1) = 0#64 :: limbs (n-(k+1)) from rfl, this]
      refine ⟨_, rfl, by simp; omega, ?_⟩
      rw [List.take_of_length_le (by simp; omega)] at h
      have split := big_drop p (by omega : k ≤ p.length)
      rw [big_append, big_append, big_one, lp, big_take_next a (by omega), List.length_take,
        Nat.min_eq_left (by omega), Nat.mul_add 64, Nat.pow_add]
      grind
    · rintro j hj ⟨_, carry⟩ ⟨m, rfl, rfl, h⟩
      dsimp only at h ⊢
      have lp : (p.take k ++ m).length = k + m.length := by simp; omega
      have at_j := nth_mid (p.take k ++ m) (p.drop (k+m.length+1) ++ limbs (n-k))
        (nth p (k+m.length))
      have set_j := setNth_mid (p.take k ++ m) (p.drop (k+m.length+1) ++ limbs (n-k))
        (nth p (k+m.length))
      rw [lp] at at_j set_j
      rw [drop_next p (by omega : k + m.length < p.length), List.cons_append, at_j, set_j]
      refine ⟨m ++ [_], by rw [← List.append_assoc (p.take k)]; rfl, by simp, ?_⟩
      have t := mul_add_add_toNat (nth a k) (nth b m.length) (nth p (k+m.length)) carry
      rw [← low_high] at t
      have at_p : nth (p.drop k) m.length = nth p (k+m.length) := by simp [nth]
      rw [big_append, big_one, big_take_next (p.drop k) (by simp; omega),
        big_take_next b (by omega), at_p, Nat.mul_add 64, Nat.pow_add]
      grind

/-- The product, exactly. -/
theorem mul_spec (hr : r.length = 2*n) (ha : a.length = n) (hb : b.length = n) :
    (asif_m64_mul r a b n).length = 2*n ∧ big (asif_m64_mul r a b n) = big a * big b := by
  have := mul_on hr (by omega : n ≤ a.length) (by omega : n ≤ b.length)
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this

end AsIf.Math64
