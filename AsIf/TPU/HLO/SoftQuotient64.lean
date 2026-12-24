import AsIf.TPU.HLO.SoftFused64

/-!
`soft_div` and `soft_sqrt` are the quotient and the square root of binary64 for all words, bit by
bit, with the same word for every NaN result. A loop makes one binary digit in each step. Its
invariant is an equation of natural numbers: `a = q*d + r` for the quotient and `a = q^2 + r` for
the root.
The digits with a last bit for the rest lie on the same side of every midpoint of two codes as the
exact number, so one rounding of them is the rounding of that number.
-/

namespace AsIf.Math64.SoftQuotient
open Grid Format Fused EFT Widen Parts Fma Soft

set_option exponentiation.threshold 4000
set_option maxRecDepth 10000

/-! ## The loops, for words of any width -/

section Loops
variable {w : Nat}

theorem double {x : BitVec w} (h : 2*x.toNat < 2^w) : (x <<< 1).toNat = 2*x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem one_word (h : 1 < 2^w) : (1#w).toNat = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem double_one {x : BitVec w} (h : 2*x.toNat + 1 < 2^w) :
    ((x <<< 1) + 1#w).toNat = 2*x.toNat + 1 := by
  rw [BitVec.toNat_add, double (by omega), one_word (by omega), Nat.mod_eq_of_lt h]

/-- A word shifted by two places with two more bits below it. -/
theorem join_two {x y : BitVec w} (h : 4*x.toNat + 3 < 2^w) (hy : y.toNat < 4) :
    ((x <<< 2) ||| y).toNat = 4*x.toNat + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by exact hy), Nat.shiftLeft_eq]
  omega

/-- The digits `q` with a last bit that tells whether there is a rest. -/
theorem sticky_word {q r : BitVec w} (h : 2*q.toNat + 1 < 2^w) :
    ((q <<< 1) ||| cond (r == 0#w) 0#w 1#w).toNat = 2*q.toNat + if r.toNat = 0 then 0 else 1 := by
  have z : (r == 0#w) = decide (r.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have b : (cond (r == 0#w) 0#w 1#w).toNat = if r.toNat = 0 then 0 else 1 := by
    rw [z]
    by_cases c : r.toNat = 0
    · simp [c]
    · rw [decide_eq_false c, Bool.cond_false, ite_eq_right c, one_word (by omega)]
  rw [BitVec.toNat_or, b, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by split <;> decide), Nat.shiftLeft_eq]
  omega

/-- One digit of a quotient by `d`. -/
def divStep (d : BitVec w) (s : BitVec w × BitVec w) : BitVec w × BitVec w :=
  let t := s.2 <<< 1
  let b := BitVec.ule d t
  (cond b ((s.1 <<< 1) + 1#w) (s.1 <<< 1), cond b (t - d) t)

theorem div_step {d q r : BitVec w} {N : Nat} (hd : 2*d.toNat ≤ 2^w) (hr : r.toNat < d.toNat)
    (hq : 2*q.toNat + 1 < 2^w) (eq : N = q.toNat*d.toNat + r.toNat) :
    2*N = (divStep d (q, r)).1.toNat*d.toNat + (divStep d (q, r)).2.toNat ∧
      (divStep d (q, r)).2.toNat < d.toNat ∧ (divStep d (q, r)).1.toNat ≤ 2*q.toNat + 1 := by
  have ht := double (x := r) (by omega)
  unfold divStep
  dsimp only
  generalize r <<< 1 = t at ht
  rw [show BitVec.ule d t = decide (d.toNat ≤ t.toNat) from BitVec.ule_eq_decide .., eq]
  by_cases c : d.toNat ≤ t.toNat
  · have hs : (t - d).toNat = 2*r.toNat - d.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr c), ht]
    rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, hs, double_one hq, Nat.add_mul,
      Nat.mul_assoc]
    omega
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, ht, double (by omega), Nat.mul_assoc]
    omega

theorem div_loop {d q r : BitVec w} {f : Nat → BitVec w × BitVec w → BitVec w × BitVec w}
    (hf : ∀ k s, f k s = divStep d s) {N : Nat} (hd : 2*d.toNat ≤ 2^w) (hr : r.toNat < d.toNat)
    (eq : N = q.toNat*d.toNat + r.toNat) (n : Nat) (hq : (q.toNat + 1)*2^n ≤ 2^w) :
    N*2^n = (loop f n (q, r)).1.toNat*d.toNat + (loop f n (q, r)).2.toNat ∧
      (loop f n (q, r)).2.toNat < d.toNat ∧ (loop f n (q, r)).1.toNat + 1 ≤ (q.toNat + 1)*2^n := by
  induction n with
  | zero =>
    rw [loop, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    exact ⟨eq, hr, Nat.le_refl _⟩
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hq
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    obtain ⟨a, b, c⟩ := ih (by omega)
    rw [loop, hf]
    generalize loop f n (q, r) = s at a b c ⊢
    obtain ⟨x, y⟩ := s
    dsimp only at a b c
    obtain ⟨a', b', c'⟩ := div_step hd b (by omega) a
    refine ⟨?_, b', by omega⟩
    rw [Nat.mul_comm _ 2]
    exact a'

/-- One digit of a square root. The two highest bits of the third word go to the rest. -/
def rootStep (h : Nat) (s : BitVec w × BitVec w × BitVec w) : BitVec w × BitVec w × BitVec w :=
  let r := (s.2.1 <<< 2) ||| (s.2.2 >>> h)
  let t := (s.1 <<< 2) ||| 1#w
  let b := BitVec.ule t r
  (cond b ((s.1 <<< 1) + 1#w) (s.1 <<< 1), cond b (r - t) r, s.2.2 <<< 2)

theorem root_step {h : Nat} (hw : w = h + 2) {q r a : BitVec w} {N : Nat} (hr : r.toNat ≤ 2*q.toNat)
    (hq : 8*q.toNat + 4 ≤ 2^w) (eq : N = (q.toNat^2 + r.toNat)*2^w + a.toNat) :
    N*4 = ((rootStep h (q, r, a)).1.toNat^2 + (rootStep h (q, r, a)).2.1.toNat)*2^w +
        (rootStep h (q, r, a)).2.2.toNat ∧
      (rootStep h (q, r, a)).2.1.toNat ≤ 2*(rootStep h (q, r, a)).1.toNat ∧
      (rootStep h (q, r, a)).1.toNat ≤ 2*q.toNat + 1 := by
  have pw : 2^w = 4*2^h := by rw [hw, Nat.pow_add]; omega
  have ph := Nat.two_pow_pos h
  have la := a.isLt
  have e0 : (a >>> h).toNat = a.toNat/2^h := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have dm := Nat.div_add_mod a.toNat (2^h)
  have ml := Nat.mod_lt a.toNat ph
  have top : a.toNat/2^h < 4 := by
    apply Nat.div_lt_of_lt_mul
    omega
  have e1 : (a <<< 2).toNat = 4*(a.toNat % 2^h) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pw, show a.toNat*2^2 = 4*a.toNat by omega,
      Nat.mul_mod_mul_left]
  have hr' := join_two (x := r) (y := a >>> h) (by omega) (by rw [e0]; exact top)
  have ht := join_two (x := q) (y := 1#w) (by omega) (by rw [one_word (by omega)]; decide)
  rw [one_word (by omega)] at ht
  rw [e0] at hr'
  generalize a.toNat/2^h = c at *
  generalize a.toNat % 2^h = l at *
  have sum : N*4 = (4*q.toNat^2 + (4*r.toNat + c))*2^w + 4*l := by
    rw [eq, ← dm, pw]
    simp only [Nat.add_mul]
    have : 2^h*c = c*2^h := Nat.mul_comm ..
    have : c*(4*2^h) = 4*(c*2^h) := Nat.mul_left_comm ..
    have (x : Nat) : x*(4*2^h)*4 = 4*x*(4*2^h) := by ac_rfl
    rw [this, this]
    omega
  unfold rootStep
  dsimp only
  generalize (r <<< 2) ||| (a >>> h) = r' at hr'
  generalize (q <<< 2) ||| 1#w = t at ht
  rw [show BitVec.ule t r' = decide (t.toNat ≤ r'.toNat) from BitVec.ule_eq_decide .., e1, sum]
  by_cases b : t.toNat ≤ r'.toNat
  · have hs : (r' - t).toNat = r'.toNat - t.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr b)
    rw [decide_eq_true b, Bool.cond_true, Bool.cond_true, hs, double_one (by omega)]
    refine ⟨?_, by omega, Nat.le_refl _⟩
    congr 2
    have : (2*q.toNat + 1)^2 = 4*q.toNat^2 + 4*q.toNat + 1 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
      have : 2*q.toNat*(2*q.toNat) = 4*(q.toNat*q.toNat) := by
        rw [Nat.mul_mul_mul_comm]
      omega
    omega
  · rw [decide_eq_false b, Bool.cond_false, Bool.cond_false, double (by omega)]
    refine ⟨?_, by omega, by omega⟩
    rw [Nat.mul_pow, hr']

theorem root_loop {h : Nat} (hw : w = h + 2) {a : BitVec w}
    {f : Nat → BitVec w × BitVec w × BitVec w → BitVec w × BitVec w × BitVec w}
    (hf : ∀ k s, f k s = rootStep h s) (n : Nat) (hn : n + 2 ≤ w) :
    a.toNat*4^n = ((loop f n (0#w, 0#w, a)).1.toNat^2 + (loop f n (0#w, 0#w, a)).2.1.toNat)*2^w +
        (loop f n (0#w, 0#w, a)).2.2.toNat ∧
      (loop f n (0#w, 0#w, a)).2.1.toNat ≤ 2*(loop f n (0#w, 0#w, a)).1.toNat ∧
      (loop f n (0#w, 0#w, a)).1.toNat + 1 ≤ 2^n := by
  induction n with
  | zero =>
    rw [loop]
    simp
  | succ n ih =>
    obtain ⟨x, y, z⟩ := ih (by omega)
    rw [loop, hf]
    generalize loop f n (0#w, 0#w, a) = s at x y z ⊢
    obtain ⟨q, r, b⟩ := s
    dsimp only at x y z
    have room : 2^(n+3) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at room
    obtain ⟨x', y', z'⟩ := root_step hw y (by omega) x
    refine ⟨?_, y', by rw [Nat.pow_succ]; omega⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact x'

end Loops

/-! ## Rounding the digits rounds the number -/

/-- Twice a midpoint of two codes is a multiple of four units of `m`, or it lies below `m`. -/
theorem midpoint_cut (f : Format) (i u e : Nat) :
    (∃ j, (value f.n i + value f.n (i+1))*2^u = 2*(2*j*2^e)) ∨
      (value f.n i + value f.n (i+1))*2^u < 2*(4*f.n*2^e) := by
  rw [Division.midpoint, spacing, Nat.mul_assoc, ← Nat.pow_add]
  have small := Division.mant_lt f.nt i
  generalize i / f.n - 1 = s
  generalize Dyadic.mant f.n i = a at small
  by_cases c : e + 2 ≤ s + u
  · left
    refine ⟨(2*a+1)*2^(s+u-e-2), ?_⟩
    rw [show s + u = (s+u-e-2) + 2 + e by omega, Nat.pow_add, Nat.pow_add,
      show s+u-e-2+2+e-e-2 = s+u-e-2 by omega, show (2:Nat)^2 = 2*2 from rfl]
    ac_rfl
  · right
    have le : 2^(s+u) ≤ 2*2^e := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc (2*a+1)*2^(s+u) ≤ (2*a+1)*(2*2^e) := Nat.mul_le_mul_left _ le
      _ < 4*f.n*(2*2^e) := Nat.mul_lt_mul_of_pos_right (by omega)
          (Nat.mul_pos (by decide) (Nat.two_pow_pos e))
      _ = 2*(4*f.n*2^e) := Nat.mul_left_comm ..

/-- `m` is `N` in units of `K`, or it is odd, above `b`, and its neighbors enclose `N`. -/
def Near (b N K m : Nat) : Prop :=
  N = m*K ∨ (m % 2 = 1 ∧ b < m ∧ (m-1)*K < N ∧ N < (m+1)*K)

theorem Near.scale {b N K m X : Nat} (hX : 0 < X) : Near b (N*X) (K*X) m ↔ Near b N K m := by
  unfold Near
  simp only [← Nat.mul_assoc, Nat.mul_lt_mul_right hX, Nat.mul_right_cancel_iff hX]

/-- The first `n+2` digits of `u/v` for two significands, with the last bit. -/
theorem quotient_digits {w n k : Nat} {u v : BitVec w} (hk : k = n + 1) (hw : n + 3 ≤ w)
    (room : 2*v.toNat ≤ 2^w)
    (uv : u.toNat < 2*v.toNat) (vu : v.toNat < 2*u.toNat)
    {f : Nat → BitVec w × BitVec w → BitVec w × BitVec w} (hf : ∀ k s, f k s = divStep v s) :
    let c := BitVec.ule v u
    let p := loop f k (cond c 1#w 0#w, cond c (u - v) u)
    let m := ((p.1 <<< 1) ||| cond (p.2 == 0#w) 0#w 1#w).toNat
    2^(n+1) ≤ m ∧ m < 2^(n+3) ∧ Near (2^n) (u.toNat*2^(n+2)) v.toNat m := by
  subst hk
  dsimp only
  have pn := Nat.two_pow_pos n
  have big : 2^(n+3) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  rw [Nat.pow_add] at big
  have start : ∃ q r : BitVec w, cond (BitVec.ule v u) 1#w 0#w = q ∧
      cond (BitVec.ule v u) (u - v) u = r ∧ q.toNat ≤ 1 ∧ r.toNat < v.toNat ∧
      u.toNat = q.toNat*v.toNat + r.toNat := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [show BitVec.ule v u = decide (v.toNat ≤ u.toNat) from BitVec.ule_eq_decide ..]
    by_cases c : v.toNat ≤ u.toNat
    · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr c), one_word (by omega)]
      omega
    · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, BitVec.toNat_ofNat, Nat.zero_mod]
      omega
  obtain ⟨q, r, e1, e2, hq, hr, eq⟩ := start
  rw [e1, e2]
  have top := Nat.mul_le_mul_right (2^(n+1)) (show q.toNat + 1 ≤ 2 by omega)
  rw [Nat.pow_succ] at top
  obtain ⟨a, b, c⟩ := div_loop hf room hr eq (n+1) (by rw [Nat.pow_succ]; omega)
  generalize loop f (n+1) (q, r) = p at a b c ⊢
  obtain ⟨x, y⟩ := p
  dsimp only at a b c ⊢
  rw [Nat.pow_succ] at a c
  have two : u.toNat*2^(n+2) = 2*(x.toNat*v.toNat) + 2*y.toNat := by
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, a]
    omega
  rw [two, show 2^(n+1) = 2^n*2 from Nat.pow_succ .., show 2^(n+3) = 2^n*2^3 from Nat.pow_add ..]
  have lo : 2^n ≤ x.toNat := by
    apply Nat.le_of_not_lt
    intro lt
    have h1 := Nat.mul_le_mul_right v.toNat (show x.toNat + 1 ≤ 2^n from lt)
    have h2 := Nat.mul_lt_mul_of_pos_left vu pn
    rw [Nat.add_mul] at h1
    rw [show 2^n*(2*u.toNat) = u.toNat*(2^n*2) by ac_rfl, a] at h2
    omega
  rw [sticky_word (by omega)]
  unfold Near
  by_cases z : y.toNat = 0
  · rw [ite_eq_left z]
    refine ⟨by omega, by omega, .inl ?_⟩
    rw [z, Nat.add_zero, Nat.add_zero, Nat.mul_assoc]
  · rw [ite_eq_right z]
    refine ⟨by omega, by omega, .inr ⟨by omega, by omega, ?_, ?_⟩⟩
    · rw [Nat.add_sub_cancel, Nat.mul_assoc]
      omega
    · rw [show 2*x.toNat + 1 + 1 = 2*(x.toNat + 1) by omega, Nat.mul_assoc, Nat.add_mul]
      omega

theorem next_square (q : Nat) : (q+1)^2 = q^2 + 2*q + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.pow_two]
  omega

theorem high_eq {a b c k : Nat} (h : a*2^k = b*2^k + c) (hc : c < 2^k) : a = b := by
  have := congrArg (· / 2^k) h
  simpa [Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.mul_comm b, Nat.mul_add_div
    (Nat.two_pow_pos k), Nat.div_eq_of_lt hc] using this

/-- The first `n+1` digits of the root of `a*2^e`, with the last bit. -/
theorem root_digits {w h n e k : Nat} (hk : k = n + 1) (hw : w = h + 2) (he : 2*n = h + e)
    (hn : n + 3 ≤ w) {a : BitVec w} (a1 : 2^h ≤ a.toNat)
    {f : Nat → BitVec w × BitVec w × BitVec w → BitVec w × BitVec w × BitVec w}
    (hf : ∀ k s, f k s = rootStep h s) :
    let p := loop f k (0#w, 0#w, a)
    let m := ((p.1 <<< 1) ||| cond (p.2.1 == 0#w) 0#w 1#w).toNat
    2^(n+1) ≤ m ∧ m < 2^(n+2) ∧ (a.toNat*2^(e+2) = m^2 ∨
      (m % 2 = 1 ∧ 2^n < m ∧ (m-1)^2 < a.toNat*2^(e+2) ∧ a.toNat*2^(e+2) < (m+1)^2)) := by
  subst hk
  dsimp only
  have pn := Nat.two_pow_pos n
  have big : 2^(n+3) ≤ 2^w := Nat.pow_le_pow_right (by decide) hn
  rw [Nat.pow_add] at big
  obtain ⟨x, y, z⟩ := root_loop hw (a := a) hf (n+1) hn
  generalize loop f (n+1) (0#w, 0#w, a) = p at *
  obtain ⟨q, r, b⟩ := p
  dsimp only at x y z ⊢
  rw [show 4^(n+1) = 2^e*2^w by
    rw [show 4 = 2^2 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega, ← Nat.mul_assoc] at x
  have x : a.toNat*2^e = q.toNat^2 + r.toNat := high_eq x b.isLt
  rw [Nat.pow_succ] at z
  have lo : 2^n ≤ q.toNat := by
    apply Nat.le_of_not_lt
    intro lt
    have h1 := Nat.pow_le_pow_left (show q.toNat + 1 ≤ 2^n from lt) 2
    have h2 := Nat.mul_le_mul_right (2^e) a1
    rw [next_square, ← Nat.pow_mul, Nat.mul_comm n 2, he] at h1
    rw [x, ← Nat.pow_add] at h2
    omega
  rw [Nat.pow_add 2 e, ← Nat.mul_assoc, x, sticky_word (by omega),
    show 2^(n+1) = 2^n*2 from Nat.pow_succ .., show 2^(n+2) = 2^n*2^2 from Nat.pow_add ..]
  have four : (2*q.toNat)^2 = 4*q.toNat^2 := by rw [Nat.mul_pow]
  by_cases c : r.toNat = 0
  · rw [ite_eq_left c, Nat.add_zero, four]
    omega
  · rw [ite_eq_right c, Nat.add_sub_cancel, show 2*q.toNat + 1 + 1 = 2*(q.toNat+1) by omega,
      four, Nat.mul_pow 2 (q.toNat+1), next_square q.toNat]
    omega

/-- **Quotients.** One unit of `m` is `2^e/2^u` units of the format. -/
theorem quotient_round (f : Format) {d z m e u : Nat} (hd : 0 < d)
    (h : Near (4*f.n) (z*2^u) (d*2^e) m) : round f d z = round f (2^u) (m*2^e) := by
  have hu := Nat.two_pow_pos u
  have he := Nat.two_pow_pos e
  have hK := Nat.mul_pos hd he
  unfold round
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [exceeds_iff, exceeds_iff]
  unfold Above
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm (2^u)]
  have cut := midpoint_cut f i u e
  rw [← Nat.mul_lt_mul_right hu, ← Nat.mul_right_cancel_iff hu (n := d * _),
    Nat.mul_assoc d, Nat.mul_assoc 2 z]
  generalize (value f.n i + value f.n (i+1))*2^u = A at cut ⊢
  generalize z*2^u = N at h ⊢
  rcases h with h | ⟨odd, big, lo, hi⟩
  · rw [h, show 2*(m*(d*2^e)) = d*(2*(m*2^e)) by ac_rfl, Nat.mul_lt_mul_left hd,
      Nat.mul_right_inj (Nat.ne_of_gt hd)]
  · rcases cut with ⟨j, cut⟩ | cut
    · rw [cut, show d*(2*(2*j*2^e)) = 2*(2*j*(d*2^e)) by ac_rfl]
      generalize d*2^e = K at *
      rcases Nat.lt_or_ge (2*j) m with lt | ge
      · have a := Nat.mul_le_mul_right K (show 2*j ≤ m-1 by omega)
        have b := Nat.mul_lt_mul_of_pos_right lt he
        omega
      · have a := Nat.mul_le_mul_right K (show m+1 ≤ 2*j by omega)
        have b := Nat.mul_lt_mul_of_pos_right (show m < 2*j by omega) he
        omega
    · have a := Nat.mul_lt_mul_of_pos_left cut hd
      rw [show d*(2*(4*f.n*2^e)) = 2*(4*f.n*(d*2^e)) by ac_rfl] at a
      have b := Nat.mul_le_mul_right (d*2^e) (show 4*f.n ≤ m-1 by omega)
      have c := Nat.mul_lt_mul_of_pos_right big he
      omega

/-- **Square roots.** `P` is the square of the root in units of `m`. -/
theorem root_round (f : Format) {x m P e u : Nat} (hx : x < f.inf)
    (scaled : radicand f.n f.q x*(2^u)^2 = P*(2^e)^2)
    (h : P = m^2 ∨ (m % 2 = 1 ∧ 4*f.n < m ∧ (m-1)^2 < P ∧ P < (m+1)^2)) :
    Grid.root f.n f.q x f.last = round f (2^u) (m*2^e) := by
  have hu := Nat.two_pow_pos u
  have he := Nat.two_pow_pos e
  have hu2 := Nat.pow_pos (n := 2) hu
  have he2 := Nat.pow_pos (n := 2) he
  have ep := f.endpoint
  obtain ⟨le, spec⟩ := root_correct (n := f.n) (q := f.q) (x := x) (last := f.last) f.precision
    (by omega) (by rw [ep]; exact f.one)
  have near : NearestEven (fun i => 2^u * value f.n i) (m*2^e) (Grid.root f.n f.q x f.last) := by
    intro i
    rw [spec i]
    unfold Above midpoint4
    rw [← Nat.mul_add, Nat.mul_comm (2^u)]
    have cut := midpoint_cut f i u e
    rw [← Nat.mul_lt_mul_right (a := _^2) hu2, ← Nat.mul_right_cancel_iff (m := _^2) hu2,
      Nat.mul_assoc 4, scaled, ← Nat.mul_pow]
    generalize (value f.n i + value f.n (i+1))*2^u = A at cut ⊢
    have key (B : Nat) : (2*(B*2^e))^2 = 4*(B^2*(2^e)^2) := by
      rw [Nat.mul_pow, Nat.mul_pow]
    have sq {a b : Nat} : a < b ↔ a^2 < b^2 := (Nat.pow_lt_pow_iff_left (by decide)).symm
    have sqe {a b : Nat} : a = b ↔ a^2 = b^2 := (Nat.pow_left_inj (by decide)).symm
    rcases h with h | ⟨odd, big, lo, hi⟩
    · rw [h, ← key, ← sq, ← sqe]
    · rcases cut with ⟨j, cut⟩ | cut
      · rw [cut, key]
        rcases Nat.lt_or_ge (2*j) m with lt | ge
        · have a := Nat.pow_le_pow_left (show 2*j ≤ m-1 by omega) 2
          have a := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt a lo) he2
          have b := Nat.mul_lt_mul_of_pos_right lt he
          omega
        · have a := Nat.pow_le_pow_left (show m+1 ≤ 2*j by omega) 2
          have a := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hi a) he2
          have b := Nat.mul_lt_mul_of_pos_right (show m < 2*j by omega) he
          omega
      · have a := sq.mp cut
        rw [key] at a
        have b := Nat.pow_le_pow_left (show 4*f.n ≤ m-1 by omega) 2
        have b := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt b lo) he2
        have c := Nat.mul_lt_mul_of_pos_right big he
        omega
  rw [round_of_nearest f hu near]
  omega

/-! ## Quotients -/

/-- A number above the largest code. A quotient can have an exponent beyond `round_even_eq`. -/
theorem round_even_large {m : W128} {e : W64} (lo : 2^126 ≤ m.toNat) (hi : m.toNat < 2^127)
    (e1 : 4000 ≤ e.toNat) (e2 : e.toNat ≤ 5000) : (asif_m64_round_even m e).toNat = D.inf := by
  have hb : (e - 0x498#64).toNat = e.toNat - 1176 := by
    rw [BitVec.toNat_sub, show (0x498#64).toNat = 1176 from rfl]; omega
  have hq : (BitVec.setWidth 64 (m >>> (74#64).toNat)).toNat = m.toNat / 2^74 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (74#64).toNat = 74 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have q1 : 2^52 ≤ m.toNat / 2^74 := by omega
  have q2 : m.toNat / 2^74 < 2^53 := by omega
  unfold asif_m64_round_even
  dsimp only
  rw [show BitVec.ult e 0x498#64 = decide (e.toNat < 1176) from BitVec.ult_eq_decide ..,
    decide_eq_false (by omega), Bool.cond_false]
  dsimp only
  rw [show BitVec.ult 127#64 74#64 = false from rfl, Bool.cond_false]
  generalize BitVec.setWidth 64 (m >>> (74#64).toNat) = q at *
  generalize e - 0x498#64 = b at *
  generalize (BitVec.ult _ _ || _) = up
  have c0 : ((b <<< 52) + q).toNat = b.toNat*2^52 + q.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  generalize (b <<< 52) + q = c at c0
  have c1 : (c + 1#64).toNat = b.toNat*2^52 + q.toNat + 1 := by
    rw [BitVec.toNat_add, c0, show (1#64).toNat = 1 from rfl]
    omega
  have big (t : W64) (h : 2047*2^52 ≤ t.toNat) :
      (cond (BitVec.ult t 0x7ff0000000000000#64) t 0x7ff0000000000000#64).toNat = D.inf := by
    rw [show BitVec.ult t 0x7ff0000000000000#64 = decide (t.toNat < 0x7ff0000000000000) from
      BitVec.ult_eq_decide .., decide_eq_false (by omega), Bool.cond_false]
    rfl
  cases up
  · exact big _ (by rw [Bool.cond_false]; omega)
  · exact big _ (by rw [Bool.cond_true]; omega)

theorem round_large {d z : Nat} (hd : 0 < d) (h : d*2^2098 ≤ z) : round D d z = D.inf := by
  apply Nat.le_antisymm (round_correct D hd z).1
  have v : value D.n D.inf = 2^2098 := by decide +kernel
  calc D.inf = round D d (d * value D.n D.inf) := (round_exact D hd (Nat.le_refl _)).symm
    _ ≤ round D d z := round_mono D hd hd (Nat.mul_le_mul_left _ (by rw [v]; exact h))

/-- **`soft_store`** rounds the number that a term holds. -/
theorem store_term {m : W128} {e : W64} (s : Bool) (h0 : 2^124 ≤ m.toNat)
    (hm : m.toNat < 2^127) (lo : 2 ≤ e.toNat) (hi : e.toNat ≤ 5000) :
    soft_store ⟨m, e, signBit s⟩ =
      BitVec.ofNat 64 (D.pack s (round D (2^1250) (m.toNat*2^e.toNat))) := by
  have zero : m ≠ 0#128 := fun h => by rw [h] at h0; exact absurd h0 (by decide)
  have log : 124 ≤ m.toNat.log2 := (Nat.le_log2 (by omega)).mpr h0
  unfold soft_store
  dsimp only
  rw [beq_eq_false_iff_ne.mpr zero, Bool.cond_false, signed_word]
  congr 2
  by_cases c : e.toNat ≤ 4246
  · exact lead (by omega) hm (by omega) c (.inl rfl)
  obtain ⟨z, _⟩ := Fma.zeros_eq (m := m) (by omega)
  have l1 := Nat.log2_self_le (n := m.toNat) (by omega)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have l3 : m.toNat.log2 < 127 := (Nat.log2_lt (by omega)).mpr hm
  have hn : (asif_m64_zeros m - 1#64).toNat = 126 - m.toNat.log2 := by
    rw [BitVec.toNat_sub, z, show (1#64).toNat = 1 from rfl]
    omega
  generalize asif_m64_zeros m - 1#64 = n at hn
  have he : (e - n).toNat = e.toNat - n.toNat := by rw [BitVec.toNat_sub]; omega
  have hw : (m <<< n.toNat).toNat = m.toNat*2^n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    calc m.toNat*2^n.toNat < 2^(m.toNat.log2+1)*2^n.toNat :=
          Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ ≤ 2^128 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [round_large (Nat.two_pow_pos _), round_even_large _ _ (by omega) (by omega)]
  · rw [hw]
    calc 2^126 = 2^m.toNat.log2*2^n.toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  · rw [hw]
    calc m.toNat*2^n.toNat < 2^(m.toNat.log2+1)*2^n.toNat :=
          Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^127 := by rw [← Nat.pow_add]; congr 1; omega
  · calc 2^1250*2^2098 ≤ 2^124*2^e.toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ h0

/-- The exponents of the two operands and of the quotient. -/
theorem quotient_units {a b u v e g E : Nat} (ha : a*2^52 = u*2^e) (hb : b*2^52 = v*2^g)
    (hE : E + g = e + 2199) :
    a*2^1074*2^1250*2^(52+g) = u*2^56*2^(e+g+2268) ∧ b*2^(69+E)*2^(52+g) = v*2^(e+g+2268) := by
  constructor
  · calc a*2^1074*2^1250*2^(52+g) = a*2^52*2^(1074+1250+g) := by
          simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ = u*2^56*2^(e+g+2268) := by
          rw [ha]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  · calc b*2^(69+E)*2^(52+g) = b*2^52*2^(69+E+g) := by
          simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ = v*2^(e+g+2268) := by
          rw [hb]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

/-- **The rounded quotient of nonzero finite magnitudes.** -/
theorem quotient_eq {i j : W64} (s : Bool) (hi : 0 < i.toNat ∧ i.toNat < 0x7ff0000000000000)
    (hj : 0 < j.toNat ∧ j.toNat < 0x7ff0000000000000)
    {f : Nat → W64 × W64 → W64 × W64} (hf : ∀ k s, f k s = divStep (asif_m64_normalize j).m s) :
    let u := asif_m64_normalize i
    let v := asif_m64_normalize j
    let c := BitVec.ule v.m u.m
    let p := loop f 55 (cond c 1#64 0#64, cond c (u.m - v.m) u.m)
    soft_store (Sterm.mk
      ((BitVec.setWidth 128 ((p.1 <<< 1) ||| cond (p.2 == 0#64) 0#64 1#64)) <<< 69)
      ((u.e - v.e) + 2199#64) (signBit s)) =
      BitVec.ofNat 64 (D.pack s
        (round D (value D.n j.toNat) (value D.n i.toNat * 2^1074))) := by
  obtain ⟨u1, u2, u3, u4⟩ := normalize_eq hi.1 hi.2
  obtain ⟨v1, v2, v3, v4⟩ := normalize_eq hj.1 hj.2
  dsimp only
  generalize asif_m64_normalize i = u at *
  generalize asif_m64_normalize j = v at *
  obtain ⟨m1, m2, near⟩ := quotient_digits (n := 54) (u := u.m) rfl (by decide) (by omega)
    (by omega) (by omega) hf
  generalize loop f 55 _ = p at *
  generalize (p.1 <<< 1) ||| cond (p.2 == 0#64) 0#64 1#64 = m at *
  have hm : ((BitVec.setWidth 128 m) <<< 69).toNat = m.toNat*2^69 := by
    rw [BitVec.toNat_shiftLeft, toNat_widen, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : ((u.e - v.e) + 2199#64).toNat + v.e.toNat = u.e.toNat + 2199 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (2199#64).toNat = 2199 from rfl]
    omega
  generalize (u.e - v.e) + 2199#64 = e at he
  generalize (BitVec.setWidth 128 m) <<< 69 = t at hm
  rw [store_term s (by omega) (by omega) (by omega) (by omega), hm, Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  obtain ⟨n1, n2⟩ := quotient_units u4 v4 he
  refine (quotient_round D (Division.positive D.nt hj.1) ?_).symm
  apply (Near.scale (Nat.two_pow_pos (52 + v.e.toNat))).mp
  rw [show D.n = 2^52 from rfl, n1, n2]
  exact (Near.scale (Nat.two_pow_pos _)).mpr near

/-- **`soft_div` is the quotient of binary64.** -/
theorem _root_.AsIf.Math64.Soft.soft_div_eq (x y : W64) : soft_div x y = ddiv x y := by
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
  have ip : 0 < D.inf := D.pos
  unfold soft_div ddiv Float64.div IEEE754.fdiv
  dsimp only
  rw [nan_test, nan_test, inf_test, inf_test, zero_test, zero_test, sign_mul, inf_word]
  change _ = BitVec.ofNat 64 (if D.inf < x.toNat % D.sign ∨ D.inf < y.toNat % D.sign then _
    else if x.toNat % D.sign = D.inf ∧ y.toNat % D.sign = D.inf then _
    else if x.toNat % D.sign = 0 ∧ y.toNat % D.sign = 0 then _
    else if x.toNat % D.sign = D.inf ∨ y.toNat % D.sign = 0 then
      D.pack (sg x ^^ sg y) D.inf
    else if x.toNat % D.sign = 0 ∨ y.toNat % D.sign = D.inf then D.pack (sg x ^^ sg y) 0
    else D.pack (sg x ^^ sg y) (round D (value D.n (y.toNat % D.sign))
      (value D.n (x.toNat % D.sign) * 2^1074)))
  simp only [← Bool.decide_or, ← Bool.decide_and]
  by_cases c1 : D.inf < x.toNat % D.sign ∨ D.inf < y.toNat % D.sign
  · rw [decide_eq_true (.inl c1), ite_eq_left c1]; rfl
  rw [ite_eq_right c1]
  by_cases c2 : x.toNat % D.sign = D.inf ∧ y.toNat % D.sign = D.inf
  · rw [decide_eq_true (.inr (.inr c2)), ite_eq_left c2]; rfl
  rw [ite_eq_right c2]
  by_cases c3 : x.toNat % D.sign = 0 ∧ y.toNat % D.sign = 0
  · rw [decide_eq_true (.inr (.inl c3)), ite_eq_left c3]; rfl
  rw [ite_eq_right c3, decide_eq_false (by omega), Bool.cond_false]
  by_cases c4 : x.toNat % D.sign = D.inf ∨ y.toNat % D.sign = 0
  · rw [decide_eq_true c4, ite_eq_left c4]; rfl
  rw [ite_eq_right c4, decide_eq_false c4, Bool.cond_false]
  by_cases c5 : x.toNat % D.sign = 0 ∨ y.toNat % D.sign = D.inf
  · rw [decide_eq_true c5, ite_eq_left c5]; exact zero_word _
  rw [ite_eq_right c5, decide_eq_false c5, Bool.cond_false, ← ex, ← ey]
  exact quotient_eq (sg x ^^ sg y) (mag_range (by omega)) (mag_range (by omega))
    (fun _ _ => rfl)

/-! ## Square roots -/

/-- The square of the root in units of the digits. -/
theorem root_units {v u e : Nat} (h : v*2^52 = u*2^e) :
    v*2^1074*(2^1250)^2 = u*2^(e%2)*2^10*2^48*(2^(e/2 + 1732))^2 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  calc v*2^1074*2^(1250*2) = v*2^52*2^3522 := by
        simp only [Nat.mul_assoc, ← Nat.pow_add]
    _ = _ := by
        rw [h]; simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

/-- **The rounded root of a nonzero finite magnitude.** -/
theorem root_eq {i : W64} (hi : 0 < i.toNat ∧ i.toNat < 0x7ff0000000000000)
    {f : Nat → W64 × W64 × W64 → W64 × W64 × W64} (hf : ∀ k s, f k s = rootStep 62 s) :
    let u := asif_m64_normalize i
    let p := loop f 55 (0#64, 0#64, (u.m <<< (u.e &&& 1#64).toNat) <<< 10)
    (asif_m64_round_even
      ((BitVec.setWidth 128 ((p.1 <<< 1) ||| cond (p.2.1 == 0#64) 0#64 1#64)) <<< 71)
      ((u.e >>> 1) + 1661#64)).toNat = Grid.root D.n D.q i.toNat D.last := by
  obtain ⟨u1, u2, u3, u4⟩ := normalize_eq hi.1 hi.2
  dsimp only
  generalize asif_m64_normalize i = u at *
  have odd : (u.e &&& 1#64).toNat = u.e.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have ha : ((u.m <<< (u.e &&& 1#64).toNat) <<< 10).toNat = u.m.toNat*2^(u.e.toNat%2)*2^10 := by
    rw [odd, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    rcases Nat.mod_two_eq_zero_or_one u.e.toNat with h | h <;> rw [h] <;> omega
  have a1 : 2^62 ≤ u.m.toNat*2^(u.e.toNat%2)*2^10 := by
    rcases Nat.mod_two_eq_zero_or_one u.e.toNat with h | h <;> rw [h] <;> omega
  rw [← ha] at a1
  obtain ⟨m1, m2, near⟩ := root_digits (n := 54) (e := 46) rfl rfl rfl (by decide) a1 hf
  rw [ha] at near
  generalize loop f 55 _ = p at *
  generalize (p.1 <<< 1) ||| cond (p.2.1 == 0#64) 0#64 1#64 = m at *
  have hm : ((BitVec.setWidth 128 m) <<< 71).toNat = m.toNat*2^71 := by
    rw [BitVec.toNat_shiftLeft, toNat_widen, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : ((u.e >>> 1) + 1661#64).toNat = u.e.toNat/2 + 1661 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1661#64).toNat = 1661 from rfl]
    omega
  generalize (u.e >>> 1) + 1661#64 = e at he
  generalize (BitVec.setWidth 128 m) <<< 71 = t at hm
  rw [root_round D (x := i.toNat) hi.2 (root_units u4) near,
    round_even_eq (N := t.toNat*2^e.toNat) (by omega) (by omega) (by omega)
      (fun j k _ => ⟨Nat.mul_lt_mul_right (Nat.two_pow_pos _),
        Nat.mul_right_cancel_iff (Nat.two_pow_pos _)⟩), hm, he, Nat.mul_assoc, ← Nat.pow_add]
  congr 3
  omega

/-- **`soft_sqrt` is the square root of binary64.** -/
theorem _root_.AsIf.Math64.Soft.soft_sqrt_eq (x : W64) : soft_sqrt x = dsqrt x := by
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ip : 0 < D.inf := D.pos
  have room := D.room
  have differ : (x != x &&& 0x7fffffffffffffff#64) = decide (D.sign ≤ x.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, ex]
    have := x.isLt
    rw [show D.sign = 2^63 from rfl]
    omega
  have nonzero : (x &&& 0x7fffffffffffffff#64 != 0#64) = !decide (x.toNat % D.sign = 0) := by
    rw [← zero_test]; rfl
  unfold soft_sqrt dsqrt Float64.sqrt IEEE754.fsqrt
  dsimp only
  rw [nan_test, inf_test, zero_test, differ, nonzero]
  change _ = BitVec.ofNat 64 (if D.inf < x.toNat % D.sign then _
    else if x.toNat % D.sign = 0 then x.toNat
    else if decide (D.sign ≤ x.toNat) = true then _
    else if x.toNat % D.sign = D.inf then D.inf
    else Grid.root D.n D.q (x.toNat % D.sign) D.last)
  by_cases c1 : D.inf < x.toNat % D.sign
  · rw [decide_eq_true c1, ite_eq_left c1]; rfl
  rw [decide_eq_false c1, ite_eq_right c1, Bool.false_or]
  by_cases c2 : x.toNat % D.sign = 0
  · rw [decide_eq_true c2, ite_eq_left c2, Bool.not_true, Bool.and_false, Bool.cond_false,
      Bool.true_or, Bool.cond_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [decide_eq_false c2, ite_eq_right c2, Bool.not_false, Bool.and_true, Bool.false_or]
  by_cases c3 : D.sign ≤ x.toNat
  · rw [decide_eq_true c3, ite_eq_left rfl]; rfl
  rw [decide_eq_false c3, ite_eq_right (by decide), Bool.cond_false]
  by_cases c4 : x.toNat % D.sign = D.inf
  · rw [decide_eq_true c4, ite_eq_left c4, Bool.cond_true, ← c4,
      Nat.mod_eq_of_lt (Nat.lt_of_not_le c3), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [decide_eq_false c4, ite_eq_right c4, Bool.cond_false, ← ex,
    ← root_eq (mag_range (by omega)) (f := fun _ => rootStep 62) (fun _ _ => rfl),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end AsIf.Math64.SoftQuotient
