import AsIf.Math64.Fmaf
import AsIf.Math64.Source.Hypotf

/-!
`as_if_hypotf_cr` is the exact `hypot` of binary32 for every pair of words. The words of the program
follow `HypotMidpoint.algorithm`: the root in binary64 decides unless it is a midpoint of binary32,
and there the difference of its square and the larger square is compared with the smaller one.
-/

namespace AsIf.Math64.Hypotf
open Grid Format Fused EFT Widen
open HypotMidpoint (side adjust)

set_option exponentiation.threshold 2200

/-! Operations on words without a sign, as operations on codes -/

theorem code_eq (a : W64) : a.toNat = D.pack false a.toNat := by simp [pack]

theorem read_plain {a : W64} (h : a.toNat < D.inf) :
    read D a.toNat = .finite ((value D.n a.toNat : Nat) : Int) false :=
  read_code (code_eq a) h

theorem val_plain {a : W64} (h : a.toNat < D.inf) :
    Float64.finite a ∧ Float64.val a = (value D.n a.toNat : Nat) := by
  have m : a.toNat % D.sign = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h D.room)
  constructor
  · unfold Float64.finite
    rw [m]
    exact h
  · unfold Float64.val signedVal
    rw [m, ite_eq_right (Nat.not_le.mpr (Nat.lt_trans h D.room))]

theorem negative_nat (v : Nat) : negative (v : Int) false = false := by simp [negative]

theorem add_code {a b : W64} (ha : a.toNat < D.inf) (hb : b.toNat < D.inf) :
    (dadd a b).toNat = round D 1 (value D.n a.toNat + value D.n b.toNat) := by
  have e : dadd a b =
      Float64.store ((value D.n a.toNat + value D.n b.toNat : Nat) : Int) false := by
    unfold dadd Float64.add
    rw [read_plain ha, read_plain hb]
    simp only [Exact.add, negative_nat, Bool.and_self, ← Int.natCast_add]
    rfl
  rw [e, Float64.stored, Int.natAbs_natCast, negative_nat]
  simp [pack]

theorem mul_code {a b : W64} (ha : a.toNat < D.inf) (hb : b.toNat < D.inf) :
    (dmul a b).toNat = round D (2^D.q) (value D.n a.toNat * value D.n b.toNat) := by
  unfold dmul Float64.mul
  rw [read_plain ha, read_plain hb, BitVec.toNat_ofNat]
  simp only [Exact.mul, negative_nat, Bool.xor_self, ← Int.natCast_mul, write, magnitude,
    Int.natAbs_natCast, pack, Bool.false_eq_true, ↓reduceIte]
  apply Nat.mod_eq_of_lt
  have := (round_correct D (Nat.pow_pos (n := D.q) (by decide : 0 < 2))
    (value D.n a.toNat * value D.n b.toNat)).1
  exact Nat.lt_of_le_of_lt this (by decide)

theorem root_code {a : W64} (ha : a.toNat < D.inf) :
    (dsqrt a).toNat = root D.n D.q a.toNat D.last ∧ (dsqrt a).toNat < D.inf := by
  have last := D.endpoint
  have le := (root_correct D.precision (show a.toNat ≤ D.last by omega)
    (show 2^D.q ≤ value D.n (D.last+1) by rw [last]; exact D.one)).1
  have m : a.toNat % D.sign = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans ha D.room)
  have wide : D.inf < 2^64 := by decide
  have e : (dsqrt a).toNat = root D.n D.q a.toNat D.last := by
    unfold dsqrt Float64.sqrt IEEE754.fsqrt
    change (BitVec.ofNat 64 (if D.inf < a.toNat % D.sign then _ else
      if a.toNat % D.sign = 0 then a.toNat else
      if decide (D.sign ≤ a.toNat) = true then _ else
      if a.toNat % D.sign = D.inf then _ else
        root D.n D.q (a.toNat % D.sign) D.last)).toNat = _
    rw [m, ite_eq_right (by omega)]
    by_cases z : a.toNat = 0
    · rw [ite_eq_left z, HypotMidpoint.root_mag D ha, z]
      have : radicand D.n D.q 0 = 0 := by simp [radicand, value]
      rw [this, Hypot.mag_zero]
      rfl
    · rw [ite_eq_right z, ite_eq_right (by
        have := D.room
        simp only [decide_eq_true_eq]
        omega), ite_eq_right (by omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
  exact ⟨e, by rw [e]; omega⟩

theorem power_split (v : Nat) : v * 2^776 * 2^1074 = v * (2^925 * 2^925) := by
  rw [Nat.mul_assoc, ← Nat.pow_add]

theorem int_square (v : Int) : v * v = ((v.natAbs * v.natAbs : Nat) : Int) :=
  Int.natAbs_mul_self.symm

/-- The code of the square of a widened word. -/
theorem square_code {x : W} (h : Lane.finite x) :
    (dmul (f2d x) (f2d x)).toNat < D.inf ∧
      value D.n (dmul (f2d x) (f2d x)).toNat * 2^D.q =
        value S.n (x.toNat % S.sign)^2 * (2^HypotExact.f32ToF64Shift)^2 := by
  obtain ⟨p, hp, _, hv⟩ := HypotExact.widen_f32_sq_exact (a := x.toNat % S.sign) h
  rw [Nat.mul_pow] at hv
  have mag : (Lane.val x).natAbs = value S.n (x.toNat % S.sign) := by
    unfold Lane.val signedVal
    dsimp only
    split
    · rw [Int.natAbs_neg]; rfl
    · rfl
  have product : (Lane.val x * Lane.val x * ((2^776 : Nat) : Int)) = (value D.n p : Nat) := by
    have pos : 0 < 2^D.q := Nat.pow_pos (by decide)
    have e : value D.n p = value S.n (x.toNat % S.sign) * value S.n (x.toNat % S.sign) * 2^776 := by
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [hv, Nat.pow_two, Nat.pow_two]
      exact (power_split _).symm
    rw [e, ← mag, int_square, ← Int.natCast_mul]
  have code : (dmul (f2d x) (f2d x)).toNat = p := by
    rw [mul_store h h, product, Bool.xor_self, Float64.stored, negative_nat, Int.natAbs_natCast,
      ← Nat.one_mul (value D.n p), round_exact D (by decide) (Nat.le_of_lt hp)]
    simp [pack]
  rw [code]
  exact ⟨hp, hv⟩

/-! The comparison at a midpoint -/

/-- The direction that the two comparisons of the program find. -/
def dir (low d : W64) : Ordering :=
  if dlt d low then .gt else if dlt low d then .lt else .eq

theorem plain_lt {a b : W64} (ha : a.toNat < D.inf) (hb : b.toNat < D.inf) :
    dlt a b = decide (a.toNat < b.toNat) := by
  obtain ⟨fa, va⟩ := val_plain ha
  obtain ⟨fb, vb⟩ := val_plain hb
  rw [dlt_val fa fb, va, vb]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Int.ofNat_lt]
  constructor
  · intro lt
    apply Nat.lt_of_not_le
    intro le
    have := monotone D.nt le
    omega
  · exact increasing D.nt

/-- The rounded difference of two finite codes is finite. -/
theorem sub_finite {a b : W64} (ha : a.toNat < D.inf) (hb : b.toNat < D.inf) :
    Float64.finite (dsub a b) ∧ RN D ((value D.n a.toNat : Int) - value D.n b.toNat)
      (Float64.val (dsub a b)) := by
  obtain ⟨fa, va⟩ := val_plain ha
  obtain ⟨fb, vb⟩ := val_plain hb
  have r := Float64.sub_result fa fb
  rw [va, vb] at r
  have last := D.endpoint
  have ba := monotone D.nt (show a.toNat ≤ D.last by omega)
  have bb := monotone D.nt (show b.toNat ≤ D.last by omega)
  have fin : Float64.finite (Float64.sub a b) := by
    apply r.iff.mpr
    unfold Overflow
    have m := round_mono D (d := 1) (e := 1)
      (a := ((value D.n a.toNat : Int) - value D.n b.toNat).natAbs) (b := 1 * value D.n D.last)
      (by decide) (by decide) (by omega)
    rw [round_exact D (by decide) (by omega)] at m
    change ¬ round D 1 _ = D.inf
    omega
  exact ⟨fin, r.spec fin⟩

/-- The two comparisons place `high + low` relative to `p`. -/
theorem dir_correct {high low p : W64} (hh : high.toNat < D.inf) (hl : low.toNat ≤ high.toNat)
    (hp : p.toNat < D.inf) :
    dir low (dsub p high) =
      side (value D.n high.toNat + value D.n low.toNat) (value D.n p.toNat) := by
  have ll := Nat.lt_of_le_of_lt hl hh
  obtain ⟨fl, vl⟩ := val_plain ll
  obtain ⟨fd, rd⟩ := sub_finite hp hh
  rw [← HypotMidpoint.residual_correct D hh hl hp]
  unfold dir HypotMidpoint.residual side
  rw [dlt_val fd fl, dlt_val fl fd, vl]
  simp only [decide_eq_true_eq]
  by_cases c : p.toNat < high.toNat
  · -- A negative difference stays negative.
    have lt := increasing D.nt c
    have one : Fits D (-1) := ⟨1, by decide, by decide⟩
    have := rd.best one
    have := rd.neg (by omega)
    rw [ite_eq_left (by omega), ite_eq_left c]
  · have le := monotone D.nt (Nat.le_of_not_lt c)
    have mag := rd.mag
    have := rd.pos (by omega)
    rw [show ((value D.n p.toNat : Int) - value D.n high.toNat).natAbs =
      value D.n p.toNat - value D.n high.toNat by omega] at mag
    rw [ite_eq_right c]
    generalize round D 1 (value D.n p.toNat - value D.n high.toNat) = e at mag ⊢
    have order {i j : Nat} : value D.n i < value D.n j ↔ i < j :=
      ⟨fun lt => Nat.lt_of_not_le fun ge => Nat.not_lt.mpr (monotone D.nt ge) lt, increasing D.nt⟩
    have a := order (i := e) (j := low.toNat)
    have b := order (i := low.toNat) (j := e)
    by_cases e1 : e < low.toNat
    · rw [ite_eq_left (by have := a.mpr e1; omega), ite_eq_right (by omega), ite_eq_left e1]
    · rw [ite_eq_right (by have := (not_congr a).mpr e1; omega)]
      by_cases e2 : low.toNat < e
      · rw [ite_eq_left (by have := b.mpr e2; omega), ite_eq_left e2]
      · rw [ite_eq_right (by have := (not_congr b).mpr e2; omega), ite_eq_right e2, ite_eq_right e1]

/-- The word that is narrowed at the end. -/
def moved (u low d : W64) : W64 :=
  cond ((u &&& 0xfffffff#64) == 0#64)
    (cond (dlt d low) (u + 1#64) (cond (dlt low d) (u - 1#64) u)) u

theorem moved_code {u low d : W64} (hu : u.toNat < D.inf)
    (h : dlt low d = true → u.toNat ≠ 0) :
    (moved u low d).toNat = adjust u.toNat (dir low d) ∧ (moved u low d).toNat < D.inf := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have bits : (u &&& 0xfffffff#64 == 0#64) = decide (u.toNat % 2^28 = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and,
      show (0xfffffff#64).toNat = 2^28-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have one : (1#64).toNat = 1 := rfl
  unfold moved adjust dir
  rw [bits]
  by_cases al : u.toNat % 2^28 = 0
  · rw [ite_eq_left al, decide_eq_true al, Bool.cond_true]
    cases c1 : dlt d low
    · cases c2 : dlt low d
      · exact ⟨rfl, hu⟩
      · have := h c2
        simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.toNat_sub, one]
        omega
    · simp only [Bool.cond_true, ↓reduceIte]
      rw [BitVec.toNat_add, one]
      omega
  · rw [ite_eq_right al, decide_eq_false al, Bool.cond_false]
    exact ⟨rfl, hu⟩

/-! Finite pairs -/

theorem side_scale {d : Nat} (hd : 0 < d) (x y : Nat) : side (x*d) (y*d) = side x y := by
  unfold side
  simp only [Nat.mul_lt_mul_right hd]

theorem add_scale {d s z : Nat} (hd : 0 < d) (h : s*d = z) : round D 1 s = round D d z := by
  have := round_scale D (d := 1) (k := d) (by decide) hd s
  rw [Nat.one_mul, h] at this
  exact this.symm

/-- The rounded sum of the squares of two finite numbers is finite. -/
theorem sum_finite {i j : Nat} (hi : i < S.inf) (hj : j < S.inf) :
    round D (2^D.q) ((value S.n i ^ 2 + value S.n j ^ 2) * (2^HypotExact.f32ToF64Shift)^2) <
      D.inf := by
  have pos : 0 < 2^D.q := Nat.pow_pos (by decide)
  have b (i : Nat) (hi : i < S.inf) : value S.n i ^ 2 ≤ value S.n S.last ^ 2 :=
    Nat.pow_le_pow_left (monotone S.nt (Nat.le_sub_one_of_lt hi)) _
  have top : (value S.n S.last ^ 2 + value S.n S.last ^ 2) * (2^HypotExact.f32ToF64Shift)^2 ≤
      2^D.q * value D.n D.last := by decide +kernel
  have le := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (b i hi) (b j hj))) top
  have m := round_mono D pos pos (Nat.mul_le_mul_left (2^D.q) le)
  have last : D.last < D.inf := by decide
  rw [round_exact D pos (Nat.le_of_lt last)] at m
  exact Nat.lt_of_le_of_lt m last

theorem unfolded (x y : W) : as_if_hypotf_cr x y =
    let a := dmul (f2d x) (f2d x)
    let b := dmul (f2d y) (f2d y)
    let r := dsqrt (dadd a b)
    cond (BitVec.ule 0x7ff0000000000000#64 r)
      (cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) 0x7f800000#32
        (cond ((y &&& 0x7fffffff#32) == 0x7f800000#32) 0x7f800000#32 (fadd x y)))
      (d2f (moved r (cond (dlt a b) a b) (dsub (dmul r r) (cond (dlt a b) b a)))) := rfl

/-- The end of the program, for the squares and the root as codes. -/
theorem narrow_core {high low u : W64} {q : Nat} (hh : high.toNat < D.inf)
    (hl : low.toNat ≤ high.toNat) (hu : u.toNat < D.inf)
    (hs : (value D.n high.toNat + value D.n low.toNat) * 2^D.q =
      q * (2^HypotExact.f32ToF64Shift)^2)
    (hr : u.toNat = HypotMidpoint.wide D (q * (2^HypotExact.f32ToF64Shift)^2)) :
    d2f (moved u low (dsub (dmul u u) high)) = BitVec.ofNat 32 (Hypot.mag S q) := by
  have pos : 0 < 2^D.q := Nat.pow_pos (by decide)
  have square {p : Nat} (hp : p < D.inf) (e : value D.n u.toNat ^ 2 = value D.n p * 2^D.q) :
      (dmul u u).toNat = p := by
    rw [mul_code hu hu, ← Nat.pow_two, e, Nat.mul_comm, round_exact D pos (Nat.le_of_lt hp)]
  have zero : dlt low (dsub (dmul u u) high) = true → u.toNat ≠ 0 := by
    intro lt z
    have p0 := square (p := 0) (by decide) (by rw [z]; simp [value])
    have hp : (dmul u u).toNat < D.inf := by rw [p0]; decide
    obtain ⟨fl, vl⟩ := val_plain (Nat.lt_of_le_of_lt hl hh)
    obtain ⟨fd, _⟩ := sub_finite hp hh
    have c := dir_correct hh hl hp
    rw [dlt_val fl fd, decide_eq_true_eq] at lt
    unfold dir at c
    rw [dlt_val fd fl, dlt_val fl fd, ite_eq_right (by simp only [decide_eq_true_eq]; omega),
      ite_eq_left (by simp only [decide_eq_true_eq]; omega), p0] at c
    unfold side at c
    have v0 : value D.n 0 = 0 := by simp [value]
    rw [v0, ite_eq_right (Nat.not_lt_zero _)] at c
    split at c <;> cases c
  obtain ⟨code, fin⟩ := moved_code hu zero
  rw [d2f_code (code_eq _) fin, code]
  have key := HypotMidpoint.narrow_adjusted (dir := dir low (dsub (dmul u u) high)) hr (by
    intro _ _ _ _ p hp e
    have sq := square hp e
    rw [dir_correct hh hl (by rw [sq]; exact hp), sq, e, ← hs, side_scale pos])
  rw [show round S (2^925) (value D.n (adjust u.toNat (dir low (dsub (dmul u u) high)))) =
    Hypot.mag S q from key]
  simp [pack]

theorem finite_eq {x y : W} (hx : Lane.finite x) (hy : Lane.finite y) :
    as_if_hypotf_cr x y = BitVec.ofNat 32
      (Hypot.mag S (value S.n (x.toNat % S.sign)^2 + value S.n (y.toNat % S.sign)^2)) := by
  have pos : 0 < 2^D.q := Nat.pow_pos (by decide)
  obtain ⟨la, va⟩ := square_code hx
  obtain ⟨lb, vb⟩ := square_code hy
  have small := sum_finite (i := x.toNat % S.sign) (j := y.toNat % S.sign) hx hy
  have hs : (value D.n (dmul (f2d x) (f2d x)).toNat + value D.n (dmul (f2d y) (f2d y)).toNat) *
      2^D.q = (value S.n (x.toNat % S.sign)^2 + value S.n (y.toNat % S.sign)^2) *
        (2^HypotExact.f32ToF64Shift)^2 := by
    rw [Nat.add_mul, va, vb, ← Nat.add_mul]
  rw [unfolded]
  dsimp only
  generalize dmul (f2d x) (f2d x) = a at *
  generalize dmul (f2d y) (f2d y) = b at *
  generalize value S.n (x.toNat % S.sign)^2 + value S.n (y.toNat % S.sign)^2 = q at small hs ⊢
  have sum : (dadd a b).toNat = round D (2^D.q) (q * (2^HypotExact.f32ToF64Shift)^2) := by
    rw [add_code la lb, add_scale pos hs]
  have ls : (dadd a b).toNat < D.inf := by rw [sum]; exact small
  obtain ⟨root, lr⟩ := root_code ls
  rw [HypotMidpoint.root_mag D ls, sum] at root
  generalize dsqrt (dadd a b) = u at root lr ⊢
  have below : BitVec.ule 0x7ff0000000000000#64 u = false := by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
    exact Nat.not_le.mpr lr
  rw [below, Bool.cond_false, plain_lt la lb]
  by_cases c : a.toNat < b.toNat
  · rw [decide_eq_true c, Bool.cond_true, Bool.cond_true]
    exact narrow_core lb (Nat.le_of_lt c) lr (by rw [Nat.add_comm]; exact hs) root
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false]
    exact narrow_core la (Nat.le_of_not_lt c) lr hs root

/-! Infinities and NaNs -/

/-- The square of an infinity or a NaN, and what a finite square looks like. -/
theorem square_read (x : W) :
    (Lane.finite x ∧ ∃ v, read D (dmul (f2d x) (f2d x)).toNat = .finite v false) ∨
      (¬ Lane.finite x ∧ (read D (dmul (f2d x) (f2d x)).toNat = .nan ∨
        read D (dmul (f2d x) (f2d x)).toNat = .infinity false)) := by
  rcases read_word32 x with ⟨h, _⟩ | ⟨h, e | ⟨s, e⟩⟩
  · exact .inl ⟨h, _, read_plain (square_code h).1⟩
  · refine .inr ⟨h, .inl (Fmaf.product_special.1 ?_)⟩
    change (read S x.toNat).mul (read S x.toNat) = _
    rw [e]
    rfl
  · refine .inr ⟨h, .inr (Fmaf.product_special.2 false ?_)⟩
    change (read S x.toNat).mul (read S x.toNat) = _
    rw [e]
    simp [Exact.mul]

/-- The root of an infinity or a NaN is not below infinity. -/
theorem root_special {a b : W64}
    (h : (read D a.toNat).add .nearest (read D b.toNat) = .nan ∨
      (read D a.toNat).add .nearest (read D b.toNat) = .infinity false) :
    BitVec.ule 0x7ff0000000000000#64 (dsqrt (dadd a b)) = true := by
  unfold dadd Float64.add
  rcases h with h | h <;> rw [h] <;> decide +kernel

theorem special_root {x y : W} (h : ¬ (Lane.finite x ∧ Lane.finite y)) :
    BitVec.ule 0x7ff0000000000000#64
      (dsqrt (dadd (dmul (f2d x) (f2d x)) (dmul (f2d y) (f2d y)))) = true := by
  apply root_special
  rcases square_read x with ⟨fx, v, ex⟩ | ⟨_, ex | ex⟩ <;>
    rcases square_read y with ⟨fy, w, ey⟩ | ⟨_, ey | ey⟩ <;> rw [ex, ey]
  · exact absurd ⟨fx, fy⟩ h
  all_goals simp [Exact.add]

theorem infinite_iff (x : W) :
    ((x &&& 0x7fffffff#32) == 0x7f800000#32) = decide (x.toNat % S.sign = S.inf) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and,
    show (0x7fffffff#32).toNat = 2^31-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem read_big {x : W} (h : S.inf < x.toNat % S.sign) : read S x.toNat = .nan := by
  unfold Fused.read
  dsimp only
  rw [ite_eq_left h]

theorem add_nan32 {x y : W} (h : S.inf < x.toNat % S.sign ∨ S.inf < y.toNat % S.sign) :
    fadd x y = 0x7fc00000#32 := by
  have e : (read S x.toNat).add .nearest (read S y.toNat) = .nan := by
    rcases h with h | h <;> rw [read_big h]
    · rfl
    · cases read S x.toNat <;> rfl
  change BitVec.ofNat 32 (write S .nearest 0x7fc00000
    (((read S x.toNat).add .nearest (read S y.toNat)).scale S.q)) = _
  rw [e]
  rfl

/-- **Every pair of words**: the C function is the exact `Hypot.hypot` of binary32. An infinity
gives infinity also next to a NaN, and any other NaN gives `0x7fc00000`. -/
theorem eq_hypot (x y : W) : as_if_hypotf_cr x y =
    BitVec.ofNat 32 (Hypot.hypot S 0x7fc00000 x.toNat y.toNat) := by
  unfold Hypot.hypot
  dsimp only
  by_cases h : Lane.finite x ∧ Lane.finite y
  · have hx : x.toNat % S.sign < S.inf := h.1
    have hy : y.toNat % S.sign < S.inf := h.2
    rw [finite_eq h.1 h.2, ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h' : ¬ (x.toNat % S.sign < S.inf ∧ y.toNat % S.sign < S.inf) := h
    rw [unfolded]
    dsimp only
    rw [special_root h, Bool.cond_true, infinite_iff, infinite_iff]
    by_cases i : x.toNat % S.sign = S.inf
    · rw [decide_eq_true i, Bool.cond_true, ite_eq_left (.inl i)]
      rfl
    · by_cases j : y.toNat % S.sign = S.inf
      · rw [decide_eq_false i, Bool.cond_false, decide_eq_true j, Bool.cond_true,
          ite_eq_left (.inr j)]
        rfl
      · rw [decide_eq_false i, decide_eq_false j, Bool.cond_false, Bool.cond_false,
          ite_eq_right (by omega), ite_eq_left (by omega), add_nan32 (by omega)]

end AsIf.Math64.Hypotf
