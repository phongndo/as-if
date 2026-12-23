import AsIf.Math64.Widen
import AsIf.Math64.Source.Fmaf

/-!
`as_if_fmaf_cr` is the fused multiply-add of binary32 for every triple of words. The product and
the error of the sum are exact in binary64. The sum moves to its odd neighbor when it is inexact,
so that the conversion to binary32 is the only rounding that counts.
-/

namespace AsIf.Math64.Fmaf
open Grid Format Fused EFT Widen

set_option exponentiation.threshold 2200

/-- The word that the conversion reads. -/
def toOdd (s : Sdd) : W64 :=
  cond ((dlt 0x0000000000000000#64 (dabs s.lo)) && ((s.hi &&& 1#64) == 0#64))
    (cond ((dlt 0x0000000000000000#64 s.hi) == (dlt 0x0000000000000000#64 s.lo))
      (s.hi + 1#64) (s.hi - 1#64))
    s.hi

theorem unfolded (x y z : W) :
    as_if_fmaf_cr x y z = d2f (toOdd (asif_m64_two_sum (dmul (f2d x) (f2d y)) (f2d z))) := rfl

theorem two_sum (a b : W64) :
    asif_m64_two_sum a b = ⟨Float64.add a b, Float64.residual a b⟩ := rfl

theorem zero_word : Float64.finite 0x0000000000000000#64 ∧
    Float64.val 0x0000000000000000#64 = 0 := by
  constructor
  · unfold Float64.finite; decide
  · decide +kernel

/-! Numbers -/

/-- The neighbors of the nearest code enclose the number. -/
theorem enclosed {T k : Nat} (e : round D 1 T = k) (h : k < D.inf) :
    T < value D.n (k+1) ∧ (0 < k → value D.n (k-1) < T) := by
  obtain ⟨_, cut⟩ := round_correct D (by decide : 0 < 1) T
  rw [e] at cut
  constructor
  · have c := (not_congr (cut k h)).mp (Nat.lt_irrefl k)
    have := increasing D.nt (Nat.lt_add_one k)
    unfold Above at c
    simp only [Nat.one_mul] at c
    omega
  · intro pos
    have c := (cut (k-1) (by omega)).mp (by omega)
    have := increasing D.nt (show k-1 < k by omega)
    unfold Above at c
    rw [Nat.sub_add_cancel pos] at c
    simp only [Nat.one_mul] at c
    omega

/-- A rounded sum and its error become the sum rounded to odd, with its sign. -/
theorem toOdd_code {T : Int} {n : Bool} {k : Nat} {hi lo : W64} (sign : negative T n = n)
    (code : hi.toNat = D.pack n k) (near : round D 1 T.natAbs = k) (fin : k < D.inf)
    (fl : Float64.finite lo) (sum : Float64.val hi + Float64.val lo = T) :
    ∃ j, (toOdd ⟨hi, lo⟩).toNat = D.pack n j ∧ j < D.inf ∧ ToOdd T.natAbs j := by
  have room : k < D.sign := Nat.lt_trans fin D.room
  have fh : Float64.finite hi := by
    unfold Float64.finite
    rw [code, (packed n room).1]
    exact fin
  have vh : Float64.val hi = signed n (value D.n k) := by
    unfold Float64.val
    rw [code, signedVal_pack D n room]
    rfl
  have mag : (Float64.val hi).natAbs = value D.n k := by rw [vh, signed_natAbs]
  obtain ⟨fa, va⟩ := dabs_val fl
  obtain ⟨fz, vz⟩ := zero_word
  obtain ⟨above, below⟩ := enclosed near fin
  unfold toOdd
  simp only [dlt_val fz fa, dlt_val fz fh, dlt_val fz fl, va, vz]
  by_cases exact : Float64.val lo = 0
  · refine ⟨k, ?_, fin, .inl ?_⟩
    · simp [exact, code]
    · rw [← mag]
      congr 1
      omega
  have inexact : decide ((0:Int) < (Float64.val lo).natAbs) = true := by
    rw [decide_eq_true_eq]; omega
  have parity : hi.toNat % 2 = k % 2 := by
    rw [code]
    unfold pack
    change (if n then 2^63 + k else k) % 2 = _
    split <;> omega
  have low : (hi &&& 1#64 == 0#64) = decide (k % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and, ← parity]
    change hi.toNat &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]
  rw [inexact, low, Bool.true_and]
  by_cases odd : k % 2 = 1
  · have even : ¬ k % 2 = 0 := by omega
    refine ⟨k, ?_, fin, .inr ⟨by omega, below (by omega), above⟩⟩
    simp [even, code]
  have even : k % 2 = 0 := by omega
  have zero : value D.n 0 = 0 := by decide
  have one : value D.n 1 = 1 := by decide
  -- The sum of an inexact addition is not zero.
  have k0 : k ≠ 0 := by
    intro h
    have : value D.n k = 0 := by rw [h, zero]
    have := round_exact D (d := 1) (i := 1) (by decide) (by decide)
    have := (round_correct D (by decide : 0 < 1) T.natAbs).2 0 (by decide)
    unfold Above at this
    rw [near, h, zero, one] at this
    omega
  have pos : 0 < value D.n k := by
    have := increasing D.nt (Nat.pos_of_ne_zero k0)
    omega
  have top : k + 1 < D.inf := by
    have : D.inf % 2 = 0 := by decide
    omega
  have bound : hi.toNat = (if n then 2^63 + k else k) := code
  have inf : D.inf < 2^63 := by decide
  have down : D.n * 0 = 0 := rfl
  simp only [even, decide_true, Bool.cond_true]
  have side : ((decide (0 < Float64.val hi)) == (decide (0 < Float64.val lo))) =
      decide (value D.n k < T.natAbs) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_decide, decide_eq_true_eq]
    cases n
    · have : ¬ T < 0 := by
        intro h
        simp [negative, h] at sign
      simp only [signed, Bool.false_eq_true, ↓reduceIte] at vh
      omega
    · have : T ≤ 0 := by
        simp [negative] at sign
        omega
      simp only [signed, ↓reduceIte] at vh
      omega
  rw [side]
  by_cases up : value D.n k < T.natAbs
  · refine ⟨k+1, ?_, top, .inr ⟨by omega, by simpa using up, ?_⟩⟩
    · simp only [up, decide_true, Bool.cond_true]
      rw [BitVec.toNat_add, bound]
      change ((if n then 2^63 + k else k) + 1) % 2^64 = if n then 2^63 + (k+1) else k+1
      split <;> omega
    · exact Nat.lt_trans above (increasing D.nt (Nat.lt_add_one _))
  · have ne : value D.n k ≠ T.natAbs := by
      intro h
      apply exact
      cases n
      · have : ¬ T < 0 := by
          intro h
          simp [negative, h] at sign
        simp only [signed, Bool.false_eq_true, ↓reduceIte] at vh
        omega
      · have : T ≤ 0 := by
          simp [negative] at sign
          omega
        simp only [signed, ↓reduceIte] at vh
        omega
    refine ⟨k-1, ?_, by omega, .inr ⟨by omega, ?_, ?_⟩⟩
    · simp only [up, decide_false, Bool.cond_false]
      rw [BitVec.toNat_sub, bound]
      change (2^64 - 1 + (if n then 2^63 + k else k)) % 2^64 = if n then 2^63 + (k-1) else k-1
      split <;> omega
    · exact Nat.lt_trans (increasing D.nt (show k-1-1 < k-1 by omega)) (below (by omega))
    · rw [Nat.sub_add_cancel (by omega)]
      omega

/-- The sum of a product and a number of binary32, in units of `2^-298`. -/
def total (x y z : W) : Int := Lane.val x * Lane.val y + Lane.val z * ((2^149 : Nat) : Int)

/-- The sign that the exact sum has if it is zero: minus if the product and `z` both have it. -/
def minus (x y z : W) : Bool :=
  (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat)

variable {x y z : W}

/-- The fused operation of the project on finite words. -/
theorem fused_finite (hx : Lane.finite x) (hy : Lane.finite y) (hz : Lane.finite z) :
    Lane.fused x y z = BitVec.ofNat 32 (S.pack (negative (total x y z)
      (negative (Lane.val x * Lane.val y)
        (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat)))
      (round S (2^149) (total x y z).natAbs)) := by
  unfold Lane.fused fma
  rw [Lane.read_val hx, Lane.read_val hy, Lane.read_val hz]
  simp only [Exact.scale, Exact.mul, Exact.add, write, negative_val, reduceCtorEq, ↓reduceIte]
  rw [show ((2^Lane.F.q : Nat) : Int) = ((2^149 : Nat) : Int) from rfl,
    negative_scale (Lane.val z) (Nat.pow_pos (by decide)), negative_val]
  rfl

theorem small {v : Int} (h : v.natAbs ≤ 2^1400) : ¬ Overflow D v := by
  have top : value D.n (1349*2^52) = 2^1400 := by decide +kernel
  have := round_mono D (a := v.natAbs) (b := 1 * value D.n (1349*2^52)) (d := 1) (e := 1)
    (by decide) (by decide) (by rw [top]; omega)
  rw [round_exact D (by decide) (by decide)] at this
  unfold Overflow
  have lt : 1349*2^52 < D.inf := by decide
  omega

theorem code_bound {i : Nat} (h : i < S.inf) : value S.n i ≤ 2^277 := by
  have := monotone S.nt (Nat.le_of_lt h)
  have top : value S.n S.inf = 2^277 := by decide +kernel
  omega

theorem val_bound (h : Lane.finite x) : (Lane.val x).natAbs ≤ 2^277 := by
  obtain ⟨i, hi, e⟩ := Lane.fits h
  rw [← e]
  exact code_bound hi

/-- **Finite operands.** -/
theorem finite_eq (hx : Lane.finite x) (hy : Lane.finite y) (hz : Lane.finite z) :
    as_if_fmaf_cr x y z = Lane.fused x y z := by
  obtain ⟨fp, vp⟩ := mul_finite hx hy
  obtain ⟨fz, vz⟩ := f2d_finite hz
  let T : Int := total x y z * ((2^776 : Nat) : Int)
  have sum : Float64.val (dmul (f2d x) (f2d y)) + Float64.val (f2d z) = T := by
    have e : ((2^925 : Nat) : Int) = ((2^149 : Nat) : Int) * ((2^776 : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]
    rw [vp, vz, e, ← Int.mul_assoc, ← Int.add_mul]
    rfl
  have bp : (Float64.val (dmul (f2d x) (f2d y))).natAbs ≤ 2^1330 := by
    rw [vp, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have := Nat.mul_le_mul (Nat.mul_le_mul (val_bound hx) (val_bound hy)) (Nat.le_refl (2^776))
    rw [← Nat.pow_add, ← Nat.pow_add] at this
    exact this
  have bz : (Float64.val (f2d z)).natAbs ≤ 2^1202 := by
    rw [vz, Int.natAbs_mul, Int.natAbs_natCast]
    have := Nat.mul_le_mul (val_bound hz) (Nat.le_refl (2^925))
    rw [← Nat.pow_add] at this
    exact this
  have bT : T.natAbs ≤ 1 * 2^1331 := by
    rw [← sum]
    omega
  have st : dadd (dmul (f2d x) (f2d y)) (f2d z) = Float64.store T
      (negative (Lane.val x * Lane.val y)
        (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat)) := by
    unfold dadd Float64.add
    rw [mul_store hx hy, read_store _ (product_fits hx hy), read_f2d, Lane.read_val hz,
      negative_scale _ (Nat.pow_pos (by decide))]
    simp only [Exact.scale, Exact.add, reduceCtorEq, ↓reduceIte]
    rw [negative_scale _ (Nat.pow_pos (by decide)), negative_scale _ (Nat.pow_pos (by decide)),
      negative_idem, negative_val, ← sum, vp, vz]
    rfl
  generalize hn : negative (total x y z) (negative (Lane.val x * Lane.val y)
    (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat)) = n
  have nT : negative T (negative (Lane.val x * Lane.val y)
      (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat)) = n := by
    rw [← hn]
    exact negative_scale _ (Nat.pow_pos (by decide)) _
  have code := Float64.stored T (negative (Lane.val x * Lane.val y)
    (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) && decide (S.sign ≤ z.toNat))
  rw [← st, nT] at code
  have sr := Float64.add_result fp fz
  rw [sum] at sr
  have fs : Float64.finite (Float64.add (dmul (f2d x) (f2d y)) (f2d z)) :=
    sr.iff.mpr (small (Nat.le_trans bT (by decide)))
  have rs := sr.spec fs
  have bs := rs.cap (by decide) bT
  have fv : Float64.finite (Float64.sub (Float64.add (dmul (f2d x) (f2d y)) (f2d z))
      (dmul (f2d x) (f2d y))) := by
    refine (Float64.sub_result fs fp).iff.mpr (small ?_)
    have : 1 * 2^1331 + 2^1330 ≤ 2^1400 := by decide
    omega
  obtain ⟨_, fe, exact⟩ := Float64.twoSum_exact fp fz fs fv
  rw [sum] at exact
  obtain ⟨j, wj, hj, odd⟩ := toOdd_code (n := n) (by rw [← nT, negative_idem]) code rfl rs.fin fe exact
  rw [unfolded, two_sum, fused_finite hx hy hz, hn]
  change d2f (toOdd ⟨dadd (dmul (f2d x) (f2d y)) (f2d z), _⟩) = _
  rw [d2f_code wj hj, narrow_odd odd]
  congr 2
  rw [show T.natAbs = (total x y z).natAbs * 2^776 by
      rw [Int.natAbs_mul, Int.natAbs_natCast],
    show 2^925 = 2^149 * 2^776 by rw [← Nat.pow_add],
    round_scale S (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))]

/-! Infinities and NaNs -/

/-- If the sum is not a number, then TwoSum gives a NaN for the error, and `toOdd` does nothing. -/
theorem error_nan {a b : W64}
    (h : (read D a.toNat).add .nearest (read D b.toNat) = .nan ∨
      ∃ s, (read D a.toNat).add .nearest (read D b.toNat) = .infinity s) :
    read D (Float64.residual a b).toNat = .nan := by
  have right {c d : W64} (h : read D d.toNat = .nan) : read D (dadd c d).toNat = .nan := by
    apply add_nan
    rw [h]
    cases read D c.toNat <;> rfl
  have left {c d : W64} (h : read D c.toNat = .nan) : read D (dadd c d).toNat = .nan := by
    apply add_nan
    rw [h]
    cases read D d.toNat <;> rfl
  suffices h : read D (Float64.sub b (Float64.sub (Float64.add a b) a)).toNat = .nan from right h
  rcases h with h | ⟨s, h⟩
  · exact right (read_neg_nan (left (add_nan h)))
  · have hs := add_inf h
    cases ea : read D a.toNat with
    | nan => rw [ea] at h; cases h
    | infinity t =>
      have : t = s := by
        rw [ea] at h
        cases eb : read D b.toNat with
        | nan => rw [eb] at h; cases h
        | infinity u =>
          rw [eb] at h
          simp only [Exact.add] at h
          split at h <;> cases h
          rfl
        | finite v w => rw [eb] at h; cases h; rfl
      refine right (read_neg_nan (add_nan ?_))
      change (read D (dadd a b).toNat).add .nearest (read D (Float64.neg a).toNat) = _
      rw [hs, read_neg_inf ea, this]
      cases s <;> rfl
    | finite v w =>
      have eb : read D b.toNat = .infinity s := by
        rw [ea] at h
        cases eb : read D b.toNat with
        | nan => rw [eb] at h; cases h
        | infinity u => rw [eb] at h; exact h
        | finite v w => rw [eb] at h; cases h
      have fa : a.toNat % D.sign < D.inf := by
        by_cases n : a.toNat % D.sign < D.inf
        · exact n
        · unfold Fused.read at ea
          dsimp only at ea
          split at ea
          · cases ea
          · rw [ite_eq_left (by omega)] at ea; cases ea
      have hv : read D (Float64.sub (Float64.add a b) a).toNat = .infinity s := by
        refine add_inf ?_
        change (read D (dadd a b).toNat).add .nearest (read D (Float64.neg a).toNat) = _
        rw [hs, Float64.read_val (Float64.finite_neg fa)]
        rfl
      apply add_nan
      rw [eb, read_neg_inf hv]
      cases s <;> rfl

theorem toOdd_nan {s : Sdd} (h : read D s.lo.toNat = .nan) : toOdd s = s.hi := by
  unfold toOdd
  rw [dlt_nan _ (dabs_nan h)]
  rfl

theorem finite_of_read {a : W} {v : Int} {s : Bool} (h : read S a.toNat = .finite v s) :
    Lane.finite a := by
  rcases read_word32 a with ⟨f, _⟩ | ⟨_, e | ⟨t, e⟩⟩
  · exact f
  · rw [e] at h; cases h
  · rw [e] at h; cases h

theorem mul_finite_only {a b : Exact} {v : Int} {s : Bool} (h : a.mul b = .finite v s) :
    (∃ v s, a = .finite v s) ∧ ∃ v s, b = .finite v s := by
  cases a <;> cases b <;> simp only [Exact.mul] at h <;>
    first
    | exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
    | cases h
    | (split at h <;> cases h)

/-- The product before any rounding. -/
def product (x y : W) : Exact := (read S x.toNat).mul (read S y.toNat)

/-- An infinite or invalid product is that of the widened words. -/
theorem product_special {x y : W} : (product x y = .nan → read D (dmul (f2d x) (f2d y)).toNat = .nan) ∧
    ∀ s, product x y = .infinity s → read D (dmul (f2d x) (f2d y)).toNat = .infinity s := by
  have zero (v : Int) : v * ((2^925 : Nat) : Int) = 0 ↔ v = 0 := by
    rw [Int.mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.pow_pos (by decide))))
    · exact .inl
  have p : 0 < 2^925 := Nat.pow_pos (by decide)
  have same (h : ∀ v s, product x y ≠ .finite v s) :
      (read D (f2d x).toNat).mul (read D (f2d y).toNat) = product x y := by
    unfold product at h ⊢
    rw [read_f2d, read_f2d]
    cases ex : read S x.toNat <;> cases ey : read S y.toNat <;> rw [ex, ey] at h <;>
      simp only [Exact.scale, Exact.mul, zero, negative_scale _ p]
    exact absurd rfl (h _ _)
  constructor
  · intro h
    unfold dmul Float64.mul
    rw [same (by rw [h]; simp), h]
    exact read_nan64
  · intro s h
    unfold dmul Float64.mul
    rw [same (by rw [h]; simp), h]
    exact read_inf64 s

theorem d2f_nan {u : W64} (h : read D u.toNat = .nan) : d2f u = 0x7fc00000#32 := by
  unfold d2f
  rw [h]

theorem d2f_inf {u : W64} {s : Bool} (h : read D u.toNat = .infinity s) :
    d2f u = BitVec.ofNat 32 (S.pack s S.inf) := by
  unfold d2f
  rw [h]

/-- A result that is not a number. -/
theorem special_eq (h : ¬ (Lane.finite x ∧ Lane.finite y ∧ Lane.finite z)) :
    as_if_fmaf_cr x y z = Lane.fused x y z := by
  have key : (read D (dmul (f2d x) (f2d y)).toNat).add .nearest (read D (f2d z).toNat) =
      (product x y).add .nearest ((read S z.toNat).scale 149) ∧
      ((product x y).add .nearest ((read S z.toNat).scale 149) = .nan ∨
        ∃ s, (product x y).add .nearest ((read S z.toNat).scale 149) = .infinity s) := by
    cases ep : product x y with
    | nan =>
      rw [product_special.1 ep]
      cases read D (f2d z).toNat <;> cases (read S z.toNat).scale 149 <;>
        exact ⟨rfl, .inl rfl⟩
    | infinity s =>
      rw [product_special.2 s ep, read_f2d]
      cases ez : read S z.toNat with
      | nan => simp [Exact.scale, Exact.add]
      | infinity t =>
        simp only [Exact.scale, Exact.add]
        split <;> simp
      | finite v w => simp [Exact.scale, Exact.add]
    | finite v s =>
      have fin : Lane.finite x ∧ Lane.finite y := by
        obtain ⟨⟨_, _, ex⟩, _, _, ey⟩ := mul_finite_only ep
        exact ⟨finite_of_read ex, finite_of_read ey⟩
      rw [mul_store fin.1 fin.2, read_store _ (product_fits fin.1 fin.2), read_f2d]
      cases ez : read S z.toNat with
      | nan => simp [Exact.scale, Exact.add]
      | infinity t => simp [Exact.scale, Exact.add]
      | finite v w => exact absurd ⟨fin.1, fin.2, finite_of_read ez⟩ h
  obtain ⟨same, value⟩ := key
  rw [unfolded, two_sum, toOdd_nan (error_nan (by rw [same]; exact value))]
  unfold Lane.fused fma
  change d2f (dadd (dmul (f2d x) (f2d y)) (f2d z)) = BitVec.ofNat 32
    (write S .nearest 0x7fc00000 ((product x y).add .nearest ((read S z.toNat).scale 149)))
  rcases value with e | ⟨s, e⟩
  · rw [e, d2f_nan (add_nan (by rw [same, e]))]
    rfl
  · rw [e, d2f_inf (add_inf (by rw [same, e]))]
    rfl

/-- **Every triple of words**: the C function is the exact fused multiply-add of binary32, one
rounding of `x*y + z` to nearest even. Zeros have the sign of IEEE-754, and a NaN is `0x7fc00000`. -/
theorem eq_fused (x y z : W) : as_if_fmaf_cr x y z = fmaf x y z := by
  by_cases h : Lane.finite x ∧ Lane.finite y ∧ Lane.finite z
  · exact finite_eq h.1 h.2.1 h.2.2
  · exact special_eq h

end AsIf.Math64.Fmaf
