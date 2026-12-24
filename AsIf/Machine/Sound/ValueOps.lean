import AsIf.Machine.Sound.Base

/-!
The operations of `Word.lean` on a register and on its value. Every floating-point operation gives
one fixed word for a NaN and does not see which NaN it got, so the results are equal or again both
a NaN. The bounds on the results are those that the executor writes into an `SV`.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64 Fused

set_option exponentiation.threshold 2200

variable {a a' b b' c c' x y z v w : W64} {p p' q q' r r' : W} {t : Tag}

/-! Tags -/

theorem Tag.Same.refl : ∀ (t : Tag) (x : W64), t.Same x x
  | .word, _ | .half, _ => rfl
  | .d, _ | .s, _ => .inl rfl

theorem Tag.Same.of_eq (t : Tag) (h : x = v) : t.Same x v := h ▸ .refl t x

theorem Tag.Same.trans (h : t.Same x v) (g : t.Same v w) : t.Same x w := by
  cases t
  · exact Eq.trans h g
  · rcases h with rfl | h
    · exact g
    · rcases g with rfl | g
      · exact .inr h
      · exact .inr ⟨h.1, g.2⟩
  · exact Eq.trans h g
  · rcases h with h | h
    · rcases g with g | g
      · exact .inl (h.trans g)
      · exact .inr ⟨h ▸ g.1, g.2⟩
    · rcases g with g | g
      · exact .inr ⟨h.1, g ▸ h.2⟩
      · exact .inr ⟨h.1, g.2⟩

/-- The relation `s` on the low halves. -/
def Same32 (p q : W) : Prop := p = q ∨ (isNaN32 p = true ∧ isNaN32 q = true)

theorem lo_up (p : W) : lo (up p) = p := by
  apply BitVec.eq_of_toNat_eq
  have := p.isLt
  simp only [lo, up, BitVec.toNat_setWidth]
  omega

theorem up_lt (p : W) : (up p).toNat < 2^32 := by
  have := p.isLt
  simp only [up, BitVec.toNat_setWidth]
  omega

/-- The bits that the hardware puts into a NaN do not change the relation. -/
theorem pick_same (k : Kind) (n r : W64) : (Tag.of k).Same (pick k n r) r := by
  cases k
  · rfl
  · cases e : isNaN64 r && isNaN64 n
    · exact .inl (by simp only [pick, e, Bool.cond_false])
    · rw [Bool.and_eq_true] at e
      exact .inr ⟨by simp only [pick, e.1, e.2, Bool.and_self, Bool.cond_true], e.1⟩
  · cases e : isNaN32 (lo r) && isNaN32 (lo n)
    · exact .inl (by simp only [pick, e, Bool.cond_false])
    · rw [Bool.and_eq_true] at e
      exact .inr ⟨by simp only [pick, e.1, e.2, Bool.and_self, Bool.cond_true, lo_up], e.1⟩

theorem up_same (h : Same32 p q) : Tag.s.Same (up p) (up q) := by
  simp only [Tag.Same, lo_up]
  exact h

theorem Un.run_same (E : Env) (t : Nat) (o : Un) (x : W64) :
    (Tag.of o.res).Same (o.run E t x) (o.eval x) := by
  unfold Un.run
  cases o.free
  · exact .refl _ _
  · exact pick_same _ _ _

/-! Reading a NaN -/

theorem nan64 (h : isNaN64 a = true) :
    Format.binary64.inf < a.toNat % Format.binary64.sign := of_decide_eq_true h

theorem nan32 (h : isNaN32 p = true) :
    Format.binary32.inf < p.toNat % Format.binary32.sign := of_decide_eq_true h

theorem read64 (h : Tag.d.Same a a') :
    read .binary64 a.toNat = read .binary64 a'.toNat := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [Fused.read, ite_eq_left (nan64 h), ite_eq_left (nan64 g)]

theorem read32 (h : Same32 p p') : read .binary32 p.toNat = read .binary32 p'.toNat := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [Fused.read, ite_eq_left (nan32 h), ite_eq_left (nan32 g)]

theorem neg64 (h : isNaN64 a = true) : isNaN64 (Math64.dneg a) = true := by
  have e : (Math64.dneg a).toNat % 2^63 = a.toNat % 2^63 := by
    rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth]
    congr 1
    simp only [Math64.dneg, Float64.neg, BitVec.setWidth_xor]
    exact BitVec.xor_zero
  unfold isNaN64 at h ⊢
  rwa [e]

theorem abs64 (h : isNaN64 a = true) : isNaN64 (Math64.dabs a) = true := by
  have e : (Math64.dabs a).toNat % 2^63 = a.toNat % 2^63 := by
    rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth]
    congr 1
    simp only [Math64.dabs, BitVec.setWidth_and]
    exact BitVec.and_allOnes
  unfold isNaN64 at h ⊢
  rwa [e]

theorem neg32 (h : isNaN32 p = true) : isNaN32 (fneg p) = true := by
  have e : (fneg p).toNat % 2^31 = p.toNat % 2^31 := by
    rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth]
    congr 1
    simp only [MathCore.fneg, EFT.Lane.neg, BitVec.setWidth_xor]
    exact BitVec.xor_zero
  unfold isNaN32 at h ⊢
  rwa [e]

theorem abs32 (h : isNaN32 p = true) : isNaN32 (fabsf p) = true := by
  have e : (fabsf p).toNat % 2^31 = p.toNat % 2^31 := by
    rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth]
    congr 1
    simp only [MathCore.fabsf, BitVec.setWidth_and]
    exact BitVec.and_allOnes
  unfold isNaN32 at h ⊢
  rwa [e]

theorem dneg_same (h : Tag.d.Same a a') : Tag.d.Same (Math64.dneg a) (Math64.dneg a') := by
  rcases h with rfl | ⟨h, g⟩
  · exact .inl rfl
  · exact .inr ⟨neg64 h, neg64 g⟩

theorem dabs_same (h : Tag.d.Same a a') : Tag.d.Same (Math64.dabs a) (Math64.dabs a') := by
  rcases h with rfl | ⟨h, g⟩
  · exact .inl rfl
  · exact .inr ⟨abs64 h, abs64 g⟩

theorem fneg_same (h : Same32 p p') : Same32 (fneg p) (fneg p') := by
  rcases h with rfl | ⟨h, g⟩
  · exact .inl rfl
  · exact .inr ⟨neg32 h, neg32 g⟩

theorem fabsf_same (h : Same32 p p') : Same32 (fabsf p) (fabsf p') := by
  rcases h with rfl | ⟨h, g⟩
  · exact .inl rfl
  · exact .inr ⟨abs32 h, abs32 g⟩

/-! Operations on binary64 numbers do not see which NaN they get. -/

theorem dsqrt_eq (h : Tag.d.Same a a') : Math64.dsqrt a = Math64.dsqrt a' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [Math64.dsqrt, Float64.sqrt, IEEE754.fsqrt, ite_eq_left (nan64 h),
      ite_eq_left (nan64 g)]

theorem dintegral_eq (f : Int → Int) (h : Tag.d.Same a a') : dintegral f a = dintegral f a' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · have h := nan64 h
    have g := nan64 g
    simp only [dintegral, ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.lt_asymm g),
      ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.ne_of_gt g)]

theorem d2f_eq (h : Tag.d.Same a a') : d2f a = d2f a' := by
  simp only [d2f, read64 h]

theorem isNaN64_eq (h : Tag.d.Same a a') : isNaN64 a = isNaN64 a' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · rw [h, g]

theorem finiteD_nan (h : isNaN64 a = true) : finiteD a = false :=
  decide_eq_false (Nat.lt_asymm (of_decide_eq_true h))

theorem dadd_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.dadd a b = Math64.dadd a' b' := by
  simp only [Math64.dadd, Float64.add, read64 h, read64 g]

theorem dsub_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.dsub a b = Math64.dsub a' b' := dadd_eq h (dneg_same g)

theorem dmul_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.dmul a b = Math64.dmul a' b' := by
  simp only [Math64.dmul, Float64.mul, read64 h, read64 g]

theorem dfma_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') (k : Tag.d.Same c c') :
    Math64.dfma a b c = Math64.dfma a' b' c' := by
  simp only [Math64.dfma, Float64.fused, read64 h, read64 g, read64 k]

theorem ddiv_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.ddiv a b = Math64.ddiv a' b' := by
  rcases h with rfl | ⟨h, h'⟩
  · rcases g with rfl | ⟨g, g'⟩
    · rfl
    · simp only [Math64.ddiv, Float64.div, IEEE754.fdiv, ite_eq_left (Or.inr (nan64 g)),
        ite_eq_left (Or.inr (nan64 g'))]
  · simp only [Math64.ddiv, Float64.div, IEEE754.fdiv, ite_eq_left (Or.inl (nan64 h)),
      ite_eq_left (Or.inl (nan64 h'))]

/-! The same for binary32 -/

theorem sqrtf_eq (h : Same32 p p') : sqrtf p = sqrtf p' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [MathCore.sqrtf, IEEE754.fsqrt, ite_eq_left (nan32 h), ite_eq_left (nan32 g)]

theorem integral_eq (f : Int → Int) (h : Same32 p p') :
    MathCore.integral f p = MathCore.integral f p' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · have h := nan32 h
    have g := nan32 g
    simp only [MathCore.integral, ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.lt_asymm g),
      ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.ne_of_gt g)]

theorem f2d_eq (h : Same32 p p') : f2d p = f2d p' := by
  simp only [f2d, read32 h]

theorem isNaN32_eq (h : Same32 p p') : isNaN32 p = isNaN32 p' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · rw [h, g]

theorem finiteS_nan (h : isNaN32 p = true) : finiteS p = false :=
  decide_eq_false (Nat.lt_asymm (of_decide_eq_true h))

theorem fadd_eq (h : Same32 p p') (g : Same32 q q') : fadd p q = fadd p' q' := by
  simp only [MathCore.fadd, EFT.Lane.add, read32 h, read32 g]

theorem fsub_eq (h : Same32 p p') (g : Same32 q q') : fsub p q = fsub p' q' :=
  fadd_eq h (fneg_same g)

theorem fmul_eq (h : Same32 p p') (g : Same32 q q') : fmul p q = fmul p' q' := by
  simp only [MathCore.fmul, EFT.Lane.mul, read32 h, read32 g]

theorem fmaf_eq (h : Same32 p p') (g : Same32 q q') (k : Same32 r r') :
    fmaf p q r = fmaf p' q' r' := by
  simp only [MathCore.fmaf, EFT.Lane.fused, read32 h, read32 g, read32 k]

theorem fdiv_eq (h : Same32 p p') (g : Same32 q q') : fdiv p q = fdiv p' q' := by
  rcases h with rfl | ⟨h, h'⟩
  · rcases g with rfl | ⟨g, g'⟩
    · rfl
    · simp only [MathCore.fdiv, Real32.div, Division.divide,
        ite_eq_left (Or.inr (Or.inl (nan32 g))), ite_eq_left (Or.inr (Or.inl (nan32 g')))]
  · simp only [MathCore.fdiv, Real32.div, Division.divide, ite_eq_left (Or.inl (nan32 h)),
      ite_eq_left (Or.inl (nan32 h'))]

/-! Comparisons -/

theorem word64 (h : Tag.d.Same a a') :
    Ordered.word .binary64 a.toNat = Ordered.word .binary64 a'.toNat := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · rw [Ordered.word_nan (nan64 h), Ordered.word_nan (nan64 g)]

theorem word32 (h : Same32 p p') :
    Ordered.word .binary32 p.toNat = Ordered.word .binary32 p'.toNat := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · rw [Ordered.word_nan (nan32 h), Ordered.word_nan (nan32 g)]

theorem dlt_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.dlt a b = Math64.dlt a' b' := by
  simp only [Math64.dlt, Ordered.ordLt, word64 h, word64 g]

theorem dle_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.dle a b = Math64.dle a' b' := by
  simp only [Math64.dle, Ordered.ordLe, word64 h, word64 g]

theorem deq_eq (h : Tag.d.Same a a') (g : Tag.d.Same b b') :
    Math64.deq a b = Math64.deq a' b' := by
  simp only [Math64.deq, Ordered.ordEq, word64 h, word64 g]

theorem flt_eq (h : Same32 p p') (g : Same32 q q') : flt p q = flt p' q' := by
  simp only [MathCore.flt, Ordered.ordLt, word32 h, word32 g]

theorem fle_eq (h : Same32 p p') (g : Same32 q q') : fle p q = fle p' q' := by
  simp only [MathCore.fle, Ordered.ordLe, word32 h, word32 g]

theorem feq_eq (h : Same32 p p') (g : Same32 q q') : feq p q = feq p' q' := by
  simp only [MathCore.feq, Ordered.ordEq, word32 h, word32 g]

/-! Conversions to an integer. A number outside of the range and a NaN give a fixed word. -/

theorem d2iX_eq (k : Nat) (h : Tag.d.Same a a') :
    (Un.d2iX k).eval a = (Un.d2iX k).eval a' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [Un.eval, toX, finiteD_nan h, finiteD_nan g, Bool.false_and, Bool.cond_false]

theorem d2iA_eq (k : Nat) (h : Tag.d.Same a a') :
    (Un.d2iA k).eval a = (Un.d2iA k).eval a' := by
  rcases h with rfl | ⟨h, g⟩
  · rfl
  · simp only [Un.eval, toA, h, g, Bool.cond_true]

theorem s2iX_eq (k : Nat) (h : Same32 (lo a) (lo a')) :
    (Un.s2iX k).eval a = (Un.s2iX k).eval a' := by
  rcases h with h | ⟨h, g⟩
  · simp only [Un.eval, h]
  · simp only [Un.eval, toX, finiteS_nan h, finiteS_nan g, Bool.false_and, Bool.cond_false]

theorem s2iA_eq (k : Nat) (h : Same32 (lo a) (lo a')) :
    (Un.s2iA k).eval a = (Un.s2iA k).eval a' := by
  rcases h with h | ⟨h, g⟩
  · have e : ∀ u : W64, u.getLsbD 31 = (lo u).getLsbD 31 := fun u => by
      simp [lo]
    simp only [Un.eval, h, e]
  · simp only [Un.eval, toA, h, g, Bool.cond_true]

/-! Operations that depend on the low half -/

theorem low_setWidth {k : Nat} (h : lo x = lo v) (le : k ≤ 32) :
    x.setWidth k = v.setWidth k := by
  have e : ∀ u : W64, u.setWidth k = (lo u).setWidth k := fun u =>
    (BitVec.setWidth_setWidth_of_le u le).symm
  rw [e x, e v, h]

theorem low_mod {k : Nat} (h : lo x = lo v) (le : k ≤ 32) :
    x.toNat % 2^k = v.toNat % 2^k := by
  rw [← BitVec.toNat_setWidth, ← BitVec.toNat_setWidth, low_setWidth h le]

theorem Un.low_eq {o : Un} (l : Un.low o = true) (h : lo x = lo v) : o.eval x = o.eval v := by
  cases o <;> first | exact absurd l Bool.false_ne_true | skip
  all_goals
    have le := Nat.le_of_ble_eq_true l
    simp only [Un.eval, low_setWidth h le, low_mod h le]

theorem Un.eval_arg {x v : W64} : ∀ {o : Un}, (Tag.of o.arg).Same x v →
    (Tag.of o.res).Same (o.eval x) (o.eval v)
  | .zext _, h | .sext _, h | .clz _, h | .ctz _, h | .rbit _, h | .i2d _, h | .u2d _, h
  | .i2s _, h | .u2s _, h => congrArg _ h
  | .dneg, h => dneg_same h
  | .dabs, h => dabs_same h
  | .dsqrt, h => .inl (dsqrt_eq h)
  | .drint, h => .inl (dintegral_eq (nearestInt · (2^1074)) h)
  | .dfloor, h => .inl (dintegral_eq (· / 2^1074) h)
  | .dceil, h => .inl (dintegral_eq (fun n => -((-n) / 2^1074)) h)
  | .dtrunc, h => .inl (dintegral_eq (·.tdiv (2^1074)) h)
  | .sneg, h => up_same (fneg_same h)
  | .sabs, h => up_same (fabsf_same h)
  | .ssqrt, h => up_same (.inl (sqrtf_eq h))
  | .srint, h => up_same (.inl (integral_eq (nearestInt · (2^149)) h))
  | .sfloor, h => up_same (.inl (integral_eq (· / 2^149) h))
  | .sceil, h => up_same (.inl (integral_eq (fun n => -((-n) / 2^149)) h))
  | .strunc, h => up_same (.inl (integral_eq (·.tdiv (2^149)) h))
  | .s2d, h => .inl (f2d_eq h)
  | .d2s, h => up_same (.inl (d2f_eq h))
  | .d2iX k, h => d2iX_eq k h
  | .s2iX k, h => s2iX_eq k h
  | .d2iA k, h => d2iA_eq k h
  | .s2iA k, h => s2iA_eq k h

/-- The results for a register and for its value are related. -/
theorem Un.eval_same {o : Un} (h : (cond (Un.low o) .half (Tag.of o.arg)).Same x v) :
    (Tag.of o.res).Same (o.eval x) (o.eval v) := by
  cases l : Un.low o
  · rw [l] at h
    exact eval_arg h
  · rw [l] at h
    exact .of_eq _ (low_eq l h)

theorem Bi.run_same (E : Env) (t : Nat) (o : Bi) (x y : W64) :
    (Tag.of o.res).Same (o.run E t x y) (o.eval x y) := pick_same _ _ _

theorem Bi.eval_same {x v y w : W64} : ∀ {o : Bi}, (Tag.of o.arg).Same x v →
    (Tag.of o.arg).Same y w → (Tag.of o.res).Same (o.eval x y) (o.eval v w)
  | .add, h, g | .sub, h, g | .mul, h, g | .mulhu, h, g | .mulhs, h, g | .and, h, g | .or, h, g
  | .xor, h, g | .shl, h, g | .shr, h, g | .sar, h, g | .eq, h, g | .ult, h, g
  | .slt, h, g => congr (congrArg _ h) g
  | .dadd, h, g => .inl (dadd_eq h g)
  | .dsub, h, g => .inl (dsub_eq h g)
  | .dmul, h, g => .inl (dmul_eq h g)
  | .ddiv, h, g => .inl (ddiv_eq h g)
  | .dlt, h, g => congrArg bit64 (dlt_eq h g)
  | .dle, h, g => congrArg bit64 (dle_eq h g)
  | .deq, h, g => congrArg bit64 (deq_eq h g)
  | .duno, h, g => congrArg bit64 (congr (congrArg or (isNaN64_eq h)) (isNaN64_eq g))
  | .sadd, h, g => up_same (.inl (fadd_eq h g))
  | .ssub, h, g => up_same (.inl (fsub_eq h g))
  | .smul, h, g => up_same (.inl (fmul_eq h g))
  | .sdiv, h, g => up_same (.inl (fdiv_eq h g))
  | .slts, h, g => congrArg bit64 (flt_eq h g)
  | .sles, h, g => congrArg bit64 (fle_eq h g)
  | .seqs, h, g => congrArg bit64 (feq_eq h g)
  | .suno, h, g => congrArg bit64 (congr (congrArg or (isNaN32_eq h)) (isNaN32_eq g))

theorem Tr.run_same (E : Env) (t : Nat) (o : Tr) (x y z : W64) :
    (Tag.of o.res).Same (o.run E t x y z) (o.eval x y z) := pick_same _ _ _

theorem Tr.eval_same {x v y w z u : W64} : ∀ {o : Tr}, (Tag.of o.arg).Same x v →
    (Tag.of o.arg).Same y w → (Tag.of o.arg).Same z u →
    (Tag.of o.res).Same (o.eval x y z) (o.eval v w u)
  | .sel, h, g, k | .carry, h, g, k | .borrow, h, g, k | .quot, h, g, k
  | .rem, h, g, k => congr (congr (congrArg _ h) g) k
  | .dfma, h, g, k => .inl (dfma_eq h g k)
  | .sfma, h, g, k => up_same (.inl (fmaf_eq h g k))

/-! Bounds on the results -/

theorem lt_bitsOf (n : Nat) : n < 2^bitsOf n := by
  unfold bitsOf
  cases e : Nat.beq n 0
  · exact Nat.lt_log2_self
  · rw [Nat.eq_of_beq_eq_true e]
    exact Nat.one_pos

theorem lt_min {n i j : Nat} (h : n < 2^i) (g : n < 2^j) : n < 2^min' i j := by
  unfold min'
  cases Nat.ble i j
  · exact g
  · exact h

theorem max'_le {i j : Nat} : i ≤ max' i j ∧ j ≤ max' i j := by
  unfold max'
  cases e : Nat.ble i j
  · have : ¬ i ≤ j := fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e
    exact ⟨Nat.le_refl _, Nat.le_of_lt (Nat.lt_of_not_le this)⟩
  · exact ⟨Nat.le_of_ble_eq_true e, Nat.le_refl _⟩

theorem lt_pow {n i j : Nat} (h : n < 2^i) (le : i ≤ j) : n < 2^j :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)

theorem ofNat_lt {n k : Nat} (h : n < k) : (BitVec.ofNat 64 n).toNat < k :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem bit64_lt (b : Bool) : (bit64 b).toNat < 2^1 := by cases b <;> decide

theorem reverse_lt (n : Nat) : ∀ k, reverse n k < 2^k
  | 0 => Nat.one_pos
  | k+1 => by
    have := reverse_lt n k
    simp only [reverse, Nat.pow_succ]
    omega

/-- The two ways to write a converted integer. -/
theorem ofInt_lt (k : Nat) (n : Int) : ((BitVec.ofInt k n).setWidth 64).toNat < 2^k := by
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

theorem toX_lt (k : Nat) (b : Bool) (n : Int) : (toX k b n).toNat < 2^max' k 1 := by
  unfold toX
  cases b && fits k n
  · exact ofNat_lt (Nat.pow_lt_pow_right (by decide) (by have := @max'_le k 1; omega))
  · exact lt_pow (ofInt_lt k n) max'_le.1

theorem toA_lt (k : Nat) (b c d : Bool) (n : Int) : (toA k b c d n).toNat < 2^max' k 1 := by
  have lt : 2^(k-1) < 2^max' k 1 :=
    Nat.pow_lt_pow_right (by decide) (by have := @max'_le k 1; omega)
  unfold toA
  cases b
  · cases c && fits k n
    · cases cond c (decide (n < 0)) d
      · exact ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt)
      · exact ofNat_lt lt
    · exact lt_pow (ofInt_lt k n) max'_le.1
  · exact Nat.pow_pos (by decide)

theorem zext_toNat (k : Nat) (v : W64) : ((Un.zext k).eval v).toNat = v.toNat % 2^k := by
  simp only [Un.eval, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt)

theorem zext_lt {k i : Nat} (h : v.toNat < 2^i) :
    ((Un.zext k).eval v).toNat < 2^min' k i := by
  rw [zext_toNat]
  exact lt_min (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

theorem ctz_le (m k : Nat) : ((List.range k).find? m.testBit).getD k ≤ k := by
  cases e : (List.range k).find? m.testBit with
  | none => exact Nat.le_refl _
  | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some e))

theorem Un.bits_sound {v : W64} {i : Nat} (h : v.toNat < 2^i) :
    ∀ o : Un, (o.eval v).toNat < 2^Un.bits o i
  | .zext _ => zext_lt h
  | .clz k => by
    simp only [Un.eval, Un.bits]
    cases Nat.beq (v.toNat % 2^k) 0
    · exact ofNat_lt (Nat.lt_of_le_of_lt (by omega) (lt_bitsOf k))
    · exact ofNat_lt (lt_bitsOf k)
  | .ctz k => ofNat_lt (Nat.lt_of_le_of_lt (ctz_le _ k) (lt_bitsOf k))
  | .rbit k => ofNat_lt (reverse_lt _ k)
  | .sneg | .sabs | .ssqrt | .srint | .sfloor | .sceil | .strunc | .d2s | .i2s _
  | .u2s _ => up_lt _
  | .d2iX k | .s2iX k => toX_lt k _ _
  | .d2iA k | .s2iA k => toA_lt k _ _ _ _
  | .sext _ | .dneg | .dabs | .dsqrt | .drint | .dfloor | .dceil | .dtrunc | .s2d | .i2d _
  | .u2d _ => BitVec.isLt _

/-- `j` is the second operand if it is a constant. -/
theorem shr_lt {v w : W64} {i : Nat} (h : v.toNat < 2^i) (j : Nat)
    (e : w.toNat % 64 = j % 64) : ((Bi.shr).eval v w).toNat < 2^(i - j % 64) := by
  simp only [Bi.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  by_cases le : j % 64 ≤ i
  · apply Nat.div_lt_of_lt_mul
    rwa [← Nat.pow_add, Nat.add_sub_cancel' le]
  · have : i < j % 64 := Nat.lt_of_not_le le
    rw [Nat.div_eq_of_lt (Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) this))]
    exact Nat.pow_pos (by decide)

theorem Bi.bits_sound {B : W64} {ρ : Defs} {a b : SV} (h : (a.val.eval B ρ).toNat < 2^a.bits)
    (g : (b.val.eval B ρ).toNat < 2^b.bits) : ∀ o : Bi,
    (o.eval (a.val.eval B ρ) (b.val.eval B ρ)).toNat < 2^Bi.bits o a b
  | .and => lt_min (Nat.lt_of_le_of_lt Nat.and_le_left h) (Nat.lt_of_le_of_lt Nat.and_le_right g)
  | .or => Nat.or_lt_two_pow (lt_pow h max'_le.1) (lt_pow g max'_le.2)
  | .xor => Nat.xor_lt_two_pow (lt_pow h max'_le.1) (lt_pow g max'_le.2)
  | .shr => by
    cases e : b.val with
    | const j =>
      simp only [Bi.bits, e]
      refine shr_lt h j ?_
      simp only [Val.eval, BitVec.toNat_ofNat]
      omega
    | _ =>
      simp only [Bi.bits, e]
      exact lt_pow (shr_lt h _ rfl) (Nat.sub_le _ _)
  | .eq | .ult | .slt | .dlt | .dle | .deq | .duno | .slts | .sles | .seqs | .suno => bit64_lt _
  | .sadd | .ssub | .smul | .sdiv => up_lt _
  | .add | .sub | .mul | .mulhu | .mulhs | .shl | .sar | .dadd | .dsub | .dmul
  | .ddiv => BitVec.isLt _

/-- A carry of two words and a third operand of at most `i` bits. -/
theorem carry_lt {u v w : W64} {i : Nat} (h : w.toNat < 2^i) :
    ((Tr.carry).eval u v w).toNat < 2^(cond (Nat.ble i 1) 1 2) := by
  have := u.isLt
  have := v.isLt
  have := w.isLt
  cases e : Nat.ble i 1
  · exact ofNat_lt (by simp only [Bool.cond_false]; omega)
  · have := lt_pow h (Nat.le_of_ble_eq_true e)
    exact ofNat_lt (by simp only [Bool.cond_true]; omega)

/-! Changes of the sign of a binary32 number, on the whole word -/

theorem lo_xor (x y : W64) : lo (x ^^^ y) = lo x ^^^ lo y := BitVec.setWidth_xor ..
theorem lo_and (x y : W64) : lo (x &&& y) = lo x &&& lo y := BitVec.setWidth_and ..

theorem lo_eq {y : W64} {i : Nat} (h : y.toNat % 2^32 = i) : lo y = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end AsIf.Machine.Sym
