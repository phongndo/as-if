import AsIf.MathCore.Compare
import AsIf.Float.Real32
import AsIf.Float.Program

/-!
Facts for a hand-written error analysis: ordered comparisons, words of a binade, and each
operation with a relative error bound. Nothing here depends on one function.
-/

namespace AsIf.MathCore
open Grid Fused EFT EFT.Lane EFT.Product Ordered Real32 Model

private theorem ranks {a b : W} (ha : finite a) (hb : finite b) :
    0 < word F a.toNat ∧ (word F a.toNat < word F b.toNat ↔ val a < val b) ∧
      (word F a.toNat = word F b.toNat ↔ val a = val b) := by
  have la := a.isLt
  have lb := b.isLt
  have fa : a.toNat % 2^31 < 0x7f800000 := by
    have := ha; unfold finite at this; rwa [F_sign, F_inf] at this
  have fb : b.toNat % 2^31 < 0x7f800000 := by
    have := hb; unfold finite at this; rwa [F_sign, F_inf] at this
  have wa := word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  have wb := word_of_nonnan F (d := b.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  rw [wa, wb, val_signed, val_signed]
  unfold signed zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  generalize b.toNat % 2^31 = n at *
  have mn := value_le (i := m) (j := n)
  have nm := value_le (i := n) (j := m)
  have m0 := value_le (i := m) (j := 0)
  have n0 := value_le (i := n) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at m0 n0
  by_cases ga : 2^31 ≤ a.toNat <;> by_cases gb : 2^31 ≤ b.toNat <;>
    simp only [ga, gb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- `<` on finite words compares their values. -/
theorem flt_iff {a b : W} (ha : finite a) (hb : finite b) : flt a b = true ↔ val a < val b := by
  have := ranks ha hb
  unfold flt ordLt
  rw [decide_eq_true_eq]
  omega

/-- `==` on finite words compares their values. -/
theorem feq_iff {a b : W} (ha : finite a) (hb : finite b) : feq a b = true ↔ val a = val b := by
  have := ranks ha hb
  unfold feq ordEq
  rw [decide_eq_true_eq]
  omega

theorem flt_eq {a b : W} (ha : finite a) (hb : finite b) : flt a b = decide (val a < val b) := by
  rw [Bool.eq_iff_iff, flt_iff ha hb, decide_eq_true_eq]

theorem feq_eq {a b : W} (ha : finite a) (hb : finite b) : feq a b = decide (val a = val b) := by
  rw [Bool.eq_iff_iff, feq_iff ha hb, decide_eq_true_eq]

/-! Words of one binade. -/

/-- `k` is the exponent field minus one. The significand `2^24` stands for the next power of two. -/
theorem value_at {k m : Nat} (lo : 2^23 ≤ m) (hi : m ≤ 2^24) : value F.n (k*2^23+m) = m*2^k := by
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · rw [value_fields (by omega), show (k*2^23+m)/2^23 - 1 = k by omega,
      show 2^23 + (k*2^23+m)%2^23 = m by omega]
  · rw [value_fields (by omega), show (k*2^23+2^24)/2^23 - 1 = k+1 by omega,
      show 2^23 + (k*2^23+2^24)%2^23 = 2^23 by omega, Nat.pow_succ]
    omega

/-- The value of a word without a sign, from its code. -/
theorem of_code {c : Nat} (h : c < 0x7f800000) : finite (BitVec.ofNat 32 c) ∧
    val (BitVec.ofNat 32 c) = value F.n c ∧ (BitVec.ofNat 32 c).toNat = c := by
  have t : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, t⟩
  · unfold finite; rw [t, F_sign, F_inf]; omega
  · rw [val_signed, t, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

theorem rv_code {k m : Nat} (lo : 2^23 ≤ m) (hi : m ≤ 2^24) (hk : k ≤ 252) :
    finite (BitVec.ofNat 32 (k*2^23+m)) ∧ (BitVec.ofNat 32 (k*2^23+m)).toNat = k*2^23+m ∧
      rv (BitVec.ofNat 32 (k*2^23+m)) = ((m*2^k : Nat) : Rat)/2^149 := by
  have h := of_code (c := k*2^23+m) (by omega)
  refine ⟨h.1, h.2.2, ?_⟩
  unfold rv
  rw [h.2.1, value_at lo hi]
  rfl

/-- The code of a rounded positive number lies between two codes. -/
theorem code_between {x : Int} {w : W} {b c : Nat} (h : RoundedWord x w) (fw : finite w)
    (hb : 0 < b) (hc : c < 0x7f800000) (lo : (2^149 : Int)*value F.n b ≤ x)
    (hi : 2*x < (2^149 : Int)*(value F.n c + value F.n (c+1))) : b ≤ w.toNat ∧ w.toNat ≤ c := by
  have r := h.spec fw
  have mag := r.mag
  have b0 := value_strict hb
  rw [show value F.n 0 = 0 by decide +kernel] at b0
  have p := r.pos (by omega)
  have code := val_code w
  rw [code.1] at mag
  have e := value_inj mag
  have ⟨_, cut⟩ := round_correct F (positive F) x.natAbs
  rw [e, F_inf] at cut
  have s : scale F = 2^149 := rfl
  rw [s] at cut
  have lt := w.isLt
  have up : ¬ c < w.toNat % 2^31 := by
    rw [cut c hc]
    unfold Above
    rw [← Nat.mul_add]
    omega
  have bc : b ≤ c := by
    apply Nat.le_of_not_lt
    intro lt
    have := value_le.mpr (show c+1 ≤ b from lt)
    have := value_strict (show c < c+1 by omega)
    omega
  have dn : b ≤ w.toNat % 2^31 := by
    have := (cut (b-1) (by omega)).mpr (by
      unfold Above
      rw [show b-1+1 = b by omega]
      have := value_strict (show b-1 < b by omega)
      left; omega)
    omega
  have : w.toNat < 2^31 := by
    apply Nat.lt_of_not_le
    intro g
    have n := code.2.2 g
    have z : (val w).natAbs = 0 := by omega
    rw [code.1, show 0 = value F.n 0 by decide +kernel] at z
    have := value_inj z
    omega
  omega

/-- A word rounded to nearest from `x ≥ 0` lies between the midpoints around its code `c`. -/
theorem code_near {x : Int} {w : W} (h : RoundedWord x w) (fw : finite w) (x0 : 0 ≤ x) {c : Nat}
    (c0 : 0 < c) (hc : c + 1 < 0x7f800000) (hw : w.toNat = c) :
    (2^149 : Int)*(value F.n (c-1) + value F.n c) ≤ 2*x ∧
      2*x ≤ (2^149 : Int)*(value F.n c + value F.n (c+1)) := by
  have r := h.spec fw
  have mag := r.mag
  have code := val_code w
  rw [code.1, hw, Nat.mod_eq_of_lt (by omega)] at mag
  have e := value_inj mag
  have ⟨_, cut⟩ := round_correct F (positive F) x.natAbs
  rw [e, F_inf] at cut
  have s : scale F = 2^149 := rfl
  rw [s] at cut
  have below := (cut (c-1) (by omega)).mp (by omega)
  have above := mt (cut c (by omega)).mpr (Nat.lt_irrefl c)
  unfold Above at below above
  rw [show c-1+1 = c by omega] at below
  have ax : (x.natAbs : Int) = x := Int.natAbs_of_nonneg x0
  rw [← ax]
  generalize x.natAbs = X at *
  constructor
  · have : 2^149*value F.n (c-1) + 2^149*value F.n c ≤ 2*X := by
      rcases below with b | b
      · exact Nat.le_of_lt b
      · exact Nat.le_of_eq b.1
    rw [← Nat.mul_add] at this
    exact_mod_cast this
  · have : 2*X ≤ 2^149*value F.n c + 2^149*value F.n (c+1) :=
      Nat.le_of_not_lt fun lt => above (.inl lt)
    rw [← Nat.mul_add] at this
    exact_mod_cast this

/-- `code_between` with the bounds in rationals. -/
theorem code_rat {x : Int} {w : W} (h : RoundedWord x w) (fw : finite w) {b c : Nat} (hb : 0 < b)
    (hc : c < 0x7f800000) (lo : (value F.n b : Rat)*2^149 ≤ x)
    (hi : 2*(x:Rat) < ((value F.n c : Rat) + value F.n (c+1))*2^149) : b ≤ w.toNat ∧ w.toNat ≤ c := by
  refine code_between h fw hb hc ?_ ?_
  · apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat]
    grind
  · apply Rat.intCast_lt_intCast.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_add, Rat.intCast_natCast,
      Rat.intCast_natCast, Rat.intCast_ofNat]
    grind

/-- `code_near` in rationals. -/
theorem near_rat {x : Int} {w : W} (h : RoundedWord x w) (fw : finite w) (x0 : 0 ≤ x) {c : Nat}
    (c0 : 0 < c) (hc : c + 1 < 0x7f800000) (hw : w.toNat = c) :
    ((value F.n (c-1) : Rat) + value F.n c)*2^149 ≤ 2*(x:Rat) ∧
      2*(x:Rat) ≤ ((value F.n c : Rat) + value F.n (c+1))*2^149 := by
  have h := code_near h fw x0 c0 hc hw
  have a := Rat.intCast_le_intCast.mpr h.1
  have b := Rat.intCast_le_intCast.mpr h.2
  rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_add, Rat.intCast_natCast,
    Rat.intCast_natCast, Rat.intCast_ofNat] at a b
  constructor <;> grind

/-! Operations with a relative error. `B` bounds the exact result and may be a variable. -/

/-- Slightly more than `2^-24`. -/
def eps : Rat := 65537/2^40

variable {a b c : W} {B t v : Rat}

theorem close_eps (h : Close t v B) (lo : 1/2^90 ≤ B) : Within (v - t) (B*eps) := by
  have : u*B + tiny ≤ B*eps := by
    have : (0:Rat) ≤ (eps - u)*(B - 1/2^90) := Rat.mul_nonneg (by decide +kernel) (by grind)
    have : tiny ≤ (eps - u)*(1/2^90) := by decide +kernel
    grind
  unfold Close at h
  constructor <;> grind

theorem add_eps (ha : finite a) (hb : finite b) (lo : 1/2^90 ≤ B) (hi : B ≤ 2^100)
    (h : Within (rv a + rv b) B) :
    finite (fadd a b) ∧ Within (rv (fadd a b) - (rv a + rv b)) (B*eps) :=
  have c := add_close ha hb hi h.1 h.2
  ⟨c.1, close_eps c.2 lo⟩

theorem sub_eps (ha : finite a) (hb : finite b) (lo : 1/2^90 ≤ B) (hi : B ≤ 2^100)
    (h : Within (rv a - rv b) B) :
    finite (fsub a b) ∧ Within (rv (fsub a b) - (rv a - rv b)) (B*eps) :=
  have c := sub_close ha hb hi h.1 h.2
  ⟨c.1, close_eps c.2 lo⟩

theorem mul_eps (ha : finite a) (hb : finite b) (lo : 1/2^90 ≤ B) (hi : B ≤ 2^100)
    (h : Within (rv a * rv b) B) :
    finite (fmul a b) ∧ Within (rv (fmul a b) - rv a * rv b) (B*eps) :=
  have c := mul_close ha hb hi h.1 h.2
  ⟨c.1, close_eps c.2 lo⟩

theorem fused_eps (ha : finite a) (hb : finite b) (hc : finite c) (lo : 1/2^90 ≤ B)
    (hi : B ≤ 2^100) (h : Within (rv a * rv b + rv c) B) :
    finite (fmaf a b c) ∧ Within (rv (fmaf a b c) - (rv a * rv b + rv c)) (B*eps) :=
  have c := fused_close ha hb hc hi h.1 h.2
  ⟨c.1, close_eps c.2 lo⟩

theorem neg_eps (ha : finite a) : finite (fneg a) ∧ rv (fneg a) = -rv a := ⟨finite_neg ha, rv_neg a⟩

/-- The error of a product, which the C code gets from a second operation. -/
theorem prod_eps (ha : finite a) (hb : finite b) (la : 1/2^40 ≤ rv a) (lb : 1/2^40 ≤ rv b)
    (lo : 1/2^90 ≤ B) (hi : B ≤ 2^100) (h : Within (rv a * rv b) B) :
    let p := fmul a b
    let e := fmaf a b (fneg p)
    finite p ∧ finite e ∧ rv e = rv a * rv b - rv p ∧ Within (rv e) (B*eps) := by
  have c := mul_eps ha hb lo hi h
  have e := Program.prodError_exact ha hb c.1 la lb
  refine ⟨c.1, e.1, e.2, ?_⟩
  change Within (rv (prodError a b)) _
  rw [e.2]
  have := c.2
  change Within (rv (EFT.Lane.mul a b) - _) _ at this
  constructor <;> unfold Within at this <;> grind

theorem rv_lt {a b : W} : rv a < rv b ↔ val a < val b := by
  have p : (0:Rat) < 1/2^149 := by decide +kernel
  unfold rv
  constructor
  · intro h
    apply Rat.intCast_lt_intCast.mp
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
    grind
  · intro h
    have := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h) p
    grind

theorem rv_eq {a b : W} : rv a = rv b ↔ val a = val b := by
  constructor
  · intro h
    have x := mt (rv_lt (a := a) (b := b)).mpr (by grind)
    have y := mt (rv_lt (a := b) (b := a)).mpr (by grind)
    omega
  · intro h; unfold rv; rw [h]

theorem rv_pos {a : W} : 0 < rv a ↔ 0 < val a := by
  have := rv_lt (a := 0#32) (b := a)
  rwa [show rv 0#32 = 0 by decide +kernel, show val 0#32 = 0 by decide +kernel] at this

theorem rv_negative {a : W} : rv a < 0 ↔ val a < 0 := by
  have := rv_lt (a := a) (b := 0#32)
  rwa [show rv 0#32 = 0 by decide +kernel, show val 0#32 = 0 by decide +kernel] at this

/-- A sum that is not tiny keeps its sign. -/
theorem add_sign (ha : finite a) (hb : finite b) (h : Within (rv a + rv b) 1) :
    finite (fadd a b) ∧ (1/2^90 ≤ rv a + rv b → 0 < val (fadd a b)) ∧
      (rv a + rv b ≤ -(1/2^90) → val (fadd a b) < 0) := by
  refine ⟨(add_eps ha hb (by decide +kernel) (by decide +kernel) h).1, fun p => ?_, fun p => ?_⟩
  · have := (add_eps ha hb p (Rat.le_trans h.2 (by decide +kernel)) (by constructor <;> grind)).2
    have e : (0:Rat) < 1 - eps := by decide +kernel
    have := Rat.mul_pos (show 0 < rv a + rv b by grind) e
    rw [← rv_pos]
    unfold Within at *
    grind
  · have := (add_eps ha hb (B := -(rv a + rv b)) (by grind)
      (Rat.le_trans (by have := h.1; grind) (show (1:Rat) ≤ 2^100 by decide +kernel))
      (by constructor <;> grind)).2
    have e : (0:Rat) < 1 - eps := by decide +kernel
    have := Rat.mul_pos (show 0 < -(rv a + rv b) by grind) e
    rw [← rv_negative]
    unfold Within at *
    grind

/-- Subtracting 1 from a number in `[1/2, 2]` is exact. -/
theorem sub_one {q : W} (fq : finite q) (lo : 1/2 ≤ rv q) (hi : rv q ≤ 2) :
    finite (fsub q 0x3f800000#32) ∧ rv (fsub q 0x3f800000#32) = rv q - 1 := by
  have one : val 0x3f800000#32 = 2^149 := by decide +kernel
  have f1 : finite 0x3f800000#32 := by unfold finite; decide
  have lo : (2^148 : Int) ≤ val q := by
    apply Rat.intCast_le_intCast.mp
    unfold rv at lo; push_cast; grind
  have hi : val q ≤ 2^150 := by
    apply Rat.intCast_le_intCast.mp
    unfold rv at hi; push_cast; grind
  obtain ⟨m, s, e, m24, m23, s253⟩ := mantissa fq
  have s125 : 125 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have p : 2^s ≤ 2^124 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show m ≤ 2^24-1 by omega) p
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le s125
  obtain ⟨n, hn⟩ : ∃ n : Nat, (val q).natAbs = n*2^125 := ⟨m*2^d, by
    rw [e, Nat.pow_add]; ac_rfl⟩
  have fit : Fits F (val q - val 0x3f800000#32) := by
    rw [one]
    exact fits_of (n-2^24 + (2^24-n)) 125 (by omega) (by omega) (by decide)
  have r := sub_result fq f1
  have ⟨f, v⟩ := r.exact fit
  refine ⟨f, ?_⟩
  change rv (EFT.Lane.sub q _) = _
  unfold rv
  rw [v, one]
  push_cast
  grind

end AsIf.MathCore
