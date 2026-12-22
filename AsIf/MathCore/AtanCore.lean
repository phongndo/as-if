import AsIf.MathCore.AtanBounds
import AsIf.MathCore.AtanDiv
import AsIf.MathCore.SincosNear

/-!
The error of the arctangent core. For a pair `t` in `[2^-40, 1]` the core returns
`entry n + u*atanHalf(u^2)`, where `u` is close to `(t - n/8)/(1 + t*n/8)`.
-/

namespace AsIf.Atan
open MathCore Stage Program EFT.Lane Real32 Model Sincos Alg

set_option exponentiation.threshold 500

variable {t q : DF} {n : Nat} {h : W}

/-! ### The table index -/

theorem mul8 {x : W} (fx : finite x) (small : (val x).natAbs ≤ 2^170) :
    finite (fmul x 0x41000000#32) ∧ val (fmul x 0x41000000#32) = val x*8 := by
  have f8 : finite (0x41000000#32 : W) := by unfold finite; decide +kernel
  obtain ⟨m, s, e, hm, norm, -⟩ := mantissa fx
  have s252 : s + 3 ≤ 252 := by
    rcases norm with z | big
    · omega
    · apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_le_mul big (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 249 ≤ s by omega))
      omega
  refine EFT.Lane.mul_exact fx f8 (y := val x*8) ?_ (fits_of m (s+3) ?_ (Nat.le_of_lt hm) s252)
  · rw [show val 0x41000000#32 = 8*2^149 by decide +kernel, Int.mul_assoc]
  · rw [Int.natAbs_mul, e, Nat.pow_add, ← Nat.mul_assoc]; rfl

/-- What the core needs to know about the index `n`. -/
structure Index (h : W) (n : Nat) : Prop where
  bound : n ≤ 8
  index : index h = BitVec.ofNat 32 n
  zero : n = 0 → val h ≤ 2^145
  pos : n ≠ 0 → 2^145 < val h
  cell : n ≠ 0 → In (cell n) (rv h)

theorem index_spec (fh : finite h) (lo : 0 < val h) (hi : val h * 2^11 ≤ 2^160+2^140) :
    ∃ n, Index h n := by
  by_cases tie : val h = 2^145
  · have w : h = 0x3d800000#32 := by
      have c := val_code h
      have l := h.isLt
      apply BitVec.eq_of_toNat_eq
      have : h.toNat % 2^31 = 0x3d800000 := value_inj (by
        rw [← c.1, tie]; decide +kernel)
      have := c.2.2
      change h.toNat = 0x3d800000
      omega
    exact ⟨0, by omega, by rw [w]; decide +kernel, fun _ => by omega, fun n => absurd rfl n, fun n => absurd rfl n⟩
  · obtain ⟨f8, v8⟩ := mul8 fh (by omega)
    obtain ⟨n, -, -, ik, l, u⟩ := rint_spec f8 (by omega)
    rw [v8] at l u
    have n0 : 0 ≤ n := by omega
    have n8 : n ≤ 8 := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le n0
    refine ⟨k, by omega, ?_, fun z => by omega, fun z => by omega, fun z => ?_⟩
    · have all : ∀ k < 9, (let j : W := BitVec.ofInt 32 (k : Nat)
          let j := cond (BitVec.slt j 0#32) 0#32 j
          cond (BitVec.slt 8#32 j) 8#32 j) = BitVec.ofNat 32 k := by decide
      unfold Atan.index
      rw [ik]
      exact all k (by omega)
    · unfold Atan.cell center
      refine in_iff.mpr ?_
      omega

theorem node_check : ∀ n < 9, finite (node (BitVec.ofNat 32 n)) ∧
    val (node (BitVec.ofNat 32 n)) = (n*2^146 : Nat) ∧
    val (fneg (node (BitVec.ofNat 32 n))) = -(n*2^146 : Nat) ∧
    ((BitVec.ofNat 32 n == 0#32) = decide (n = 0)) ∧
    entry (BitVec.ofNat 32 n) = ⟨hiWord n, loWord n⟩ ∧ finite (hiWord n) ∧ finite (loWord n) := by
  have ok : ((List.range 9).all fun n => Nat.blt ((node (BitVec.ofNat 32 n)).toNat % F.sign) F.inf &&
    decide (val (node (BitVec.ofNat 32 n)) = (n*2^146 : Nat)) &&
    decide (val (fneg (node (BitVec.ofNat 32 n))) = -(n*2^146 : Nat)) &&
    decide ((BitVec.ofNat 32 n == 0#32) = decide (n = 0)) &&
    decide (entry (BitVec.ofNat 32 n) = ⟨hiWord n, loWord n⟩) &&
    Nat.blt ((hiWord n).toNat % F.sign) F.inf && Nat.blt ((loWord n).toNat % F.sign) F.inf) = true := by
    decide +kernel
  intro n hn
  have := List.all_eq_true.mp ok n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := this
  exact ⟨(finite_iff _).mpr a, b, c, d, e, (finite_iff _).mpr f, (finite_iff _).mpr g⟩

/-! ### Stages -/

theorem in_within {c : Int} {r : Nat} {x : Rat} (h : In (c, r) x) :
    Within (x - (c:Rat)/unit) ((r:Rat)/unit) := by
  have up := unit_pos
  unfold In Within at *
  dsimp only at h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

theorem in_within0 {r : Nat} {x : Rat} (h : In (0, r) x) : Within x ((r:Rat)/unit) := by
  have := in_within h
  rwa [show x - ((0:Int):Rat)/unit = x by rw [show ((0:Int):Rat) = 0 from rfl]; grind] at this

theorem in_of_within0 {r : Nat} {x : Rat} (h : Within x ((r:Rat)/unit)) : In (0, r) x := by
  have up := unit_pos
  unfold In Within at *
  dsimp only
  rw [show ((0:Int):Rat) = 0 from rfl]
  have a := Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt up)
  have b := Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt up)
  constructor <;> grind

theorem of_all {f : Nat → Bool} (ok : (List.range' 1 8).all f = true) (h : 1 ≤ n) (h' : n ≤ 8) :
    f n = true := List.all_eq_true.mp ok n (List.mem_range'_1.mpr (by omega))

/-- `t`, the word of its high part in the cell of `n`. -/
structure Cell (t : DF) (n : Nat) : Prop where
  one : 1 ≤ n
  eight : n ≤ 8
  fits : Fits t (cell n) (0, tLo n)

theorem old3 (p : List Op) {x0 x1 x2 : W} (i : Nat) (h : i < 3) :
    get (run p [x0, x1, x2]) i = get [x0, x1, x2] i := get_run p (l := [x0, x1, x2]) h

/-- `n/8`. -/
def frac (n : Nat) : Rat := (n:Rat)/8

theorem center_eq (n : Nat) : ((center n : Int) : Rat)/unit = frac n := by
  have e : ((2^157 : Nat) : Rat) = unit/8 := by decide +kernel
  have := unit_pos
  unfold center frac
  rw [Rat.intCast_natCast, Rat.natCast_mul, e]
  grind

theorem num_stage (c : Cell t n) : Fits (num t (node (BitVec.ofNat 32 n))) (0, mHi n) (0, mLo n) ∧
    In (0, mErr n) (sum (num t (node (BitVec.ofNat 32 n))) - (sum t - frac n)) := by
  obtain ⟨fk, -, vk, -⟩ := node_check n (by have := c.eight; omega)
  have fk := finite_neg fk
  generalize node (BitVec.ofNat 32 n) = k at *
  obtain ⟨x0, x1⟩ := t
  have ci : In (-center n, 0) (rv (fneg k)) := by
    refine in_iff.mpr ?_
    rw [vk]; unfold center; omega
  have a := analyze_sound (of_all num_check c.one c.eight) (ws := [x0, x1, fneg k])
    (finite_get (by simp [c.fits.fh, c.fits.fl]; exact fk)) ⟨c.fits.hi, c.fits.lo, ci, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run numOps [x0, x1, fneg k]) 0 = x0 := old3 _ 0 (by decide)
  have g1 : get (run numOps [x0, x1, fneg k]) 1 = x1 := old3 _ 1 (by decide)
  have g2 : get (run numOps [x0, x1, fneg k]) 2 = fneg k := old3 _ 2 (by decide)
  have e := num_run x0 x1 (fneg k)
  generalize run numOps [x0, x1, fneg k] = R at *
  rw [g0, g1, g2] at a
  unfold num
  rw [e]
  refine ⟨⟨a.1 6, a.1 8, a.2.1, a.2.2.1⟩, ?_⟩
  have r : rv (fneg k) = -frac n := by
    rw [← center_eq]
    unfold rv
    rw [vk]
    have : ((2^146 : Nat) : Rat)/2^149 = 1/8 := by decide +kernel
    have c := center_eq n
    rw [c]; unfold frac
    rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.natCast_mul]
    grind
  have := a.2.2.2.1
  rw [r] at this
  unfold Sincos.sum
  dsimp only
  rwa [show rv x0 + rv x1 - frac n = rv x0 + rv x1 + -frac n by grind]

theorem den_last (l : List W) (hl : l.length = 3) :
    get (run denOps l) 14 = fadd (get (run denOps l) 11) (get (run denOps l) 13) ∧
    get (run denOps l) 16 = fsub (get (run denOps l) 13)
      (fsub (get (run denOps l) 14) (get (run denOps l) 11)) ∧
    get (run denOps l) 15 = fsub (get (run denOps l) 14) (get (run denOps l) 11) := by
  have s := steps_run (p := denOps) (l := l) (by rw [hl]; decide)
  rw [hl] at s
  generalize run denOps l = R at *
  simp only [denOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s]

/-- The last normalization of a stage, from the bounds of its operands. -/
theorem normal_of_regs {R : List W} {a b s d l : Nat} {c : Int} {r e : Nat} (fin : ∀ i, finite (get R i))
    (e1 : get R s = fadd (get R a) (get R b)) (e2 : get R l = fsub (get R b) (fsub (get R s) (get R a)))
    (e3 : get R d = fsub (get R s) (get R a)) (ha : In (c, r) (rv (get R a)))
    (hb : In (0, e) (rv (get R b))) (dom : r + e < c.natAbs) :
    fadd (get R s) (get R l) = get R s := by
  have o := ordered_of ha hb dom
  have fa := fin a
  have fb := fin b
  have fs := fin s
  have fd := fin d
  have fl := fin l
  clear fin
  generalize get R a = a at *
  generalize get R b = b at *
  generalize get R s = s at *
  generalize get R d = d at *
  generalize get R l = l at *
  subst e3 e2 e1
  exact normal_of fa fb o fs fl fd

/-- The sizes that a kernel check gives for each index. -/
theorem sized (h : 1 ≤ n) (h' : n ≤ 8) :
    260*min (n*2^157 + 2^156 + 2^136) (2^160+2^140) ≤ tLo n*2^32 ∧ dBig n + dSmall n < (denCenter n).natAbs ∧
    oBig n + oSmall n < (val (hiWord n) * 2^11).natAbs ∧ 2^160 + dHi n ≤ (denCenter n).natAbs ∧
    mLo n*2^15 ≤ mHi n ∧ 2^140 ≤ mHi n ∧ mHi n ≤ 2^160 := by
  have := of_all size_check h h'
  simp only [sizes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := this
  exact ⟨a, b, c, d, e, f, g⟩

theorem den_stage (c : Cell t n) :
    Fits (den t (node (BitVec.ofNat 32 n))) (denCenter n, dHi n) (0, dLo n) ∧
    In (0, dErr n) (sum (den t (node (BitVec.ofNat 32 n))) - (1 + sum t*frac n)) ∧
    Low (den t (node (BitVec.ofNat 32 n))).hi (den t (node (BitVec.ofNat 32 n))).lo := by
  obtain ⟨fk, vk, -⟩ := node_check n (by have := c.eight; omega)
  generalize node (BitVec.ofNat 32 n) = k at *
  obtain ⟨x0, x1⟩ := t
  have ci : In (center n, 0) (rv k) := by
    refine in_iff.mpr ?_
    rw [vk]; unfold center; omega
  have a := analyze_sound (of_all den_check c.one c.eight) (ws := [x0, x1, k])
    (finite_get (by simp [c.fits.fh, c.fits.fl]; exact fk)) ⟨c.fits.hi, c.fits.lo, ci, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run denOps [x0, x1, k]) 0 = x0 := old3 _ 0 (by decide)
  have g1 : get (run denOps [x0, x1, k]) 1 = x1 := old3 _ 1 (by decide)
  have g2 : get (run denOps [x0, x1, k]) 2 = k := old3 _ 2 (by decide)
  have e := den_run x0 x1 k
  have z := den_last [x0, x1, k] rfl
  have sz := sized c.one c.eight
  generalize run denOps [x0, x1, k] = R at *
  rw [g0, g1, g2] at a
  rw [e]
  obtain ⟨fin, a14, a16, ae, a11, a13, -⟩ := a
  have nm := normal_of_regs (s := 14) (l := 16) fin z.1 z.2.1 z.2.2 a11 a13 sz.2.1
  refine ⟨⟨fin 14, fin 16, a14, a16⟩, ?_, low_of_normal (fin 14) (fin 16) nm ?_⟩
  · have r : rv k = frac n := by
      rw [← center_eq]
      unfold rv
      have c := center_eq n
      have : ((2^146 : Nat) : Rat)/2^149 = 1/8 := by decide +kernel
      rw [vk, c]; unfold frac
      rw [Rat.intCast_natCast, Rat.natCast_mul]
      grind
    rw [r, show ((2^160 : Int) : Rat)/unit = 1 by decide +kernel] at ae
    exact ae
  · have := in_iff.mp a14
    have := sz.2.2.2.1
    dsimp only
    omega

/-! ### The quotient -/

/-- `tan` of the difference between the arctangent of `T` and the table entry. -/
def quotient (n : Nat) (T : Rat) : Rat := (T - frac n)/(1 + T*frac n)

/-- The error of the division against the computed numerator and denominator. -/
def divErr (n : Nat) : Rat := (mHi n/unit)*25/2^48 + 31/10*u*(mLo n/unit)

def quotientOk (n : Nat) : Bool :=
  decide (divErr n + (1/16+1/2^20)*(dErr n/unit) + (mErr n : Rat)/unit ≤
    (uErr n : Rat)/unit*(1 + frac n*(frac n - 1/16 - 1/2^20))) &&
  decide (1/16 + 1/2^24 + (tLo n : Rat)/unit + divErr n + (dErr n : Rat)/unit + (mErr n : Rat)/unit ≤ 1/16 + 1/2^22) &&
  decide (101/100*u*(mHi n/unit) ≤ 1/2^27 ∧ (dLo n : Rat)/unit ≤ 1/2 ∧
    (mHi n : Rat)/unit + (mLo n : Rat)/unit + divErr n ≤ 1/2 ∧
    0 ≤ frac n ∧ 0 ≤ (dErr n:Rat)/unit ∧ 0 ≤ (mLo n:Rat)/unit ∧ 1/8 ≤ frac n ∧ frac n ≤ 1 ∧
    (tLo n : Rat)/unit ≤ 1/2^22)

theorem quotient_check : (List.range' 1 8).all quotientOk = true := by decide +kernel

/-- `|x| ≤ B` when `|x*d| ≤ c*B` for some `d ≥ c`. -/
theorem within_div {x d c B : Rat} (c0 : 0 < c) (cd : c ≤ d) (h : Within (x*d) (c*B)) : Within x B := by
  have B0 : 0 ≤ B := by
    apply Rat.le_of_mul_le_mul_left _ c0
    have := h.1; have := h.2; grind
  have g := Rat.mul_le_mul_of_nonneg_right cd B0
  have d0 : 0 < d := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_right _ d0
  · have := h.1; grind
  · have := h.2; grind

theorem quotient_stage (c : Cell t n) (t0 : 0 ≤ sum t)
    (tl : Within (sum t - frac n) (1/16 + 1/2^24 + (tLo n : Rat)/unit)) :
    let q := asif_df_div (num t (node (BitVec.ofNat 32 n))) (den t (node (BitVec.ofNat 32 n)))
    Fits q uHi uLo ∧ Within (sum q - quotient n (sum t)) ((uErr n : Rat)/unit) ∧
      1 ≤ 1 + sum t*frac n := by
  have ck := of_all quotient_check c.one c.eight
  simp only [quotientOk, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨k1, k2⟩, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := ck
  obtain ⟨-, -, -, z1, z2, z3, z4⟩ := sized c.one c.eight
  obtain ⟨fn, en⟩ := num_stage c
  obtain ⟨fd, ed, ld⟩ := den_stage c
  generalize num t (node (BitVec.ofNat 32 n)) = a at *
  generalize den t (node (BitVec.ofNat 32 n)) = b at *
  have up := unit_pos
  have dn : 0 ≤ denCenter n := Int.natCast_nonneg _
  have hi1 : 1 ≤ rv b.hi := by
    have := in_iff.mp fd.hi
    have : ((2^160 : Int) : Rat) ≤ ((val b.hi*2^11 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    apply Rat.le_of_mul_le_mul_right _ up
    have e : rv b.hi*unit = ((val b.hi*2^11 : Int) : Rat) := by unfold rv unit; push_cast; grind
    rw [e, Rat.one_mul, show unit = ((2^160 : Int) : Rat) by decide +kernel]
    exact this
  have hi2 : rv b.hi ≤ 2^45 := by
    have := in_iff.mp fd.hi
    have dc : (denCenter n : Int) ≤ 2^162 := by
      unfold denCenter
      have := Nat.mul_le_mul c.eight c.eight
      omega
    have : ((val b.hi*2^11 : Int) : Rat) ≤ ((2^163 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    apply Rat.le_of_mul_le_mul_right _ up
    have e : rv b.hi*unit = ((val b.hi*2^11 : Int) : Rat) := by unfold rv unit; push_cast; grind
    rw [e]
    exact Rat.le_trans this (by decide +kernel)
  have xl : (2^140 : Rat) ≤ mHi n := by exact_mod_cast z3
  have xh : (mHi n : Rat) ≤ 2^160 := by exact_mod_cast z4
  have lx : (mLo n : Rat)*2^15 ≤ mHi n := by exact_mod_cast z2
  have dv := div_wide (X := (mHi n : Rat)/unit) (L := (mLo n : Rat)/unit) fn.fh fn.fl fd.fh fd.fl
    (in_within0 fn.hi) (in_within0 fn.lo) k8
    (by unfold unit; grind) (by unfold unit; grind) (by unfold unit; grind)
    ⟨by grind, hi2⟩ hi1 ld
  dsimp only at dv ⊢
  generalize asif_df_div a b = q at *
  obtain ⟨f1, f2, dv, dl⟩ := dv
  have ed := in_within0 ed
  have en := in_within0 en
  have bl := in_within0 fd.lo
  have ah := in_within0 fn.hi
  have al := in_within0 fn.lo
  have sq : rv q.hi + rv q.lo = sum q := rfl
  have sa : rv a.hi + rv a.lo = sum a := rfl
  have sb : rv b.hi + rv b.lo = sum b := rfl
  rw [sq, sb, sa] at dv
  have Dv : Within (sum q*sum b - sum a) (divErr n) := by
    refine dv.mono ?_
    unfold divErr; grind
  -- A first bound for the quotient, then the product with the exact denominator.
  have b2 : 1/2 ≤ sum b := by unfold Within at bl; grind
  have rough : Within (sum q) 1 := by
    refine within_div (c := 1/2) (by decide +kernel) b2 ?_
    have : Within (sum a) ((mHi n : Rat)/unit + (mLo n : Rat)/unit) := by rw [← sa]; exact ah.add al
    unfold Within at *; constructor <;> grind
  have D1 : 1 ≤ 1 + sum t*frac n := by have := Rat.mul_nonneg t0 k6; grind
  have ex : sum q*(1 + sum t*frac n) - (sum t - frac n) = (sum q*sum b - sum a) +
      (sum a - (sum t - frac n)) - sum q*(sum b - (1 + sum t*frac n)) := by grind
  have p1 := rough.mul ed
  have s1 : Within (sum q) (1/16 + 1/2^22) := by
    have : Within (sum q*(1 + sum t*frac n)) (1*(1/16 + 1/2^22)) := by
      unfold Within at *; constructor <;> grind
    exact within_div (by decide +kernel) D1 this
  have p2 := (s1.mono (s := 1/16+1/2^20) (by decide +kernel)).mul ed
  have total : Within (sum q*(1 + sum t*frac n) - (sum t - frac n))
      ((uErr n : Rat)/unit*(1 + frac n*(frac n - 1/16 - 1/2^20))) := by
    refine Within.mono ?_ k1
    rw [ex]; unfold Within at *; constructor <;> grind
  have D2 : 1 + frac n*(frac n - 1/16 - 1/2^20) ≤ 1 + sum t*frac n := by
    have : frac n - 1/16 - 1/2^20 ≤ sum t := by
      unfold Within at tl; grind
    have := Rat.mul_le_mul_of_nonneg_left this k6
    grind
  have D3 : 0 < 1 + frac n*(frac n - 1/16 - 1/2^20) := by
    have := Rat.mul_le_mul_of_nonneg_left (show -(1/2) ≤ frac n - 1/16 - 1/2^20 by grind) k6
    grind
  have lo27 : Within (rv q.lo) (1/2^27) := by
    refine within_div (c := 1) (by decide +kernel) hi1 ?_
    rw [Rat.one_mul, Rat.mul_comm]
    exact dl.mono k3
  refine ⟨⟨f1, f2, ?_, ?_⟩, ?_, D1⟩
  · refine in_of_within0 (Within.mono ?_ (show (1/16 + 1/2^22 + 1/2^27 : Rat) ≤ (uHi.2 : Rat)/unit by decide +kernel))
    unfold Within at *; constructor <;> grind
  · exact in_of_within0 (lo27.mono (by decide +kernel))
  · refine within_div D3 D2 ?_
    rw [Rat.mul_comm (1 + _)]
    have : (sum q - quotient n (sum t))*(1 + sum t*frac n) =
        sum q*(1 + sum t*frac n) - (sum t - frac n) := by unfold quotient; grind
    rw [this]; exact total

/-! ### The series -/

theorem in_add {c : Int} {a b : Nat} {x y : Rat} (hx : In (c, a) x) (hy : In (0, b) y) :
    In (c, a+b) (x+y) := by
  unfold In at *
  have := Within.add hx hy
  have e : (x+y)*unit - (c:Rat) = x*unit - (c:Rat) + (y*unit - ((0:Int):Rat)) := by
    rw [show ((0:Int):Rat) = 0 from rfl]; grind
  dsimp only at *
  rw [e]; push_cast; exact this

theorem series_last (l : List W) (hl : l.length = 4) :
    get (run seriesOps l) 87 = fadd (get (run seriesOps l) 83) (get (run seriesOps l) 86) ∧
    get (run seriesOps l) 89 = fsub (get (run seriesOps l) 86)
      (fsub (get (run seriesOps l) 87) (get (run seriesOps l) 83)) ∧
    get (run seriesOps l) 88 = fsub (get (run seriesOps l) 87) (get (run seriesOps l) 83) := by
  have s := steps_run (p := seriesOps) (l := l) (by rw [hl]; decide)
  rw [hl] at s
  generalize run seriesOps l = R at *
  simp only [seriesOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s]

/-- `u*atanHalf(u^2)`, close to the arctangent of `u`. -/
def poly (x : Rat) : Rat := x*horner atanHalf (x*x)

/-- The series against the polynomial of the exact `q`, from the three checks. -/
theorem series_of {T T2 T3 : Nat} {b0 b1 b2 b3 o0 o1 e e2 r s : Range} {extra : List Claim}
    (h1 : analyze T2 squareOps [b0, b1]
      [(v 7, b2), (v 9, b3), (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), e2)] = true)
    (h2 : analyze T seriesOps [b0, b1, b2, b3] ((v 87, o0) :: (v 89, o1) ::
      (.sub (pair 87 89) (.mul (pair 0 1) (.poly atanHalf (pair 2 3))), e) :: extra) = true)
    (h3 : relate T3 [r, e2, e] [(seriesError, s)] = true) (hq : Fits q b0 b1) (hr : In r (sum q)) :
    Fits (series q (square q)) o0 o1 ∧ In s (sum (series q (square q)) - poly (sum q)) ∧
      ∃ R : List W, (∀ i, finite (get R i)) ∧ series q (square q) = ⟨get R 87, get R 89⟩ ∧
        (get R 87 = fadd (get R 83) (get R 86) ∧
          get R 89 = fsub (get R 86) (fsub (get R 87) (get R 83)) ∧
          get R 88 = fsub (get R 87) (get R 83)) ∧
        ∀ q ∈ extra, In q.2 (q.1.value fun i => rv (get R i)) := by
  obtain ⟨fs, es⟩ := square_stage h1 hq
  generalize square q = d at *
  obtain ⟨x0, x1⟩ := q
  obtain ⟨x2, x3⟩ := d
  have a := analyze_sound h2 (ws := [x0, x1, x2, x3])
    (finite_get (by simp [hq.fh, hq.fl, fs.fh, fs.fl])) ⟨hq.hi, hq.lo, fs.hi, fs.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run seriesOps [x0, x1, x2, x3]) 0 = x0 := old4 _ 0 (by decide)
  have g1 : get (run seriesOps [x0, x1, x2, x3]) 1 = x1 := old4 _ 1 (by decide)
  have g2 : get (run seriesOps [x0, x1, x2, x3]) 2 = x2 := old4 _ 2 (by decide)
  have g3 : get (run seriesOps [x0, x1, x2, x3]) 3 = x3 := old4 _ 3 (by decide)
  have z := series_last [x0, x1, x2, x3] rfl
  have eq := series_run x0 x1 x2 x3
  generalize run seriesOps [x0, x1, x2, x3] = R at *
  rw [g0, g1, g2, g3] at a
  obtain ⟨fin, a1, a2, a3, a4⟩ := a
  rw [eq]
  refine ⟨⟨fin 87, fin 89, a1, a2⟩, ?_, R, fin, rfl, z, a4⟩
  have t := relate_sound h3 (v := [sum ⟨x0, x1⟩, sum ⟨x2, x3⟩ - sum ⟨x0, x1⟩*sum ⟨x0, x1⟩,
    rv (get R 87) + rv (get R 89) - sum ⟨x0, x1⟩*horner atanHalf (sum ⟨x2, x3⟩)])
    ⟨hr, es, a3, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero, List.getD_cons_succ] at t
  unfold poly
  have e1 : sum ⟨x0, x1⟩*sum ⟨x0, x1⟩ + (sum ⟨x2, x3⟩ - sum ⟨x0, x1⟩*sum ⟨x0, x1⟩) = sum ⟨x2, x3⟩ := by grind
  rw [e1] at t
  have e2 : sum ⟨get R 87, get R 89⟩ = rv (get R 87) + rv (get R 89) := rfl
  rw [e2]
  have e3 (a b c : Rat) : a + (b - a) - c = b - c := by grind
  rwa [e3] at t

/-- For table indices from 1 on. -/
theorem series_stage (hq : Fits q uHi uLo) : Fits (series q (square q)) aHi aLo ∧
    In sErr (sum (series q (square q)) - poly (sum q)) := by
  have h := series_of (extra := []) square_check series_check series_total hq (in_add hq.hi hq.lo)
  exact ⟨h.1, h.2.1⟩

/-- In one binade. The result is normalized. -/
theorem near_stage {i : Nat} (i5 : 5 ≤ i) (i40 : i ≤ 40) (hq : Fits q (nHi i) (nLo i)) :
    Fits (series q (square q)) (naHi i) (naLo i) ∧
    In (nsErr i) (sum (series q (square q)) - poly (sum q)) ∧
    fadd (series q (square q)).hi (series q (square q)).lo = (series q (square q)).hi := by
  have ck := near_check i5 i40
  simp only [nearCheck, Bool.and_eq_true] at ck
  obtain ⟨f, e, R, fin, eq, z, cl⟩ := series_of ck.1.1 ck.1.2 ck.2 hq (in_add hq.hi hq.lo)
  simp only [List.forall_mem_cons, Ex.value] at cl
  refine ⟨f, e, ?_⟩
  rw [eq]
  refine normal_of_regs fin z.1 z.2.1 z.2.2 cl.1 cl.2.1 ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i ≤ 129 by omega)
  have a : (2:Nat)^(159-i) = 2^j*2^30 := by rw [← Nat.pow_add]; congr 1; omega
  have b : (2:Nat)^(151-i) = 2^j*2^22 := by rw [← Nat.pow_add]; congr 1; omega
  have c : (2:Nat)^(129-i) = 2^j := by congr 1; omega
  have p : 0 < 2^j := Nat.pow_pos (by decide)
  rw [a, b, c]
  generalize 2^j = J at *
  omega

/-! ### The last sum, and the complement -/

theorem add_last (l : List W) (hl : l.length = 4) :
    get (run addOps l) 13 = fadd (get (run addOps l) 9) (get (run addOps l) 12) ∧
    get (run addOps l) 15 = fsub (get (run addOps l) 12)
      (fsub (get (run addOps l) 13) (get (run addOps l) 9)) ∧
    get (run addOps l) 14 = fsub (get (run addOps l) 13) (get (run addOps l) 9) := by
  have s := steps_run (p := addOps) (l := l) (by rw [hl]; decide)
  rw [hl] at s
  generalize run addOps l = R at *
  simp only [addOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s]

theorem sum_of {T : Nat} {a b : DF} {b0 b1 b2 b3 o0 o1 e : Range} {c : Int} {r s : Nat}
    (ok : analyze T addOps [b0, b1, b2, b3] [(v 13, o0), (v 15, o1),
      (.sub (pair 13 15) (.add (pair 0 1) (pair 2 3)), e), (v 9, (c, r)), (v 12, (0, s))] = true)
    (ha : Fits a b0 b1) (hb : Fits b b2 b3) (dom : r + s < c.natAbs) :
    Fits (asif_df_add a b) o0 o1 ∧ In e (sum (asif_df_add a b) - (sum a + sum b)) ∧
      fadd (asif_df_add a b).hi (asif_df_add a b).lo = (asif_df_add a b).hi := by
  obtain ⟨x0, x1⟩ := a
  obtain ⟨x2, x3⟩ := b
  have a := analyze_sound ok (ws := [x0, x1, x2, x3])
    (finite_get (by simp [ha.fh, ha.fl, hb.fh, hb.fl])) ⟨ha.hi, ha.lo, hb.hi, hb.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run addOps [x0, x1, x2, x3]) 0 = x0 := old4 _ 0 (by decide)
  have g1 : get (run addOps [x0, x1, x2, x3]) 1 = x1 := old4 _ 1 (by decide)
  have g2 : get (run addOps [x0, x1, x2, x3]) 2 = x2 := old4 _ 2 (by decide)
  have g3 : get (run addOps [x0, x1, x2, x3]) 3 = x3 := old4 _ 3 (by decide)
  have z := add_last [x0, x1, x2, x3] rfl
  have eq := add_run x0 x1 x2 x3
  generalize run addOps [x0, x1, x2, x3] = R at *
  rw [g0, g1, g2, g3] at a
  obtain ⟨fin, a1, a2, a3, a4, a5, -⟩ := a
  rw [eq]
  exact ⟨⟨fin 13, fin 15, a1, a2⟩, a3, normal_of_regs fin z.1 z.2.1 z.2.2 a4 a5 dom⟩

/-- The exact value of a table entry. -/
def tableSum (n : Nat) : Rat := rv (hiWord n) + rv (loWord n)

theorem add_stage' {a : DF} (h1 : 1 ≤ n) (h8 : n ≤ 8) (ha : Fits a aHi aLo) :
    let o := asif_df_add (entry (BitVec.ofNat 32 n)) a
    Fits o (val (hiWord n) * 2^11, oHi n) (0, oLo n) ∧ In (0, oErr n) (sum o - (tableSum n + sum a)) ∧
      fadd o.hi o.lo = o.hi := by
  obtain ⟨-, -, -, -, e, f1, f2⟩ := node_check n (by omega)
  rw [e]
  exact sum_of (of_all add_check h1 h8) ⟨f1, f2, in_exactly rfl, in_exactly rfl⟩ ha (sized h1 h8).2.2.1

/-- The exact value of the pair for `π/2`. -/
def halfSum : Rat := rv halfHi + rv halfLo

theorem complement_stage {o : DF} (h8 : n ≤ 8) (ho : Fits o (val (hiWord n) * 2^11, oHi n) (0, oLo n)) :
    Fits (complement o) (halfCenter n, fHi n) (0, fLo n) ∧
      In (0, fErr n) (sum (complement o) - (halfSum - sum o)) ∧
      fadd (complement o).hi (complement o).lo = (complement o).hi := by
  have ok := List.all_eq_true.mp flip_check n (List.mem_range.mpr (by omega))
  have dom := List.all_eq_true.mp flip_order n (List.mem_range.mpr (by omega))
  rw [Nat.blt_eq] at dom
  have fh : finite halfHi ∧ finite halfLo := by unfold finite halfHi halfLo; decide +kernel
  have ng (w : W) : rv (fneg w) = -rv w := rv_neg w
  have neg : Fits (negate o) (-(val (hiWord n) * 2^11), oHi n) (0, oLo n) := by
    refine ⟨finite_neg ho.fh, finite_neg ho.fl, ?_, ?_⟩
    · have := ho.hi
      unfold negate; dsimp only
      rw [ng]
      unfold In Within at *
      dsimp only at *
      rw [Rat.intCast_neg]
      constructor <;> grind
    · have := ho.lo
      unfold negate; dsimp only
      rw [ng]
      unfold In Within at *
      dsimp only at *
      rw [show ((0:Int):Rat) = 0 from rfl] at *
      constructor <;> grind
  have h := sum_of (a := ⟨halfHi, halfLo⟩) ok ⟨fh.1, fh.2, in_exactly rfl, in_exactly rfl⟩ neg dom
  refine ⟨h.1, ?_, h.2.2⟩
  have e : sum (⟨halfHi, halfLo⟩ : DF) + sum (negate o) = halfSum - sum o := by
    unfold Sincos.sum negate halfSum; dsimp only; rw [ng, ng]; grind
  have := h.2.1
  rwa [e] at this

/-! ### The core -/

/-- What the core returns for `t`: the table entry `n` plus the polynomial of `U`, up to `e2`, where
`U` is the tangent of the remaining angle up to `e1`. -/
structure Result (t o : DF) (n : Nat) (U e1 e2 : Rat) : Prop where
  bound : n ≤ 8
  fits : Fits o (val (hiWord n) * 2^11, oHi n) (0, oLo n)
  normal : fadd o.hi o.lo = o.hi
  arg : Within (U - quotient n (sum t)) e1
  small : Within U (1/15)
  pos : 1 ≤ 1 + sum t*frac n
  near : Within (sum o - (tableSum n + poly U)) e2
  zero : n = 0 → rv t.hi ≤ 1/16 ∧ U = sum t ∧ e1 = 0 ∧ e2 = 163/2^51*rv t.hi
  other : n ≠ 0 → 1/16 < rv t.hi ∧ e1 + e2 ≤ (20 + 34*rv t.hi)/2^50
  flip : (fErr n : Rat)/unit + e1 + e2 ≤ (38 + 7*rv t.hi)/2^49

def totalOk (n : Nat) : Bool :=
  let e : Rat := (uErr n : Rat)/unit + ((sErr.2 + oErr n : Nat) : Rat)/unit
  decide (e ≤ (20 + 34*(frac n - 1/16 - 1/2^20))/2^50) &&
    decide ((fErr n : Rat)/unit + e ≤ (38 + 7*(frac n - 1/16 - 1/2^20))/2^49)

theorem total_check : (List.range' 1 8).all totalOk = true := by decide +kernel

theorem word_unit (w : W) : rv w*unit = ((val w*2^11 : Int) : Rat) := by
  unfold rv unit; push_cast; grind

theorem to_int {w : W} {a : Int} {x : Rat} (e : x*unit = (a:Rat)) (h : x ≤ rv w) : a ≤ val w*2^11 := by
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt unit_pos)
  rw [e, word_unit] at this
  exact Rat.intCast_le_intCast.mp this

theorem to_int' {w : W} {a : Int} {x : Rat} (e : x*unit = (a:Rat)) (h : rv w ≤ x) : val w*2^11 ≤ a := by
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt unit_pos)
  rw [e, word_unit] at this
  exact Rat.intCast_le_intCast.mp this

theorem binade' {x : Nat} (lo : 2^120 ≤ x) (hi : x ≤ 2^156) :
    ∃ i, 5 ≤ i ∧ i ≤ 40 ∧ 2*2^(159-i) ≤ x ∧ x ≤ 4*2^(159-i) := by
  rcases Nat.lt_or_ge x (2^155) with lt | ge
  · obtain ⟨i, a, b, c⟩ := Sincos.binade lo lt
    exact ⟨i, by omega, b, c⟩
  · exact ⟨5, by decide, by decide, by omega, by omega⟩

theorem core_zero (f1 : finite t.hi) (f2 : finite t.lo) (lo : 1/2^40 ≤ rv t.hi) (hi : rv t.hi ≤ 1/16)
    (tl : Within (rv t.lo) (260/2^32*rv t.hi)) :
    ∃ e2, Result t (series t (square t)) 0 (sum t) 0 e2 := by
  have up := unit_pos
  have h1 := to_int (a := (2^120 : Nat)) (by decide +kernel) lo
  have h2 := to_int' (a := (2^156 : Nat)) (by decide +kernel) hi
  obtain ⟨i, i5, i40, b1, b2⟩ := binade' (x := (val t.hi*2^11).toNat) (by omega) (by omega)
  have e0 : 2^(160-i) = 2*2^(159-i) := by rw [← Nat.pow_succ']; congr 1; omega
  have G1 : ((2^(160-i) : Nat) : Rat) ≤ rv t.hi*unit := by
    rw [word_unit, e0, ← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (by omega)
  have G2 : rv t.hi*unit ≤ 2*((2^(160-i) : Nat) : Rat) := by
    have : (2:Rat)*((2^(160-i) : Nat) : Rat) = ((2*2^(160-i) : Nat) : Rat) := by
      rw [Rat.natCast_mul]; rfl
    rw [word_unit, this, ← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (by omega)
  obtain ⟨M, hM⟩ : ∃ M : Rat, ((2^(160-i) : Nat) : Rat) = M*unit := ⟨_, (Rat.div_mul_cancel (by grind)).symm⟩
  have M1 : M ≤ rv t.hi := Rat.le_of_mul_le_mul_right (by rw [← hM]; exact G1) up
  have M2 : rv t.hi ≤ 2*M := Rat.le_of_mul_le_mul_right (by rw [Rat.mul_assoc, ← hM]; exact G2) up
  have cancel (c : Rat) : c*(M*unit)/unit = c*M := by
    rw [← Rat.mul_assoc, Rat.mul_div_cancel (by grind)]
  have q1 : In (nHi i) (rv t.hi) := by
    unfold nHi Sincos.near
    exact in_iff.mpr (by omega)
  have q2 : In (nLo i) (rv t.lo) := by
    unfold nLo lin
    have e : ((260*2^(129-i) : Nat) : Rat) = 260/2^31*((2^(160-i) : Nat) : Rat) := by
      have : 2^(160-i) = 2^31*2^(129-i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this, Rat.natCast_mul, Rat.natCast_mul, show ((2^31 : Nat) : Rat) = 2^31 by decide +kernel]
      grind
    refine in_of_within0 (tl.mono ?_)
    rw [e, hM, cancel]
    grind
  obtain ⟨fo, eo, no⟩ := near_stage i5 i40 ⟨f1, f2, q1, q2⟩
  have w0 : val (hiWord 0) = 0 ∧ tableSum 0 = 0 ∧ frac 0 = 0 := by decide +kernel
  have o0 : 2052*2^145 ≤ oHi 0 ∧ 257*2^124 ≤ oLo 0 := by decide +kernel
  have p1 : 2^(159-i) ≤ 2^154 := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2^(151-i) ≤ 2^146 := Nat.pow_le_pow_right (by decide) (by omega)
  have p3 : 2^(129-i) ≤ 2^124 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨163/2^51*rv t.hi, by omega, ⟨fo.fh, fo.fl, ?_, ?_⟩, no, ?_, ?_, ?_, ?_,
    fun _ => ⟨hi, rfl, rfl, rfl⟩, fun n => absurd rfl n, ?_⟩
  · have := in_iff.mp fo.hi
    refine in_iff.mpr ?_
    rw [w0.1]
    omega
  · have := in_iff.mp fo.lo
    exact in_iff.mpr (by omega)
  · unfold quotient
    rw [w0.2.2, show sum t - (sum t - 0)/(1 + sum t*0) = 0 by grind]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · unfold Sincos.sum
    unfold Within at *; constructor <;> grind
  · rw [w0.2.2]; grind
  · rw [w0.2.1]
    have eo := in_within0 eo
    refine (Within.mono (x := sum (series t (square t)) - (0 + poly (sum t))) ?_ (?_ :
      ((326*2^(108-i) : Nat) : Rat)/unit ≤ _))
    · rw [show sum (series t (square t)) - (0 + poly (sum t)) =
        sum (series t (square t)) - poly (sum t) by grind]
      exact eo
    · have e : ((326*2^(108-i) : Nat) : Rat) = 326/2^52*((2^(160-i) : Nat) : Rat) := by
        have : 2^(160-i) = 2^52*2^(108-i) := by rw [← Nat.pow_add]; congr 1; omega
        rw [this, Rat.natCast_mul, Rat.natCast_mul, show ((2^52 : Nat) : Rat) = 2^52 by decide +kernel]
        grind
      rw [e, hM, cancel]
      grind
  · have : (fErr 0 : Rat)/unit ≤ 30/2^49 := by decide +kernel
    grind

/-- `core t` on a table index. -/
theorem core_table (n0 : n ≠ 0) (h8 : n ≤ 8) (f1 : finite t.hi) (f2 : finite t.lo)
    (lo : 1/16 < rv t.hi) (hi : rv t.hi ≤ 1 + 1/2^20) (cl : In (cell n) (rv t.hi))
    (tl : Within (rv t.lo) (260/2^32*rv t.hi)) :
    let q := asif_df_div (num t (node (BitVec.ofNat 32 n))) (den t (node (BitVec.ofNat 32 n)))
    ∃ e1 e2, Result t (asif_df_add (entry (BitVec.ofNat 32 n)) (series q (square q))) n (sum q) e1 e2 := by
  have up := unit_pos
  have h1 : 1 ≤ n := by omega
  have ctr := center_eq n
  have cb : Within (rv t.hi - frac n) (1/16 + 1/2^24) := by
    have := in_within cl
    rw [ctr] at this
    exact this.mono (by decide +kernel)
  have f0 : 0 ≤ frac n := by
    have : (0:Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    unfold frac; grind
  have tl' : Within (rv t.lo) ((tLo n : Rat)/unit) := by
    refine tl.mono ?_
    have a : rv t.hi ≤ ((min (n*2^157 + 2^156 + 2^136) (2^160+2^140) : Nat) : Rat)/unit := by
      have c := in_iff.mp cl
      have b := to_int' (a := (2^160+2^140 : Nat)) (by decide +kernel) hi
      unfold center at c
      have : val t.hi*2^11 ≤ (min (n*2^157 + 2^156 + 2^136) (2^160+2^140) : Nat) := by omega
      have := Rat.intCast_le_intCast.mpr this
      rw [← word_unit, Rat.intCast_natCast] at this
      apply Rat.le_of_mul_le_mul_right _ up
      rwa [Rat.div_mul_cancel (by grind)]
    have b : ((260*min (n*2^157 + 2^156 + 2^136) (2^160+2^140) : Nat) : Rat) ≤ ((tLo n*2^32 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (sized h1 h8).1
    generalize min (n*2^157 + 2^156 + 2^136) (2^160+2^140) = m at *
    rw [Rat.natCast_mul, Rat.natCast_mul, show ((2^32 : Nat) : Rat) = 2^32 by decide +kernel,
      show ((260 : Nat) : Rat) = 260 from rfl] at b
    have c := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 1/unit by unfold unit; decide +kernel)
    generalize (tLo n : Rat) = L at *
    generalize (m : Rat) = m at *
    have d1 : m/unit = m*(1/unit) := by grind
    have d2 : L/unit = L*(1/unit) := by grind
    rw [d1] at a
    rw [d2]
    generalize 1/unit = w at *
    grind
  have t1 : Within (sum t - frac n) (1/16 + 1/2^24 + (tLo n : Rat)/unit) := by
    have := cb.add tl'
    rwa [show rv t.hi - frac n + rv t.lo = sum t - frac n by unfold Sincos.sum; grind] at this
  have t0 : 0 ≤ sum t := by unfold Sincos.sum; unfold Within at tl; grind
  have c : Cell t n := ⟨h1, h8, f1, f2, cl, in_of_within0 tl'⟩
  obtain ⟨fq, eq, pq⟩ := quotient_stage c t0 t1
  dsimp only at fq eq pq ⊢
  generalize asif_df_div (num t (node (BitVec.ofNat 32 n))) (den t (node (BitVec.ofNat 32 n))) = q at *
  obtain ⟨fa, ea⟩ := series_stage fq
  obtain ⟨fo, eo, no⟩ := add_stage' h1 h8 fa
  have ea := in_within0 (r := sErr.2) ea
  have eo := in_within0 eo
  have tot := of_all total_check h1 h8
  simp only [totalOk, Bool.and_eq_true, decide_eq_true_eq] at tot
  obtain ⟨b1, b2⟩ := tot
  have hf : frac n - 1/16 - 1/2^20 ≤ rv t.hi := by unfold Within at cb; grind
  refine ⟨_, ((sErr.2 + oErr n : Nat) : Rat)/unit, h8, fo, no, eq, ?_, pq, ?_, fun z => absurd z n0,
    fun _ => ⟨lo, by grind⟩, by grind⟩
  · have a := in_within0 (in_add fq.hi fq.lo)
    exact Within.mono a (by decide +kernel)
  · have := eo.add ea
    have e : ((sErr.2 + oErr n : Nat) : Rat)/unit = (oErr n : Rat)/unit + (sErr.2 : Rat)/unit := by
      rw [Rat.natCast_add]; grind
    rw [e]
    rwa [show ∀ a b c d : Rat, a - (b + c) + (c - d) = a - (b + d) by intros; grind] at this

/-- The double-word arctangent on `[2^-40, 1]`. The argument is a pair whose low word is small. -/
theorem core_correct (f1 : finite t.hi) (f2 : finite t.lo) (lo : 1/2^40 ≤ rv t.hi)
    (hi : rv t.hi ≤ 1 + 1/2^20) (tl : Within (rv t.lo) (260/2^32*rv t.hi)) :
    ∃ n U e1 e2, Result t (core t) n U e1 e2 := by
  have h1 := to_int (a := (2^120 : Nat)) (by decide +kernel) lo
  have h2 := to_int' (a := (2^160+2^140 : Nat)) (by decide +kernel) hi
  obtain ⟨n, ix⟩ := index_spec f1 (by omega) (by omega)
  have sixteen : rv t.hi*unit = ((val t.hi*2^11 : Int) : Rat) := word_unit _
  have s156 : (1/16 : Rat)*unit = ((2^156 : Int) : Rat) := by decide +kernel
  obtain ⟨-, -, -, z, -⟩ := node_check n (by have := ix.bound; omega)
  unfold core coreAt
  rw [ix.index, z]
  by_cases n0 : n = 0
  · subst n0
    have le : rv t.hi ≤ 1/16 := by
      apply Rat.le_of_mul_le_mul_right _ unit_pos
      rw [sixteen, s156]
      exact Rat.intCast_le_intCast.mpr (by have := ix.zero rfl; omega)
    obtain ⟨e2, r⟩ := core_zero f1 f2 lo le tl
    exact ⟨0, _, _, _, r⟩
  · have gt : 1/16 < rv t.hi := by
      apply Rat.not_le.mp
      intro le
      have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt unit_pos)
      rw [sixteen, s156] at this
      have := Rat.intCast_le_intCast.mp this
      have := ix.pos n0
      omega
    obtain ⟨e1, e2, r⟩ := core_table n0 ix.bound f1 f2 gt hi (ix.cell n0) tl
    rw [decide_eq_false n0]
    exact ⟨n, _, e1, e2, r⟩

end AsIf.Atan
