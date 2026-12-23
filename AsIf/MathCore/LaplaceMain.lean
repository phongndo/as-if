import AsIf.MathCore.AtanMain
import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.SinhFar

/-!
`as_if_laplace_cdff_cr`: its branches, and its last steps. The core gets `t = -|x|`. The result is `e^t/2` for
negative `x` and `1 - e^t/2` for positive `x`.
-/

namespace AsIf.Laplace
open MathCore Real32 Model Fused EFT EFT.Lane Tanpi Grid Alg Hyp
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-! ### The branches -/

/-- The word of `2^(k-1)`. -/
def halfWord (k : W) : W := ((k - 1#32) + 127#32) <<< 23

/-- `e^t/2`. -/
def low (t : W) : W :=
  asif_mc_scale_df_pow2 (asif_exp_df_scaled ⟨t, 0#32⟩).1 ((asif_exp_df_scaled ⟨t, 0#32⟩).2 - 1#32)

/-- `1 - v*2^(k-1)`, for the core `(v, k)`. -/
def rest (v : DF) (k : W) : DF :=
  asif_df_add_f ⟨fmul (fneg v.hi) (halfWord k), fmul (fneg v.lo) (halfWord k)⟩ 0x3f800000#32

/-- `1 - e^t/2`. -/
def high (t : W) : W :=
  fadd (rest (asif_exp_df_scaled ⟨t, 0#32⟩).1 (asif_exp_df_scaled ⟨t, 0#32⟩).2).hi
    (rest (asif_exp_df_scaled ⟨t, 0#32⟩).1 (asif_exp_df_scaled ⟨t, 0#32⟩).2).lo

def neg (x : W) : Bool := (x >>> 31) != 0

def next (x : W) : W := cond (neg x) (low (fneg (mag x))) (high (fneg (mag x)))

def bloom (x : W) : Bool :=
  let h1 := (x * 0x9e3779b1#32) >>> 24
  let h2 := (x * 0x85ebca6b#32) >>> 24
  (((at1 ASIF_BLOOM1_LAPLACE_CDF (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_LAPLACE_CDF (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32 != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_LAPLACE_CDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_LAPLACE_CDF (BitVec.ofNat 32 k)) 1#32)) none) 30

/-- The text of the C function after its table. -/
def raw (x : W) : W :=
  match asif_exp_df_scaled ⟨fneg (mag x), 0#32⟩ with
  | (ea, k) => cond (neg x) (asif_mc_scale_df_pow2 ea (k - 1#32)) (fadd (rest ea k).hi (rest ea k).lo)

theorem raw_eq (x : W) : raw x = next x := by
  unfold raw next low high
  generalize asif_exp_df_scaled ⟨fneg (mag x), 0#32⟩ = p
  obtain ⟨ea, k⟩ := p
  rfl

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_df_add_f asif_mc_scale_df_pow2
  asif_exp_df_scaled search at1 at2 in
theorem shape (x : W) : as_if_laplace_cdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) (cond (neg x) 0#32 0x3f800000#32)
    (cond (BitVec.ult (mag x) 0x33000000#32) 0x3f000000#32
    (cond ((!(neg x)) && BitVec.ule 0x41a00000#32 (mag x)) 0x3f800000#32
    (cond ((neg x) && BitVec.ule 0x42d40000#32 (mag x)) 0#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => next x) (next x)))))) := by
  rw [← raw_eq]
  rfl

theorem neg_eq (x : W) : neg x = decide (2^31 ≤ x.toNat) := by
  have := x.isLt
  unfold neg
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  change ¬ _ = 0 ↔ _
  omega

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_laplace_cdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) :
    as_if_laplace_cdff_cr x = cond (neg x) 0#32 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h,
    show BitVec.ult 0x7f800000#32 0x7f800000#32 = false by decide, cond_f,
    show ((0x7f800000#32 : W) == 0x7f800000#32) = true by decide, cond_t]

theorem not_inf (h : x.toNat % 2^31 < 0x7f800000) : BitVec.ult 0x7f800000#32 (mag x) = false ∧
    (mag x == 0x7f800000#32) = false := by
  rw [← mag_toNat] at h
  refine ⟨ult_f (by change _ ≤ 0x7f800000; omega), ?_⟩
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)

theorem eq_tiny (h : x.toNat % 2^31 < 0x33000000) : as_if_laplace_cdff_cr x = 0x3f000000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  rw [← mag_toNat] at h
  rw [shape, i, j, ult_t (by change _ < 0x33000000; omega)]
  rfl

theorem eq_large (pos : x.toNat < 2^31) (lo : 0x41a00000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_laplace_cdff_cr x = 0x3f800000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  have m := mag_toNat x
  rw [shape, i, j, ult_f (by change 0x33000000 ≤ _; omega), neg_eq, decide_eq_false (by omega),
    ule_t (by change 0x41a00000 ≤ _; omega)]
  rfl

theorem eq_small (s : 2^31 ≤ x.toNat) (lo : 0x42d40000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_laplace_cdff_cr x = 0#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  have m := mag_toNat x
  rw [shape, i, j, ult_f (by change 0x33000000 ≤ _; omega), neg_eq, decide_eq_true s,
    ule_t (a := 0x42d40000#32) (by change 0x42d40000 ≤ _; omega)]
  rfl

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LAPLACE_CDF.map fun l => at1 l 0#32

theorem lookup_hit : ∀ l ∈ ASIF_HARD_LAPLACE_CDF, bloom (at1 l 0#32) = true ∧
    lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss (h : x ∉ hardWords) : lookup x = none :=
  Alg.table_none 30 h (by decide +kernel)

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (pos : x.toNat < 2^31 → x.toNat < 0x41a00000) (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x42d40000) :
    (∃ l ∈ ASIF_HARD_LAPLACE_CDF, x = at1 l 0#32 ∧ as_if_laplace_cdff_cr x = at1 l 1#32) ∨
    (x ∉ hardWords ∧ as_if_laplace_cdff_cr x = next x) := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  have m := mag_toNat x
  have c : ((!(neg x)) && BitVec.ule 0x41a00000#32 (mag x)) = false ∧
      ((neg x) && BitVec.ule 0x42d40000#32 (mag x)) = false := by
    rw [neg_eq]
    rcases Nat.lt_or_ge x.toNat (2^31) with s | s
    · have := pos s
      rw [ule_f (a := 0x41a00000#32) (by change _ < 0x41a00000; omega), decide_eq_false (by omega)]
      exact ⟨rfl, rfl⟩
    · have := negs s
      rw [ule_f (a := 0x42d40000#32) (by change _ < 0x42d40000; omega), decide_eq_true s]
      exact ⟨rfl, rfl⟩
  rw [shape, i, j, ult_f (by change 0x33000000 ≤ _; omega), c.1, c.2]
  by_cases h : x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> rfl

/-! ### The same steps, for the kernel -/

theorem toInt_pred {k : W} (h : -2^30 ≤ k.toInt) : (k - 1#32).toInt = k.toInt - 1 := by
  have b := BitVec.toInt_eq_toNat_cond k
  have c := BitVec.toInt_eq_toNat_cond (k - 1#32)
  have lt := k.isLt
  rw [BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl] at c
  split at b <;> split at c <;> omega

/-- `Hyp.scaleF` down to results of `2^-173`: the sum of the pair is a multiple of `2^24` units. -/
noncomputable def deepF (h l : W) (k : Int) (f : W → Bool) : Bool :=
  addF h l fun s => Nat.beq s.toNat h.toNat && Nat.blt (h.toNat%2^31) 0x7f800000 &&
    Nat.blt (l.toNat%2^31) 0x7f800000 && Nat.ble 50 (h.toNat%2^31/2^23) && Nat.ble (h.toNat%2^31/2^23) 253 &&
    decide (-173 ≤ k) && decide (k ≤ 149) && Nat.beq ((val h + val l).natAbs%2^24) 0 &&
    forceWord (BitVec.ofNat 32 (h.toNat/2^31*2^31 + roundOnce ((val h + val l).natAbs/2^24*2^(173+k).toNat))) f

theorem deepF_sound {h l k : W} {f : W → Bool} (ok : deepF h l k.toInt f = true) :
    f (asif_mc_scale_df_pow2 ⟨h, l⟩ k) = true := by
  simp only [deepF, addF_eq, forceWord_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n, fh⟩, fl⟩, lo⟩, hi⟩, k1⟩, k2⟩, e⟩, ok⟩ := ok
  have fh : finite h := by unfold finite; rw [F_sign, F_inf]; exact fh
  have fl : finite l := by unfold finite; rw [F_sign, F_inf]; exact fl
  have s := scale_spec (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) fh fl (BitVec.eq_of_toNat_eq n)
    lo hi (by omega) (by omega) (by omega)
  have S : (val h + val l).natAbs*2^k.toInt.toNat = (val h + val l).natAbs/2^24*2^(24+k.toInt.toNat) := by
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero e)]
  rw [S, round_scaled _ (r := (173 + k.toInt).toNat) (by omega), roundTo_eq, ← roundOnce_eq] at s
  rwa [← s, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok

noncomputable def lowF (t : W) (f : W → Bool) : Bool := coreF t fun k h l => deepF h l (k-1) f

theorem lowF_sound {t : W} {f : W → Bool} (h : lowF t f = true) : f (low t) = true := by
  unfold lowF at h
  have h := coreF_sound h
  unfold low
  generalize asif_exp_df_scaled ⟨t, 0#32⟩ = r at *
  obtain ⟨⟨a, b⟩, k⟩ := r
  dsimp only at *
  have k1 : -173 ≤ k.toInt - 1 := by
    have h := h
    simp only [deepF, addF_eq, forceWord_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  rw [← toInt_pred (by omega)] at h
  exact deepF_sound h

noncomputable def highF (t : W) (f : W → Bool) : Bool := coreF t fun k h l =>
  forceWord (halfWord (BitVec.ofInt 32 k)) fun s => mulF (fneg h) s fun a => mulF (fneg l) s fun b =>
  dfAddWordF ⟨a, b⟩ 0x3f800000#32 fun r => addF r.hi r.lo f

theorem highF_sound {t : W} {f : W → Bool} (h : highF t f = true) : f (high t) = true := by
  unfold highF at h
  have h := coreF_sound h
  simp only [forceWord_eq, mulF_eq, dfAddWordF_eq, addF_eq, BitVec.ofInt_toInt] at h
  exact h

/-! ### The error of `1 - e^t/2` -/

theorem half_word {k : W} (k1 : -40 ≤ k.toInt) (k2 : k.toInt ≤ 1) :
    finite (halfWord k) ∧ val (halfWord k) = 2^(148 + k.toInt).toNat := by
  have all : ((List.range 42).all fun i => decide ((halfWord (BitVec.ofInt 32 ((i:Int)-40))).toNat % 2^31 < F.inf ∧
      val (halfWord (BitVec.ofInt 32 ((i:Int)-40))) = 2^(148 + ((i:Int)-40)).toNat)) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt+40).toNat (List.mem_range.mpr (by omega)))
  rw [show (((k.toInt+40).toNat : Nat) : Int) - 40 = k.toInt by omega, BitVec.ofInt_toInt] at h
  exact h

/-- A pair near 1 times `P = 2^-n`. The high word is exact. -/
theorem power_pair {h l w : W} (fh : finite h) (fl : finite l) (fs : finite w)
    (ratio : 2^24*(val l).natAbs ≤ (val h).natAbs) {n : Nat} (n40 : n ≤ 41) (vs : val w = 2^(149-n))
    (lo : 1/4 ≤ rv h ∨ rv h ≤ -(1/4)) (hi : Within (rv h) (203/100)) {P : Rat} (hP : P*2^n = 1) :
    finite (fmul h w) ∧ finite (fmul l w) ∧ rv (fmul h w) = rv h*P ∧
      Within (rv (fmul l w)) (P*(1001/1000)/2^22) ∧ Within (rv (fmul l w) - rv l*P) (P*(103/100)/2^47) := by
  have N0 : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have P0 : 0 < P := by
    have := Rat.mul_pos (show (0:Rat) < 1 by decide) (Rat.inv_pos.mpr N0)
    grind
  have split : (2:Int)^149 = 2^(149-n)*2^n := by rw [← Int.pow_add]; congr 1; omega
  have rw_ : rv w = P := by
    have : (2:Rat)^149 = 2^(149-n)*2^n := by
      have := congrArg (fun n : Int => (n : Rat)) split
      push_cast at this; exact this
    unfold rv
    rw [vs]; push_cast
    rw [this]
    have a : (0:Rat) < 2^(149-n) := Rat.pow_pos (by decide)
    grind
  have PN : P ≤ 1 := by
    have : (1:Rat) ≤ 2^n := by
      have := Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := n))
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  have PL : 1/2^41 ≤ P := by
    have : (2:Rat)^n ≤ 2^41 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) n40)
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  -- The high word keeps its significand.
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fh
  have big : 2^147 ≤ (val h).natAbs := by
    have := le_natAbs lo
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have s2 : 41 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^40 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have dv : (2:Int)^n ∣ val h := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [e, Int.natAbs_pow]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) m
  obtain ⟨y, hy⟩ := dv
  have ya : y.natAbs = m*2^(s-n) := by
    have : 2^n*y.natAbs = 2^n*(m*2^(s-n)) := by
      have a : (val h).natAbs = 2^n*y.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [← a, e, Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) this
  obtain ⟨g1, v1⟩ := mul_exact (y := y) fh fs (by rw [hy, vs, split]; grind)
    (fits_of m (s-n) ya (by omega) (by
      apply Nat.le_of_not_lt
      intro lt
      have hh := natAbs_le hi
      have : (val h).natAbs ≤ 2^151 := by
        apply Rat.natCast_le_natCast.mp
        push_cast; grind
      have : 1*2^253 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      omega))
  have wl : Within (rv l) (203/100/2^24) := by
    have := thin_word ratio 1 (B := 203/100) (by rw [Rat.one_mul]; exact hi)
    rwa [Rat.one_mul] at this
  have wp : Within (rv l*rv w) (P*(203/100)/2^24) := by
    rw [rw_]
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (Rat.le_of_lt P0)
    constructor <;> grind
  obtain ⟨g2, n2⟩ := Tanpi.mul_near fl fs wp (by grind)
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  rw [rw_] at n2 wp
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · change rv (mul h w) = _
    unfold rv
    rw [v1, hy]; push_cast
    grind
  · clear hi lo ratio hy ya e hP rw_ split wl vs v1
    generalize rv l*P = Z at *
    change Within (rv (mul l w)) _
    change Within (rv (mul l w) - Z) _ at n2
    generalize rv (mul l w) = R at *
    rw [hu] at *; unfold Within at *; constructor <;> grind
  · clear hi lo ratio hy ya e hP rw_ split wl vs v1
    generalize rv l*P = Z at *
    change Within (rv (mul l w) - Z) _
    change Within (rv (mul l w) - Z) _ at n2
    generalize rv (mul l w) = R at *
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- Two words `h + l`, `l` much smaller, plus a word `b` that does not cancel `h`. -/
theorem word_near {h l b : W} (fh : finite h) (fl : finite l) (fb : finite b) {H B Z : Rat} (hH : Within (rv h) H)
    (wl : Within (rv l) (H/2^23)) (hB : Within (rv b) B) (H0 : 1/2^60 ≤ H) (H1 : H ≤ 2^60) (B1 : B ≤ 2^60)
    (hZ : Z ≤ rv h + rv b ∨ rv h + rv b ≤ -Z) (room : (H+B)/2^20 ≤ Z) :
    let r := asif_df_add_f ⟨h, l⟩ b
    finite r.hi ∧ finite r.lo ∧
      Within (rv r.hi + rv r.lo - (rv h + rv l + rv b)) (u*(u*(H+B) + H/2^23) + 2/2^120) := by
  dsimp only [asif_df_add_f]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have tH : tiny ≤ H/2^70 := by grind
  have hu : u = 8388609 / 140737488355328 := rfl
  have B0 : 0 ≤ B := by unfold Within at hB; grind
  have s := two_near (S := H+B) fh fb (hH.mono (by grind)) (hB.mono (by grind)) (hH.add hB)
  dsimp only at s
  generalize asif_df_2sum h b = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := Tanpi.add_near (B := u*(H+B) + tiny + H/2^23) s2 fl (s4.add wl) (by rw [hu]; grind)
  generalize fadd s.lo l = c at *
  have wc : Within (rv c) ((H+B)/2^22) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : (H+B)/2^21 ≤ rv s.hi ∨ rv s.hi ≤ -((H+B)/2^21) := by
    rw [hu] at *; unfold Within at *
    rcases hZ with z | z
    · left; grind
    · right; grind
  have order : (val c).natAbs < (val s.hi).natAbs := by
    have a := natAbs_le wc
    have b := le_natAbs ws
    apply Rat.natCast_lt_natCast.mp
    grind
  have r := Tanpi.fast_near (S := 2*(H+B)) (T := (H+B)/2^22) s1 c1
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) wc (by grind) (by grind) (by grind)
  have pair := fastTwoSum_pair s1 c1 (Nat.le_of_lt order) (by omega) r.1
    (Tanpi.sub_near (B := 4*(H+B)) r.1 s1 (by
      have := r.2.2.1
      rw [hu] at *; unfold Within at *
      have e : (asif_df_fast2sum s.hi c).hi = fadd s.hi c := rfl
      rw [e] at this
      constructor <;> grind) (by grind)).1 r.2.1
  have r1 := r.1
  have r2 := r.2.1
  clear r
  have e : rv (asif_df_fast2sum s.hi c).hi + rv (asif_df_fast2sum s.hi c).lo = rv s.hi + rv c := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    have h1 : (asif_df_fast2sum s.hi c).hi = add s.hi c := rfl
    have h2 : (asif_df_fast2sum s.hi c).lo = sub c (sub (add s.hi c) s.hi) := rfl
    rw [h1, h2]
    unfold rv
    grind
  refine ⟨r1, r2, ?_⟩
  rw [e]
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

/-- **The last sum.** `Q = 2^k`. -/
theorem rest_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -40 ≤ k.toInt) (k2 : k.toInt ≤ 0)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {Q : Rat} (hQ : Q*2^(-k.toInt).toNat = 1)
    (room : Q*rv v.hi ≤ 11/10) :
    finite (rest v k).hi ∧ finite (rest v k).lo ∧
      Within (2*(rv (rest v k).hi + rv (rest v k).lo) - (2 - Q*(rv v.hi + rv v.lo)))
        ((206*Q + 303*(Q*rv v.hi) + 201)/100/2^48) := by
  obtain ⟨h, l⟩ := v
  dsimp only at *
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨fw, vw⟩ := half_word (k := k) (by omega) (by omega)
  have Q0 : 0 < Q := by
    have N0 : (0:Rat) < 2^(-k.toInt).toNat := Rat.pow_pos (by decide)
    have := Rat.mul_pos (show (0:Rat) < 1 by decide) (Rat.inv_pos.mpr N0)
    grind
  have Q1 : 1/2^40 ≤ Q := by
    have : (2:Rat)^(-k.toInt).toNat ≤ 2^40 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) (show (-k.toInt).toNat ≤ 40 by omega))
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt Q0)
    grind
  have eh : rv (fneg h) = -rv h := rv_neg h
  have el : rv (fneg l) = -rv l := rv_neg l
  have rat : 2^24*(val (fneg l)).natAbs ≤ (val (fneg h)).natAbs := by
    change 2^24*(val (EFT.Lane.neg l)).natAbs ≤ (val (EFT.Lane.neg h)).natAbs
    rw [neg_val, neg_val, Int.natAbs_neg, Int.natAbs_neg]; exact p.ratio
  have P := power_pair (h := fneg h) (l := fneg l) (w := halfWord k) (n := (-k.toInt).toNat + 1) (P := Q/2)
    (finite_neg p.hi) (finite_neg p.lo) fw rat (by omega)
    (by rw [vw, show (148 + k.toInt).toNat = 149 - ((-k.toInt).toNat + 1) by omega]) (by right; rw [eh]; grind) (by rw [eh]; constructor <;> grind)
    (by rw [Rat.pow_succ]; grind)
  rw [eh, el] at P
  obtain ⟨g1, g2, w1, w2, w3⟩ := P
  have QH0 : 0 < Q*rv h := Rat.mul_pos Q0 (by grind)
  have Qle : Q ≤ 100/97*(Q*rv h) := by
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt Q0)
    grind
  have thinQ : Within (Q*rv l) (Q*rv h/2^24) := thin_word p.ratio Q (by constructor <;> grind)
  have m' : -rv l*(Q/2) = -(Q*rv l)/2 := by grind
  have m'' : -rv h*(Q/2) = -(Q*rv h)/2 := by grind
  rw [m'] at w3
  rw [m''] at w1
  have s := word_near (h := fmul (fneg h) (halfWord k)) (l := fmul (fneg l) (halfWord k)) (b := 0x3f800000#32)
    (H := Q*rv h/2) (B := 1) (Z := 44/100) g1 g2 one.1 (by rw [w1]; constructor <;> grind)
    (by clear w1 w2; unfold Within at *; constructor <;> grind) (by rw [one.2]; unfold Within; decide +kernel) (by grind) (by grind)
    (by decide +kernel) (by left; rw [w1, one.2]; grind) (by grind)
  change finite (rest ⟨h, l⟩ k).hi ∧ finite (rest ⟨h, l⟩ k).lo ∧ _ at s
  refine ⟨s.1, s.2.1, ?_⟩
  have s := s.2.2
  rw [w1, one.2] at s
  change Within (rv (rest ⟨h, l⟩ k).hi + rv (rest ⟨h, l⟩ k).lo - _) _ at s
  generalize rv (rest ⟨h, l⟩ k).hi + rv (rest ⟨h, l⟩ k).lo = R at *
  have hu : u = 8388609 / 140737488355328 := rfl
  rw [hu] at s
  have m : Q*(rv h + rv l) = Q*rv h + Q*rv l := by grind
  rw [m]
  clear w1 w2 vw fw p rat eh el hQ
  generalize Q*rv h = A at *
  generalize Q*rv l = E at *
  generalize rv (fmul (fneg l) (halfWord k)) = L at *
  unfold Within at *
  constructor <;> grind

/-! ### Inputs that are checked on their own -/

/-- `e^t` and `2 - e^t`, twice the result for negative and for positive `x`. -/
def lowMix : Mix := ⟨1, 0, 0⟩
def highMix : Mix := ⟨-1, 0, 2⟩

/-- `Hyp.pointOk` does not look at the sign of the result. -/
noncomputable def lowP (t : W) (f : W → Bool) : Bool := lowF t fun y => Nat.blt y.toNat (2^31) && f y
noncomputable def highP (t : W) (f : W → Bool) : Bool := highF t fun y => Nat.blt y.toNat (2^31) && f y

/-- The arguments of the core for the table of hard cases. -/
def mirrored : List W := hardWords.map fneg

theorem neg_neg (w : W) : fneg (fneg w) = w := by
  change (w ^^^ 0x80000000#32) ^^^ 0x80000000#32 = w
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem positive_part {m : Mix} {g : Nat} {s : Int} {y : W}
    (h : (Nat.blt y.toNat (2^31) && between m 2 g s (y.toNat % 2^31)) = true) : between m 2 g s y.toNat = true := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
  rwa [Nat.mod_eq_of_lt (Nat.blt_eq.mp a)] at b

theorem point_low {hard : List W} {g : Nat} {s : Int} {t : W} (ht : Exp.wordOf g s = t) (soft : t ∉ hard)
    (h : Hyp.pointOk lowMix 2 hard lowP g s = true) : between lowMix 2 g s (low t).toNat = true := by
  unfold Hyp.pointOk at h
  rw [forceWord_eq, ht, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact positive_part (lowF_sound h)

theorem point_high {hard : List W} {g : Nat} {s : Int} {t : W} (ht : Exp.wordOf g s = t) (soft : t ∉ hard)
    (h : Hyp.pointOk highMix 2 hard highP g s = true) : between highMix 2 g s (high t).toNat = true := by
  unfold Hyp.pointOk at h
  rw [forceWord_eq, ht, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact positive_part (highF_sound h)

/-- The fields of `-|x| = s/2^g`. -/
def scaleAt (x : W) : Nat := 150 - x.toNat % 2^31 / 2^23
def signifAt (x : W) : Int := -((2^23 + x.toNat % 2^23 : Nat) : Int)
def shaped (x : W) : Bool :=
  decide (val (fneg (mag x)) = signifAt x*2^(149 - scaleAt x)) && decide (scaleAt x ≤ 60)

/-- A negative input. -/
noncomputable def direct (x : W) : Bool :=
  shaped x && lowP x fun y => between lowMix 2 (scaleAt x) (signifAt x) (y.toNat % 2^31)

theorem direct_sound {x : W} (h : direct x = true) :
    shaped x = true ∧ between lowMix 2 (scaleAt x) (signifAt x) (low x).toNat = true := by
  obtain ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨a, positive_part (lowF_sound b)⟩

/-- A row `[x, y]` of the table: the exact value at `x` rounds to `y`. -/
def rowOk (l : List W) : Bool :=
  shaped (at1 l 0#32) && between (cond (neg (at1 l 0#32)) lowMix highMix) 2 (scaleAt (at1 l 0#32))
    (signifAt (at1 l 0#32)) (at1 l 1#32).toNat

theorem rows_ok : ASIF_HARD_LAPLACE_CDF.all rowOk = true := by decide +kernel

end AsIf.Laplace
