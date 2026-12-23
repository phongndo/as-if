import AsIf.MathCore.AtanMain
import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.SinhFar

/-!
`as_if_gumbel_cdff_cr`: its branches, its arithmetic for the kernel, and the two exponentials on words. The result is
`exp (-exp (-x))`.
-/

namespace AsIf.Gumbel
open MathCore Real32 Model EFT EFT.Lane Grid Alg Hyp
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-! ### The branches -/

/-- The word of `2^k`. -/
def scaleWord (k : W) : W := (k + 127#32) <<< 23

/-- `-v*2^k`, the argument of the second exponential. -/
def arg (v : DF) (k : W) : DF := ⟨fmul (fneg v.hi) (scaleWord k), fmul (fneg v.lo) (scaleWord k)⟩

/-- `-e^t`. -/
def inner (t : W) : DF := arg (asif_exp_df_scaled ⟨t, 0#32⟩).1 (asif_exp_df_scaled ⟨t, 0#32⟩).2

def next (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_exp_df_scaled (inner (fneg x))).1 (asif_exp_df_scaled (inner (fneg x))).2

def neg (x : W) : Bool := (x >>> 31) != 0

def bloom (x : W) : Bool :=
  let h1 := (x * 0x9e3779b1#32) >>> 24
  let h2 := (x * 0x85ebca6b#32) >>> 24
  (((at1 ASIF_BLOOM1_GUMBEL_CDF (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_GUMBEL_CDF (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32 != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_GUMBEL_CDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_GUMBEL_CDF (BitVec.ofNat 32 k)) 1#32)) none) 22

/-- The text of the C function after its table. -/
def raw (x : W) : W :=
  match asif_exp_df_scaled ⟨fneg x, 0#32⟩ with
  | (v, k) => match asif_exp_df_scaled ⟨fmul (fneg v.hi) ((k + 127#32) <<< 23), fmul (fneg v.lo) ((k + 127#32) <<< 23)⟩ with
    | (r, q) => asif_mc_scale_df_pow2 r q

theorem raw_eq (x : W) : raw x = next x := by
  unfold raw next inner
  generalize asif_exp_df_scaled ⟨fneg x, 0#32⟩ = p
  obtain ⟨v, k⟩ := p
  dsimp only
  rw [show (⟨fmul (fneg v.hi) ((k + 127#32) <<< 23), fmul (fneg v.lo) ((k + 127#32) <<< 23)⟩ : DF) = arg v k from rfl]

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_mc_scale_df_pow2 asif_exp_df_scaled search at1 at2 in
theorem shape (x : W) : as_if_gumbel_cdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) (cond (neg x) 0#32 0x3f800000#32)
    (cond ((neg x) && BitVec.ule 0x40a00000#32 (mag x)) 0#32
    (cond ((!(neg x)) && BitVec.ule 0x41a00000#32 (mag x)) 0x3f800000#32
    (cond (BitVec.ult (mag x) 0x31800000#32) 0x3ebc5ab2#32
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

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_gumbel_cdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) :
    as_if_gumbel_cdff_cr x = cond (neg x) 0#32 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h,
    show BitVec.ult 0x7f800000#32 0x7f800000#32 = false by decide, cond_f,
    show ((0x7f800000#32 : W) == 0x7f800000#32) = true by decide, cond_t]

theorem not_inf (h : x.toNat % 2^31 < 0x7f800000) : BitVec.ult 0x7f800000#32 (mag x) = false ∧
    (mag x == 0x7f800000#32) = false := by
  rw [← mag_toNat] at h
  refine ⟨ult_f (by change _ ≤ 0x7f800000; omega), ?_⟩
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)

theorem eq_small (s : 2^31 ≤ x.toNat) (lo : 0x40a00000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_gumbel_cdff_cr x = 0#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  have m := mag_toNat x
  rw [shape, i, j, neg_eq, decide_eq_true s, ule_t (a := 0x40a00000#32) (by change 0x40a00000 ≤ _; omega)]
  rfl

theorem eq_large (pos : x.toNat < 2^31) (lo : 0x41a00000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_gumbel_cdff_cr x = 0x3f800000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  have m := mag_toNat x
  rw [shape, i, j, neg_eq, decide_eq_false (by omega), ule_t (a := 0x41a00000#32) (by change 0x41a00000 ≤ _; omega)]
  rfl

/-- The two comparisons with the ends of the range. -/
theorem in_range (pos : x.toNat < 2^31 → x.toNat < 0x41a00000) (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    ((neg x) && BitVec.ule 0x40a00000#32 (mag x)) = false ∧
      ((!(neg x)) && BitVec.ule 0x41a00000#32 (mag x)) = false := by
  have m := mag_toNat x
  rw [neg_eq]
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · have := pos s
    rw [ule_f (a := 0x41a00000#32) (by change _ < 0x41a00000; omega), decide_eq_false (by omega)]
    exact ⟨rfl, rfl⟩
  · have := negs s
    rw [ule_f (a := 0x40a00000#32) (by change _ < 0x40a00000; omega), decide_eq_true s]
    exact ⟨rfl, rfl⟩

theorem eq_tiny (h : x.toNat % 2^31 < 0x31800000) : as_if_gumbel_cdff_cr x = 0x3ebc5ab2#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  obtain ⟨c, d⟩ := in_range (x := x) (by omega) (by omega)
  have m := mag_toNat x
  rw [shape, i, j, c, d, ult_t (by change _ < 0x31800000; omega)]
  rfl

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_GUMBEL_CDF.map fun l => at1 l 0#32

theorem lookup_hit : ∀ l ∈ ASIF_HARD_GUMBEL_CDF, bloom (at1 l 0#32) = true ∧
    lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss (h : x ∉ hardWords) : lookup x = none :=
  Alg.table_none 22 h (by decide +kernel)

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0x31800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (pos : x.toNat < 2^31 → x.toNat < 0x41a00000) (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    (∃ l ∈ ASIF_HARD_GUMBEL_CDF, x = at1 l 0#32 ∧ as_if_gumbel_cdff_cr x = at1 l 1#32) ∨
    (x ∉ hardWords ∧ as_if_gumbel_cdff_cr x = next x) := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  obtain ⟨c, d⟩ := in_range pos negs
  have m := mag_toNat x
  rw [shape, i, j, c, d, ult_f (by change 0x31800000 ≤ _; omega)]
  by_cases h : x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    refine .inl ⟨l, hl, rfl, ?_⟩
    simp only [cond_f, cond_t]
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    simp only [cond_f]
    cases bloom x with
    | false => rw [cond_f]
    | true => rw [cond_t]

/-! ### The same steps, for the kernel -/

/-- The second exponential and its scaling. -/
noncomputable def lastF (a b : W) (f : W → Bool) : Bool :=
  dfMulF ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨a, b⟩ fun t => Exp.powerFast t.hi t.lo fun n h l =>
  forceInt (n/64) fun k => scaleF h l k f

noncomputable def nextF (x : W) (f : W → Bool) : Bool := negF x fun t => coreF t fun k h l =>
  forceWord (scaleWord (BitVec.ofInt 32 k)) fun s => negF h fun h => negF l fun l => mulF h s fun a => mulF l s fun b =>
  lastF a b f

section
attribute [local irreducible] asif_exp_df_scaled asif_mc_scale_df_pow2 Exp.power fadd fmul fneg

theorem lastF_sound {a b : W} {f : W → Bool} (h : lastF a b f = true) :
    f (asif_mc_scale_df_pow2 (asif_exp_df_scaled ⟨a, b⟩).1 (asif_exp_df_scaled ⟨a, b⟩).2) = true := by
  unfold lastF at h
  rw [dfMulF_eq, Exp.product_eq] at h
  obtain ⟨n, -, e, ok⟩ := Exp.powerFast_sound h
  rw [forceInt_eq, ← e] at ok
  have ok := scaleF_sound ok
  rw [Exp.core_eq]
  exact ok

theorem nextF_sound {f : W → Bool} (h : nextF x f = true) : f (next x) = true := by
  unfold nextF at h
  rw [negF_eq] at h
  have h := coreF_sound h
  simp only [forceWord_eq, negF_eq, mulF_eq, BitVec.ofInt_toInt] at h
  have h := lastF_sound h
  unfold next inner arg
  exact h
end

/-! ### The argument of the second exponential -/

theorem scale_word {k : W} (k1 : -40 ≤ k.toInt) (k2 : k.toInt ≤ 10) :
    finite (scaleWord k) ∧ val (scaleWord k) = 2^(149 + k.toInt).toNat := by
  have all : ((List.range 51).all fun i => decide ((scaleWord (BitVec.ofInt 32 ((i:Int)-40))).toNat % 2^31 < F.inf ∧
      val (scaleWord (BitVec.ofInt 32 ((i:Int)-40))) = 2^(149 + ((i:Int)-40)).toNat)) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt+40).toNat (List.mem_range.mpr (by omega)))
  rw [show (((k.toInt+40).toNat : Nat) : Int) - 40 = k.toInt by omega, BitVec.ofInt_toInt] at h
  exact h

/-- **A pair near 1 times a power of two.** The high word is exact, and the words stay a pair. -/
theorem scaled_pair {h l w : W} (fh : finite h) (fl : finite l) (fw : finite w) (ratio : 2^24*(val l).natAbs ≤ (val h).natAbs)
    {p : Nat} (p1 : 100 ≤ p) (p2 : p ≤ 160) (vw : val w = 2^p) (lo : 2^147 ≤ (val h).natAbs) (hi : (val h).natAbs ≤ 2^151) :
    finite (fmul h w) ∧ finite (fmul l w) ∧ val (fmul h w)*2^149 = val h*2^p ∧
      2^24*(val (fmul l w)).natAbs ≤ (val (fmul h w)).natAbs := by
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fh
  have s2 : 123 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^122 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have s3 : s ≤ 151 := by
    apply Nat.le_of_not_lt
    intro lt
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with z | z
      · rw [z, Nat.zero_mul] at e; omega
      · exact z
    have : 1*2^152 ≤ m*2^s := Nat.mul_le_mul m0 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  -- `y` is the exact high word.
  have sp : (2:Int)^s*2^p = 2^(s+p-149)*713623846352979940529142984724747568191373312 := by
    rw [show (713623846352979940529142984724747568191373312 : Int) = 2^149 by decide +kernel, ← Int.pow_add, ← Int.pow_add,
      show s+p-149+149 = s+p by omega]
  have hv : ∃ y : Int, val h*2^p = y*2^149 ∧ y.natAbs = m*2^(s+p-149) := by
    rcases Int.natAbs_eq (val h) with c | c
    · refine ⟨((m*2^(s+p-149) : Nat) : Int), ?_, Int.natAbs_natCast _⟩
      rw [c, e]; push_cast; rw [Int.mul_assoc, sp, Int.mul_assoc]
    · refine ⟨-((m*2^(s+p-149) : Nat) : Int), ?_, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
      rw [c, e]; push_cast; rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, sp, Int.mul_assoc]
  obtain ⟨y, hy, ya⟩ := hv
  obtain ⟨g1, v1⟩ := mul_exact (y := y) fh fw (by rw [vw, hy]) (fits_of m (s+p-149) ya (by omega) (by omega))
  -- `2^-24` of the high word is a word, and it bounds the low word.
  obtain ⟨c, hc, vc⟩ : Fits F ((m*2^(s+p-173) : Nat) : Int) :=
    fits_of m (s+p-173) (Int.natAbs_natCast _) (by omega) (by omega)
  rw [Int.natAbs_natCast] at vc
  have q1 : m*2^(s+p-149) = 2^24*(m*2^(s+p-173)) := by
    rw [show s+p-149 = 24+(s+p-173) by omega, Nat.pow_add, Nat.mul_left_comm]
  have hp : (val h).natAbs*2^p = 2^149*(m*2^(s+p-149)) := by
    have := congrArg Int.natAbs hy
    rw [Int.natAbs_mul, Int.natAbs_mul, ya, Int.natAbs_pow, Int.natAbs_pow] at this
    rw [Nat.mul_comm (2^149)]; exact this
  have small : (val l*2^p).natAbs ≤ 2^149*(m*2^(s+p-173)) := by
    have a := Nat.mul_le_mul_right (2^p) ratio
    rw [hp, q1, Nat.mul_assoc, Nat.mul_left_comm (2^149)] at a
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_of_mul_le_mul_left a (by decide)
  have rnd := mul_result fl fw
  rw [vw] at rnd
  have cap : round F (Product.scale F) (val l*2^p).natAbs ≤ c := by
    have ex := round_exact F (show 0 < 1 by decide) (Nat.le_of_lt hc)
    rw [Nat.one_mul, vc] at ex
    rw [← ex, show Product.scale F = 2^149 by decide]
    exact round_mono F (by decide) (by decide) (by omega)
  have g2 : finite (fmul l w) := rnd.iff.mpr (Nat.lt_of_le_of_lt cap hc)
  have mg := (rnd.spec g2).mag
  have low : (val (fmul l w)).natAbs ≤ m*2^(s+p-173) := by
    change (val (mul l w)).natAbs ≤ _
    rw [← mg, ← vc]
    exact value_le.mpr cap
  refine ⟨g1, g2, ?_, ?_⟩
  · change val (mul h w)*2^149 = _; rw [v1, hy]
  · change _ ≤ (val (mul h w)).natAbs; rw [v1, ya, q1]; exact Nat.mul_le_mul_left _ low

end AsIf.Gumbel

/-! ### The second exponential far below the range -/

namespace AsIf.Gumbel
open Real32 Model Model.Model Program EFT EFT.Lane MathCore Grid
open AsIf.Exp (reduction binade productClose product rate Power power_spec core_eq product_signed rv_bound bound_rv natAbs_rat)

theorem product_wide : check (2^(168-70)) reduction (binade true 168) (productClose true 168) = true := by decide +kernel

/-- `Exp.core_words` for arguments from -149 to -128. -/
theorem core_wide {a : DF} (fa : finite a.hi) (fb : finite a.lo) (ratio : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (neg : val a.hi < 0) (lo : 2^156 ≤ (val a.hi).natAbs) (hi : (val a.hi).natAbs ≤ 149*2^149) :
    Power ((rv a.hi + rv a.lo)*((rate:Rat)/2^100)) (7*2^8/2^48) (asif_exp_df_scaled a).1 (asif_exp_df_scaled a).2 := by
  have r : AsIf.Exp.Pair (product a).hi (product a).lo ∧ Within (rv (product a).hi*unit) ((2^169 : Nat) : Rat) ∧
      Within ((rv (product a).hi + rv (product a).lo - (rv a.hi + rv a.lo)*((rate : Rat)/2^100))*unit)
        ((7*2^120 : Nat) : Rat) :=
    product_signed true fa fb ratio (A := 168) (by omega) product_wide
      (by rw [Bool.cond_true]; change (2:Int)^167 ≤ _; omega) (by rw [Bool.cond_true]; omega)
  obtain ⟨p, big, near⟩ := r
  have up := unit_pos
  have near : Within (rv (product a).hi + rv (product a).lo - (rv a.hi + rv a.lo)*((rate : Rat)/2^100)) (7*2^8/2^48) := by
    rw [show ((7*2^120 : Nat) : Rat) = 7*2^8/2^48*unit by decide +kernel] at near
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  have big : Within (rv (product a).hi) (2^158/2^149) := by
    rw [show ((2^169 : Nat) : Rat) = 2^158/2^149*unit by decide +kernel] at big
    unfold Within at *
    constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind
  have tl := rv_bound (show (val (product a).lo).natAbs ≤ 2^134 by have := bound_rv big; have := p.ratio; omega)
  have al := rv_bound (show (val a.lo).natAbs ≤ 2^134 by omega)
  have ah : Within (rv a.hi) 149 := by
    have h := natAbs_rat hi
    push_cast at h
    unfold rv
    unfold Within at *
    constructor <;> grind
  have bq : Within ((rate:Rat)/2^100) (14427/10000) := by constructor <;> decide +kernel
  have s := (ah.add al).mul bq
  have top : (val (product a).hi).natAbs ≤ 2^157 := by
    apply bound_rv
    rw [show (2^134/2^149 : Rat) = 1/32768 by decide +kernel] at *
    rw [show (2^157/2^149 : Rat) = 256 by decide +kernel]
    generalize (rv a.hi + rv a.lo)*((rate : Rat)/2^100) = z at *
    unfold Within at *
    constructor <;> grind
  rw [core_eq]
  obtain ⟨pair, n, r, T, h1, h2, h3, h4⟩ := power_spec p top
  refine ⟨pair, n, r, T, h1, h2, ?_, h4⟩
  generalize (rv a.hi + rv a.lo)*((rate : Rat)/2^100) = z at *
  unfold Within at *
  constructor <;> grind

end AsIf.Gumbel
