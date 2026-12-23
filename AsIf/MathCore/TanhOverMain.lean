import AsIf.MathCore.SigmoidDerivMain

/-! The branches of the C function `as_if_tanh_over_xf_cr`. -/

namespace AsIf.TanhOver
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_TANH_OVER_X.map fun l => at1 l 0#32

/-- `1 - y/3 + 2*y^2/15 - ...`, where `y` is the square of the argument. -/
def series (y : DF) : DF :=
  let t : W := y.hi
  let tf : W := (fmaf t 0xbabed1b2#32 0x3b6b69e8#32)
  let tf := (fmaf t tf 0xbc11371b#32)
  let tf := (fmaf t tf 0x3cb327a4#32)
  let p : DF := (asif_df_add_f (DF.mk 0xbd5d0dd1#32 0x300bc8bc#32) (fmul t tf))
  let p := (asif_df_add (DF.mk 0x3e088889#32 0xb1eeeeef#32) (asif_df_mul p y))
  let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p y))
  (asif_df_add_f (asif_df_mul p y) 0x3f800000#32)

/-- The result up to `1/4`. -/
def near (a : W) : W := fadd (series (asif_df_2prod a a)).hi (series (asif_df_2prod a a)).lo

/-- `1 - v*2^k`. -/
def less (v : DF) (k : W) : DF := asif_df_add_f ⟨fneg (Sech.shifted v k).hi, fneg (Sech.shifted v k).lo⟩ 0x3f800000#32

/-- `(1 - v*2^k)/((1 + v*2^k)*a)`. -/
def ratio (v : DF) (k a : W) : DF := asif_df_div (less v k) (asif_df_mul_f (SigmoidDeriv.under v k) a)

/-- The result between `1/4` and 20. The core takes `-2a`. -/
def middle (a : W) : W :=
  fadd (ratio (core (fmul (fneg 0x40000000#32) a)).1 (core (fmul (fneg 0x40000000#32) a)).2 a).hi
    (ratio (core (fmul (fneg 0x40000000#32) a)).1 (core (fmul (fneg 0x40000000#32) a)).2 a).lo

/-- The significand of a word as a number in `[1, 2)`. -/
def significand (a : W) : W := (127#32 <<< 23) ||| (a &&& 0x7fffff#32)

/-- `1/a`, in two steps where `a` is so large that the quotient may be subnormal. -/
def top (a : W) : W := cond (BitVec.ult a 0x7e800000#32) (fdiv 0x3f800000#32 a)
  (asif_mc_scale_df_pow2 (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨significand a, 0x00000000#32⟩) (-((a >>> 23) - 127#32)))

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (fle a 0x3e800000#32) (near a) (middle a)

/-! The fast evaluation. -/

noncomputable def nearF (a : W) (f : W → Bool) : Bool := twoProdF a a fun y =>
  fmaF y.hi 0xbabed1b2#32 0x3b6b69e8#32 fun t => fmaF y.hi t 0xbc11371b#32 fun t => fmaF y.hi t 0x3cb327a4#32 fun t =>
  mulF y.hi t fun q => dfAddWordF ⟨0xbd5d0dd1#32, 0x300bc8bc#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3e088889#32, 0xb1eeeeef#32⟩ q fun p => dfMulF p y fun q => dfAddF ⟨0xbeaaaaab#32, 0x322aaaab#32⟩ q fun p =>
  dfMulF p y fun q => dfAddWordF q 0x3f800000#32 fun r => addF r.hi r.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, series, twoProdF_eq, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def farF (a : W) (f : W → Bool) : Bool := mulF (fneg 0x40000000#32) a fun n => coreF n fun k h l =>
  forceWord (Sech.power (BitVec.ofInt 32 k)) fun w => mulF h w fun p => mulF l w fun q => negF p fun p' => negF q fun q' =>
  dfAddWordF ⟨p', q'⟩ 0x3f800000#32 fun m => dfAddWordF ⟨p, q⟩ 0x3f800000#32 fun d => dfMulWordF d a fun d =>
  dfDivF m d fun r => addF r.hi r.lo f

theorem farF_sound {a : W} {f : W → Bool} (h : farF a f = true) : f (middle a) = true := by
  unfold farF at h
  rw [mulF_eq] at h
  have h := coreF_sound h
  unfold middle core
  generalize asif_exp_df_scaled ⟨fmul (fneg 0x40000000#32) a, 0#32⟩ = r at *
  obtain ⟨⟨p, q⟩, k⟩ := r
  dsimp only at h ⊢
  rw [forceWord_eq, mulF_eq, mulF_eq, negF_eq, negF_eq, dfAddWordF_eq, dfAddWordF_eq, dfMulWordF_eq, dfDivF_eq, addF_eq,
    BitVec.ofInt_toInt] at h
  exact h

noncomputable def fast (a : W) (f : W → Bool) : Bool := cond (fle a 0x3e800000#32) (nearF a f) (farF a f)

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : fle a 0x3e800000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

/-- The quotients in the source are these words. -/
theorem quotients : fdiv (fneg 0x4962f210#32) 0x4e183bbc#32 = 0xbabed1b2#32 ∧
    fdiv 0x46aaa800#32 0x4ab99466#32 = 0x3b6b69e8#32 ∧ fdiv (fneg 0x44acc000#32) 0x48184540#32 = 0xbc11371b#32 ∧
    fdiv 0x42780000#32 0x45313000#32 = 0x3cb327a4#32 := by decide +kernel

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ult a 0x39000000#32) 0x3f800000#32 <|
  cond (BitVec.ule 0x41a00000#32 a) (top a) <|
  cond (((((at1 ASIF_BLOOM1_TANH_OVER_X (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_TANH_OVER_X (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 k)) 1#32)) none) 12 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_tanh_over_xf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_tanh_over_xf_cr
  rw [quotients.1, quotients.2.1, quotients.2.2.1, quotients.2.2.2]
  unfold body outcome top significand near series middle ratio less SigmoidDeriv.under Sech.shifted Sech.power core
  dsimp only
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_tanh_over_xf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_tanh_over_xf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x00000000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x39000000) (x o : W) : body x a o = 0x3f800000#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x41a00000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) :
    body x a o = (top a) := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x41a00000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 k)) 1#32)) none) 12 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 12).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_TANH_OVER_X (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x41a00000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 6)

/-- Both signs of a magnitude are in the table. -/
theorem hard_signs : (hardMags.all fun a => hardWords.contains a && hardWords.contains (a + 0x80000000#32)) = true ∧
    (hardWords.all fun x => hardMags.contains (x &&& 0x7fffffff#32)) = true := by decide +kernel

theorem hard_mag {x : W} (h : x ∈ hardWords) : (x &&& 0x7fffffff#32) ∈ hardMags :=
  List.contains_iff_mem.mp (List.all_eq_true.mp hard_signs.2 x h)

/-- A magnitude of the table brings both of its signs. -/
theorem hard_both {x : W} (h : (x &&& 0x7fffffff#32) ∈ hardWords) : x ∈ hardWords := by
  have m := List.all_eq_true.mp hard_signs.1 _ (hard_mag h)
  have e := mag_eq x
  have idem : (x &&& 0x7fffffff#32) &&& 0x7fffffff#32 = x &&& 0x7fffffff#32 := by rw [BitVec.and_assoc]; rfl
  rw [idem, Bool.and_eq_true] at m
  have lt := x.isLt
  by_cases s : x.toNat < 2^31
  · have : x = x &&& 0x7fffffff#32 := BitVec.eq_of_toNat_eq (by rw [e]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.1
  · have : x = (x &&& 0x7fffffff#32) + 0x80000000#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.2

end AsIf.TanhOver
