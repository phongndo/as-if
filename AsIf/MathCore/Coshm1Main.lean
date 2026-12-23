import AsIf.MathCore.SechMain

/-! The branches of the C function `as_if_coshm1f_cr`. -/

namespace AsIf.Coshm1
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_COSHM1.map fun l => at1 l 0#32

/-- The significand of `a`, as a number in `[1, 2)`. -/
def significand (a : W) : W := (127#32 <<< 23) ||| (a &&& 0x7fffff#32)

/-- What stands for `m^2*a^2/12`, where `m` is the significand. -/
def extra (a : W) : W := cond (BitVec.ule 0x32800000#32 a)
  (fmul (fmul 0x3daaaaab#32 (fmul a a)) (asif_df_2prod (significand a) (significand a)).hi) 0x21800000#32

/-- The result below `2^-13`: `m^2/2`, scaled. -/
def low (a : W) : W :=
  cond (BitVec.ult a 0x20800000#32)
    (asif_mc_scale_df_pow2 ⟨(asif_df_2prod (significand a) (significand a)).hi,
      fadd (asif_df_2prod (significand a) (significand a)).lo (extra a)⟩ ((2#32 * ((a >>> 23) - 127#32)) - 1#32))
    (asif_mc_rto_add3 (asif_df_2prod (significand a) (significand a)).hi (asif_df_2prod (significand a) (significand a)).lo
      (extra a) + (((2#32 * ((a >>> 23) - 127#32)) - 1#32) <<< 23))

/-- `1/2 + y/24 + ...`, where `y` is the square of the argument. -/
def tail (y : DF) : DF :=
  let t : W := y.hi
  let tf : W := (fmaf t 0x2d49cba6#32 0x310f76c7#32)
  let tf := (fmaf t tf 0x3493f27e#32)
  let tf := (fmaf t tf 0x37d00d01#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3ab60b61#32 0xae13e93f#32) (fmul t tf))
  let p := (asif_df_add (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (asif_df_mul p y))
  (asif_df_add_f (asif_df_mul p y) 0x3f000000#32)

/-- `cosh a - 1` as a pair. -/
def delta (a : W) : DF := asif_df_mul (asif_df_2prod a a) (tail (asif_df_2prod a a))

/-- The result from `2^-13` to `1/2`. -/
def near (a : W) : W := fadd (delta a).hi (delta a).lo

/-- The two exponentials `e^(a/2)` and `e^(-a/2)`. -/
def up (a : W) : DF × W := core (fmul 0x3f000000#32 a)
def down (a : W) : DF × W := core (fneg (fmul 0x3f000000#32 a))

/-- `v - w*2^k`. -/
def minus (v w : DF) (k : W) : DF :=
  asif_df_add v ⟨fmul (fneg w.hi) (Sech.power k), fmul (fneg w.lo) (Sech.power k)⟩

/-- `v^2*2^(2k-1)`. -/
def squared (v : DF) (k : W) : W := asif_mc_scale_df_pow2 (asif_df_mul v v) ((2#32 * k) - 1#32)

/-- The result between `1/2` and 36. -/
def middle (a : W) : W := squared (minus (up a).1 (down a).1 ((down a).2 - (up a).2)) (up a).2

/-- The result from 36 on: `e^a/2`. -/
def top (a : W) : W := squared (up a).1 (up a).2

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (BitVec.ult a 0x39000000#32) (low a) (cond (fle a 0x3f000000#32) (near a)
  (cond (fle 0x42100000#32 a) (top a) (middle a)))

/-! The fast evaluation. -/

noncomputable def tailF (y : DF) (f : DF → Bool) : Bool :=
  fmaF y.hi 0x2d49cba6#32 0x310f76c7#32 fun t => fmaF y.hi t 0x3493f27e#32 fun t => fmaF y.hi t 0x37d00d01#32 fun t =>
  mulF y.hi t fun q => dfAddWordF ⟨0x3ab60b61#32, 0xae13e93f#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ q fun p => dfMulF p y fun q => dfAddWordF q 0x3f000000#32 f

theorem tailF_eq (y : DF) (f : DF → Bool) : tailF y f = f (tail y) := by
  simp only [tailF, tail, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def nearF (a : W) (f : W → Bool) : Bool :=
  twoProdF a a fun y => tailF y fun p => dfMulF y p fun d => addF d.hi d.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, delta, twoProdF_eq, tailF_eq, dfMulF_eq, addF_eq]

noncomputable def squaredF (v : DF) (k : Int) (f : W → Bool) : Bool := dfMulF v v fun s => scaleF s.hi s.lo (2*k-1) f

theorem toInt_twice {k : W} (h : -600 ≤ 2*k.toInt - 1) (h' : 2*k.toInt - 1 ≤ 600) :
    ((2#32 * k) - 1#32).toInt = 2*k.toInt - 1 := by
  have e : (2#32 * k).toInt = 2*k.toInt := by
    rw [BitVec.toInt_mul, show (2#32 : W).toInt = 2 by decide, Int.bmod_eq_of_le] <;> omega
  rw [BitVec.toInt_sub, e, show (1#32 : W).toInt = 1 by decide, Int.bmod_eq_of_le] <;> omega

theorem squaredF_sound {v : DF} {k : W} {f : W → Bool} (h : squaredF v k.toInt f = true) : f (squared v k) = true := by
  unfold squaredF at h
  rw [dfMulF_eq] at h
  unfold squared
  generalize asif_df_mul v v = s at *
  obtain ⟨a, b⟩ := s
  have ends : -149 ≤ 2*k.toInt - 1 ∧ 2*k.toInt - 1 ≤ 149 := by
    have h := h
    simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩
  rw [← toInt_twice (by omega) (by omega)] at h
  exact scaleF_sound h

noncomputable def minusF (v w : DF) (k : W) (f : DF → Bool) : Bool := forceWord (Sech.power k) fun s =>
  negF w.hi fun h => negF w.lo fun l => mulF h s fun h => mulF l s fun l => dfAddF v ⟨h, l⟩ f

theorem minusF_eq (v w : DF) (k : W) (f : DF → Bool) : minusF v w k f = f (minus v w k) := by
  simp only [minusF, minus, forceWord_eq, negF_eq, mulF_eq, dfAddF_eq]

noncomputable def farF (a : W) (f : W → Bool) : Bool := mulF 0x3f000000#32 a fun h => coreF h fun k p q =>
  cond (fle 0x42100000#32 a) (squaredF ⟨p, q⟩ k f)
    (negF h fun n => coreF n fun j r s => minusF ⟨p, q⟩ ⟨r, s⟩ (BitVec.ofInt 32 j - BitVec.ofInt 32 k) fun d => squaredF d k f)

theorem farF_sound {a : W} {f : W → Bool} (h : farF a f = true) :
    f (cond (fle 0x42100000#32 a) (top a) (middle a)) = true := by
  unfold farF at h
  rw [mulF_eq] at h
  have h := coreF_sound h
  unfold top middle up down core
  generalize asif_exp_df_scaled ⟨fmul 0x3f000000#32 a, 0#32⟩ = v at *
  obtain ⟨⟨p, q⟩, k⟩ := v
  dsimp only at h ⊢
  cases c : fle 0x42100000#32 a
  · rw [c, cond_f, negF_eq] at h
    rw [cond_f]
    have h := coreF_sound h
    generalize asif_exp_df_scaled ⟨fneg (fmul 0x3f000000#32 a), 0#32⟩ = w at *
    obtain ⟨⟨r, s⟩, j⟩ := w
    dsimp only at h ⊢
    rw [minusF_eq, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
    exact squaredF_sound h
  · rw [c, cond_t] at h
    rw [cond_t]
    exact squaredF_sound h

noncomputable def fast (a : W) (f : W → Bool) : Bool := cond (BitVec.ult a 0x39000000#32) (f (low a))
  (cond (fle a 0x3f000000#32) (nearF a f) (farF a f))

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult a 0x39000000#32 with
  | true => rw [c, cond_t] at h; rw [cond_t]; exact h
  | false =>
    rw [c, cond_f] at h
    rw [cond_f]
    cases c : fle a 0x3f000000#32 with
    | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
    | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x7f800000#32 <|
  cond (BitVec.ult a 0x1a000000#32) 0x00000000#32 <|
  cond (BitVec.ule 0x42b40000#32 a) 0x7f800000#32 <|
  cond (((((at1 ASIF_BLOOM1_COSHM1 (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_COSHM1 (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 k)) 1#32)) none) 14 with
      | some r => r
      | none => o) o

/-- The quotients in the source are these words. -/
theorem quotients : fdiv 0x3f800000#32 0x51a261d9#32 = 0x2d49cba6#32 ∧ fdiv 0x3f800000#32 0x4de467e0#32 = 0x310f76c7#32 ∧
    fdiv 0x3f800000#32 0x4a5d7c00#32 = 0x3493f27e#32 ∧ fdiv 0x3f800000#32 0x471d8000#32 = 0x37d00d01#32 := by
  decide +kernel

theorem unfolded (x : W) : as_if_coshm1f_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_coshm1f_cr
  rw [quotients.1, quotients.2.1, quotients.2.2.1, quotients.2.2.2]
  unfold body outcome low extra significand near delta tail top middle up down minus squared Sech.power core
  dsimp only
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_coshm1f_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_coshm1f_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x7f800000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x1a000000) (x o : W) : body x a o = 0#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x42b40000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) :
    body x a o = 0x7f800000#32 := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x1a000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x1a000000 ≤ a.toNat) (h2 : a.toNat < 0x42b40000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 k)) 1#32)) none) 14 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 14).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_COSHM1 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x1a000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x42b40000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 7)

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

end AsIf.Coshm1
