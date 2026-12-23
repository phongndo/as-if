import AsIf.MathCore.Coshm1Main

/-! The branches of the C function `as_if_sinh_over_xf_cr`. -/

namespace AsIf.SinhOver
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.Coshm1 (minus minusF minusF_eq)

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_SINH_OVER_X.map fun l => at1 l 0#32

/-- `1 + y/6 + y^2/120 + ...`, where `y` is the square of the argument. -/
def series (y : DF) : DF :=
  let t : W := y.hi
  let tf : W := (fmaf t 0x2b573f9f#32 0x2f309231#32)
  let tf := (fmaf t tf 0x32d7322b#32)
  let tf := (fmaf t tf 0x3638ef1d#32)
  let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3a682a#32) (fmul t tf))
  let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeef0#32) (asif_df_mul p y))
  let p := (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p y))
  (asif_df_add_f (asif_df_mul p y) 0x3f800000#32)

/-- The result up to `1/2`. -/
def near (a : W) : W := fadd (series (asif_df_2prod a a)).hi (series (asif_df_2prod a a)).lo

/-- `v/a*2^(k-1)`. -/
def shared (v : DF) (a k : W) : W := asif_mc_scale_df_pow2 (asif_df_div v ⟨a, 0#32⟩) (k - 1#32)

/-- The result between `1/2` and 20. -/
def middle (a : W) : W := shared (minus (core a).1 (core (fneg a)).1 ((core (fneg a)).2 - (core a).2)) a (core a).2

/-- The result from 20 on: `e^a/(2a)`. -/
def top (a : W) : W := shared (core a).1 a (core a).2

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (fle a 0x3f000000#32) (near a) (cond (fle 0x41a00000#32 a) (top a) (middle a))

/-! The fast evaluation. -/

noncomputable def nearF (a : W) (f : W → Bool) : Bool := twoProdF a a fun y =>
  fmaF y.hi 0x2b573f9f#32 0x2f309231#32 fun t => fmaF y.hi t 0x32d7322b#32 fun t => fmaF y.hi t 0x3638ef1d#32 fun t =>
  mulF y.hi t fun q => dfAddWordF ⟨0x39500d01#32, 0xac3a682a#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3c088889#32, 0xafeeeef0#32⟩ q fun p => dfMulF p y fun q => dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q fun p =>
  dfMulF p y fun q => dfAddWordF q 0x3f800000#32 fun r => addF r.hi r.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, series, twoProdF_eq, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def sharedF (v : DF) (a : W) (k : Int) (f : W → Bool) : Bool :=
  dfDivF v ⟨a, 0#32⟩ fun q => scaleF q.hi q.lo (k-1) f

theorem toInt_pred {k : W} (h : k.toInt - 1 ≤ 600) (h' : -600 ≤ k.toInt - 1) : (k - 1#32).toInt = k.toInt - 1 := by
  rw [BitVec.toInt_sub, show (1#32 : W).toInt = 1 by decide, Int.bmod_eq_of_le] <;> omega

theorem sharedF_sound {v : DF} {a k : W} {f : W → Bool} (h : sharedF v a k.toInt f = true) :
    f (shared v a k) = true := by
  unfold sharedF at h
  rw [dfDivF_eq] at h
  unfold shared
  generalize asif_df_div v ⟨a, 0#32⟩ = s at *
  obtain ⟨p, q⟩ := s
  have ends : -149 ≤ k.toInt - 1 ∧ k.toInt - 1 ≤ 149 := by
    have h := h
    simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩
  rw [← toInt_pred (by omega) (by omega)] at h
  exact scaleF_sound h

noncomputable def farF (a : W) (f : W → Bool) : Bool := coreF a fun k p q =>
  cond (fle 0x41a00000#32 a) (sharedF ⟨p, q⟩ a k f)
    (negF a fun n => coreF n fun j r s => minusF ⟨p, q⟩ ⟨r, s⟩ (BitVec.ofInt 32 j - BitVec.ofInt 32 k) fun d => sharedF d a k f)

theorem farF_sound {a : W} {f : W → Bool} (h : farF a f = true) :
    f (cond (fle 0x41a00000#32 a) (top a) (middle a)) = true := by
  unfold farF at h
  have h := coreF_sound h
  unfold top middle core
  generalize asif_exp_df_scaled ⟨a, 0#32⟩ = v at *
  obtain ⟨⟨p, q⟩, k⟩ := v
  dsimp only at h ⊢
  cases c : fle 0x41a00000#32 a
  · rw [c, cond_f, negF_eq] at h
    rw [cond_f]
    have h := coreF_sound h
    generalize asif_exp_df_scaled ⟨fneg a, 0#32⟩ = w at *
    obtain ⟨⟨r, s⟩, j⟩ := w
    dsimp only at h ⊢
    rw [minusF_eq, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
    exact sharedF_sound h
  · rw [c, cond_t] at h
    rw [cond_t]
    exact sharedF_sound h

noncomputable def fast (a : W) (f : W → Bool) : Bool := cond (fle a 0x3f000000#32) (nearF a f) (farF a f)

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : fle a 0x3f000000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

/-- The quotients in the source are these words. -/
theorem quotients : fdiv 0x3f800000#32 0x53983bbc#32 = 0x2b573f9f#32 ∧
    fdiv 0x3f800000#32 0x4fb99466#32 = 0x2f309231#32 ∧
    fdiv 0x3f800000#32 0x4c184540#32 = 0x32d7322b#32 ∧
    fdiv 0x3f800000#32 0x48b13000#32 = 0x3638ef1d#32 := by
  decide +kernel

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x7f800000#32 <|
  cond (BitVec.ult a 0x39000000#32) 0x3f800000#32 <|
  cond (BitVec.ule 0x42bc0000#32 a) 0x7f800000#32 <|
  cond (((((at1 ASIF_BLOOM1_SINH_OVER_X (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_SINH_OVER_X (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 k)) 1#32)) none) 16 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_sinh_over_xf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_sinh_over_xf_cr
  rw [quotients.1, quotients.2.1, quotients.2.2.1, quotients.2.2.2]
  unfold body outcome near series middle top minus shared Sech.power core
  dsimp only
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_sinh_over_xf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_sinh_over_xf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x7f800000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x39000000) (x o : W) : body x a o = 0x3f800000#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x42bc0000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) :
    body x a o = 0x7f800000#32 := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x42bc0000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 k)) 1#32)) none) 16 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 16).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SINH_OVER_X (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x42bc0000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 8)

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

end AsIf.SinhOver
