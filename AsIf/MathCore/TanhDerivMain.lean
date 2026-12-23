import AsIf.MathCore.SigmoidDerivMain

/-! The branches of the C function `as_if_tanh_derivf_cr`. Its arithmetic is that of `as_if_sigmoid_derivf_cr` at `2x`. -/

namespace AsIf.TanhDeriv
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.SigmoidDeriv (middle tail power powerF powerF_sound)

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_TANH_DERIV.map fun l => at1 l 0#32

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W :=
  cond (fle 0x41900000#32 a) (tail (fmul (fneg 0x40000000#32) a) 2#32) (middle (fmul (fneg 0x40000000#32) a) 2#32)

/-- The fast evaluation at the doubled argument. -/
noncomputable def fast (b : W) (f : W → Bool) : Bool := powerF 2#32 b f

theorem fast_sound {b : W} {f : W → Bool} (h : fast b f = true) : f (power 2#32 b) = true :=
  powerF_sound (by decide) (by decide) h

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ult a 0x39000000#32) 0x3f800000#32 <|
  cond (BitVec.ule 0x42540000#32 a) 0x00000000#32 <|
  cond (((((at1 ASIF_BLOOM1_TANH_DERIV (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_TANH_DERIV (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 k)) 1#32)) none) 32 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_tanh_derivf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  unfold as_if_tanh_derivf_cr
  unfold body outcome tail middle SigmoidDeriv.ratio SigmoidDeriv.under Sech.shifted Sech.power core
  dsimp only
  congr 4

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_tanh_derivf_cr x = fadd x x := by
  rw [unfolded, nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_tanh_derivf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x00000000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x39000000) (x o : W) : body x a o = 0x3f800000#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x42540000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) :
    body x a o = 0x00000000#32 := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x42540000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 k)) 1#32)) none) 32 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 32).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_TANH_DERIV (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x39000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x42540000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := (hardWords.take 16)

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

end AsIf.TanhDeriv
