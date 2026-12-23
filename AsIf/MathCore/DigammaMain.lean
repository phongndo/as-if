import AsIf.MathCore.Source
import AsIf.MathCore.AlgTools
import AsIf.MathCore.Expm1Eval

/-! The branches of `as_if_digammaf_cr`. -/

namespace AsIf.Digamma
open MathCore EFT EFT.Lane Alg Grid

set_option Elab.async false

def hardWords : List W := ASIF_HARD_DIGAMMA.map fun l => at1 l 0#32

noncomputable def isHard (x : W) : Bool := hardWords.any fun h => Nat.beq h.toNat x.toNat

theorem isHard_mem {x : W} (h : isHard x = true) : x ∈ hardWords := by
  obtain ⟨y, m, e⟩ := List.any_eq_true.mp h
  rw [← BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e)]; exact m

/-- The inputs `±(2^23+i)*2^E/2^23` for `E = b-64`. -/
def word (neg : Bool) (b i : Nat) : W := BitVec.ofNat 32 (cond neg (2^31) 0 + (b+63)*2^23 + i)

/-- The magnitude of the input. -/
def mag (x : W) : W := x &&& 0x7fffffff#32

/-- The significand and the exponent of a small input. -/
def split (x : W) : W × W :=
  let ax := mag x
  cond (BitVec.ult ax 0x800000#32)
    (let lz := clz ax - 8#32
    ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32), -126#32 - lz))
    ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32), (ax >>> 23) - 127#32)

def flip (s : Bool) (r : DF) : DF := cond s ⟨fneg r.hi, fneg r.lo⟩ r

/-- The magnitude times `2^-k` for `|x| < 2^-26`. -/
def small (x : W) : DF :=
  let s := split x
  let r := flip (!(x &&& 0x80000000#32 != 0)) (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨s.1, 0#32⟩)
  cond (BitVec.ule 0x26800000#32 (mag x))
    (asif_df_add r (asif_df_mul_f ⟨0xbf13c468#32, 0x31e4127a#32⟩ ((s.2 + 127#32) <<< 23))) r

/-- `π*cot (π*r)` for `|r| ≤ 1/2`. -/
def cotOf (r : W) : DF :=
  let ar := fabsf r
  let pi : DF := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩
  let t := cond (fle ar 0x3e800000#32) (asif_mc_sincos_reduced (asif_df_mul_f pi ar))
    (asif_mc_sincos_reduced (asif_df_mul_f pi (fsub 0x3f000000#32 ar))).swap
  flip (flt r 0#32) (asif_df_mul pi (asif_df_div t.2 t.1))

/-- The pair for `x < 0`. -/
def left (x : W) : DF :=
  let t := cotOf (fsub x (rintf x))
  asif_df_add (asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x))) ⟨fneg t.hi, fneg t.lo⟩

/-- The function without the table and the special inputs. -/
def next (x : W) : W :=
  cond (BitVec.ult (mag x) 0x32800000#32) (asif_mc_scale_df_pow2 (small x) (-(split x).2))
    <|
  cond (!(x &&& 0x80000000#32 != 0))
    (cond (BitVec.ule 0x57800000#32 x) (as_if_logf_cr x)
      (let r := asif_digamma_pos_df ⟨x, 0#32⟩
      fadd r.hi r.lo))
    <|
  cond (feq (fsub x (rintf x)) 0#32) 0x7fc00000#32
    (let r := left x
    fadd r.hi r.lo)

/-- The inputs that reach the table. -/
structure Regular (x : W) : Prop where
  lo : 0x200000 < x.toNat % 2^31
  hi : x.toNat % 2^31 < 0x7f800000
  neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x4b000000

theorem left_f {x : W} (h : Regular x) :
    ((x &&& 0x80000000#32 != 0) && BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32)) = false := by
  rw [sign_test]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ule_mag_f (by have := h.neg s; simp; omega), Bool.and_false]
  · rw [decide_eq_false s, Bool.false_and]

theorem ule_small {x n : W} (h : n.toNat < x.toNat % 2^31) : BitVec.ule (x &&& 0x7fffffff#32) n = false := by
  rw [BitVec.ule, mag_eq]; exact decide_eq_false (by omega)

theorem next_eq {x : W} (h : Regular x) (soft : x ∉ hardWords) : as_if_digammaf_cr x = next x := by
  have none := table_none 102 soft (by decide +kernel)
  have := h.lo
  have := h.hi
  unfold as_if_digammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f,
    left_f h, cond_f, ule_small (by simp; omega), cond_f, none]
  refine (Bool.cond_self _ _).trans ?_
  unfold next left cotOf small split flip mag
  dsimp only
  cases BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32
  · cases (x &&& 0x80000000#32 != 0)
    · cases BitVec.ule 0x57800000#32 x <;> rfl
    · cases feq (fsub x (rintf x)) 0#32
      · cases fle (fabsf (fsub x (rintf x))) 0x3e800000#32 <;> cases flt (fsub x (rintf x)) 0#32 <;> rfl
      · rfl
  · cases (x &&& 0x80000000#32 != 0) <;> cases BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32 <;>
      cases BitVec.ule 0x26800000#32 (x &&& 0x7fffffff#32) <;> rfl

/-! The other inputs. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_digammaf_cr x = fadd x x := by
  unfold as_if_digammaf_cr
  dsimp only
  rw [ult_mag_t (by simp; omega), cond_t]

/-- The negative numbers from `-2^23` on are integers. -/
theorem of_left {x : W} (s : 2^31 ≤ x.toNat) (lo : 0x4b000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_digammaf_cr x = 0x7fc00000#32 := by
  unfold as_if_digammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f,
    sign_test, decide_eq_true s, Bool.true_and, ule_mag_t (by simp; omega), cond_t]

theorem mag_ule_t {x n : W} (h : x.toNat % 2^31 ≤ n.toNat) : BitVec.ule (x &&& 0x7fffffff#32) n = true := by
  rw [BitVec.ule, mag_eq]; exact decide_eq_true h

theorem hard_above : (hardWords.all fun w => decide (0x200000 < w.toNat % 2^31)) = true := by decide +kernel

/-- Up to `2^-128` the result is infinite. -/
theorem of_tiny {x : W} (h : x.toNat % 2^31 ≤ 0x200000) :
    as_if_digammaf_cr x = cond (decide (2^31 ≤ x.toNat)) 0x7f800000#32 0xff800000#32 := by
  have soft : x ∉ hardWords := fun mem => by
    have := of_decide_eq_true (List.all_eq_true.mp hard_above x mem)
    omega
  have none := table_none 102 soft (by decide +kernel)
  unfold as_if_digammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f]
  by_cases z : x.toNat % 2^31 = 0
  · rw [mag_beq_t (by simpa using z), cond_t, sign_test]
  · rw [mag_beq_f (by simpa using z), cond_f, mag_beq_f (by simp; omega), cond_f, ule_mag_f (by simp; omega),
      Bool.and_false, cond_f, none]
    refine (Bool.cond_self _ _).trans ?_
    rw [mag_ult_t (by simp; omega), cond_t, mag_ule_t (by simp; omega), cond_t, sign_test]

theorem of_infinity : as_if_digammaf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_digammaf_cr 0xff800000#32 = 0x7fc00000#32 := by
  decide +kernel

end AsIf.Digamma
