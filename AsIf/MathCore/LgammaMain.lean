import AsIf.MathCore.Source
import AsIf.MathCore.SinpiReduce

/-! The parts of `as_if_lgammaf_cr`. -/

namespace AsIf.Lgamma
open MathCore EFT.Lane

def minus (r : DF) : DF := ⟨fneg r.hi, fneg r.lo⟩

/-- Below 1/2 in magnitude: `a` is the magnitude of `y`. -/
def small (y a : DF) : DF := asif_df_add (asif_df_add (asif_df_mul y (asif_lgamma_2_div_t y)) (minus (asif_lgamma_log_df_pos a)))
  (minus (asif_lgamma_log1p_df y))

/-- From 1/2 to 3/2, with `t = y-1`. -/
def middle (t : DF) : DF := asif_df_add (asif_df_mul t (asif_lgamma_2_div_t t)) (minus (asif_lgamma_log1p_df t))

/-- `(y-1)*...*(y-n)`. -/
def fall (y : DF) (n : Nat) : DF := loop (fun k p => asif_df_mul p (asif_df_add_f y (fneg (ofInt (1#32 + BitVec.ofNat 32 k))))) n
  ⟨0x3f800000#32, 0x00000000#32⟩

/-- From 5/2 to 10. -/
def upper (y : DF) (k : W) : DF :=
  let t := asif_df_add_f y (fneg (ofInt (k + 2#32)))
  asif_df_add (asif_df_mul t (asif_lgamma_2_div_t t)) (asif_lgamma_log_df_pos (fall y (stepsTo 1#32 k)))

/-- `y*(log y - 1) - log y/2 + log (2*π)/2`. -/
def large (y : DF) : DF :=
  let l := asif_lgamma_log_df_pos y
  asif_df_add (asif_df_add (asif_df_mul y (asif_df_add_f l (fneg 0x3f800000#32)))
    ⟨fmul (fneg 0x3f000000#32) l.hi, fmul (fneg 0x3f000000#32) l.lo⟩) ⟨0x3f6b3f8e#32, 0x32864beb#32⟩

/-- The Stirling series with `v = 1/y` and `w = v*v`. -/
def series (v w : DF) : DF :=
  let p := fmaf (fmaf (fmaf 0x3bd20d21#32 w.hi 0xbafb5587#32) w.hi 0x3a5ca8f1#32) w.hi 0xba1c09c1#32
  let s := asif_df_add (asif_df_mul ⟨p, 0x00000000#32⟩ w) ⟨0x3a500d01#32, 0xad3fcbfd#32⟩
  let s := asif_df_add (asif_df_mul s w) ⟨0xbb360b61#32, 0x2e93e93f#32⟩
  let s := asif_df_add (asif_df_mul s w) ⟨0x3daaaaab#32, 0xb12aaaab#32⟩
  asif_df_mul s v

def rest (y : DF) : DF := series (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y)
  (asif_df_mul (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y) (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ y))

theorem pos_eq (y : DF) : asif_lgamma_pos_df y = cond (fle 0x41200000#32 y.hi)
    (cond (flt y.hi 0x4b800000#32) (asif_df_add (large y) (rest y)) (large y))
    (cond (flt y.hi 0x3f000000#32) (small y y) (cond (fle y.hi 0x3fc00000#32) (middle (asif_df_add_f y (fneg 0x3f800000#32)))
      (cond (fle y.hi 0x40200000#32)
        (asif_df_mul (asif_df_add_f y (fneg 0x40000000#32)) (asif_lgamma_2_div_t (asif_df_add_f y (fneg 0x40000000#32))))
        (upper y (toInt (floorf (fsub y.hi 0x3fc00000#32))))))) := rfl

/-- The nearest integer below, as a word. -/
theorem floor_word {a : W} (fa : finite a) (small : (val a).natAbs < 2^172) :
    finite (floorf a) ∧ val (floorf a) = val a/2^149*2^149 ∧ toInt (floorf a) = BitVec.ofInt 32 (val a/2^149) := by
  have shape : floorf a = store (val a/2^149*2^149) (decide (F.sign ≤ a.toNat)) := by
    unfold floorf integral ofInteger
    exact ite_eq_left fa
  obtain ⟨n, hn⟩ : ∃ n, n = val a/2^149 := ⟨_, rfl⟩
  rw [← hn] at shape ⊢
  have fit : EFT.Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ a.toNat))).exact fit
  rw [← shape] at r
  refine ⟨r.1, r.2, ?_⟩
  unfold toInt
  rw [r.2, Int.mul_tdiv_cancel _ (by decide)]

end AsIf.Lgamma
