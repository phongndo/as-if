import AsIf.MathCore.RcbrtCells
import AsIf.MathCore.RsqrtNear
import AsIf.MathCore.AlgTools
import AsIf.MathCore.LogfOdd

/-!
The arithmetic of `as_if_rcbrtf_cr` for a significand `m` in `[1,2)` and a residue `r < 3` of the
exponent, and the same arithmetic for the kernel, which evaluates it at the listed inputs.
-/

namespace AsIf.Rcbrt
open MathCore Grid EFT EFT.Lane Alg

/-- The C function from the significand word `m` and the residue word `r` to the result in `[1/2, 1]`. -/
def body (m r : W) : W :=
  let X : W := (fmul m (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x40000000#32 0x40800000#32)))
  let m2 : W := (fmul m m)
  let p01 : W := (fmaf 0xbffc6c70#32 m 0x3ff03567#32)
  let p23 : W := (fmaf 0xbfa0459b#32 m 0x3ffa16b7#32)
  let p45 : W := (fmaf 0xbddc2a58#32 m 0x3efb7aad#32)
  let p46 : W := (fmaf 0x3c24eee1#32 m2 p45)
  let y0 : W := (fmaf (fmaf p46 m2 p23) m2 p01)
  let sr : W := (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3f4b2ff5#32 0x3f214518#32))
  let y0 := (fmul y0 sr)
  let r0 : W := (fmaf X (fmul (fmul y0 y0) y0) (fneg 0x3f800000#32))
  let y1 : W := (fmaf (fmul (fneg y0) 0x3eaaaaab#32) r0 y0)
  let y2 : DF := (asif_df_2prod y1 y1)
  let y3 : DF := (asif_df_mul_f y2 y1)
  let xy3 : DF := (asif_df_mul_f y3 X)
  let res : DF := (asif_df_add_f xy3 (fneg 0x3f800000#32))
  let third : DF := (DF.mk 0x3eaaaaab#32 0xb22aaaab#32)
  let d1 : DF := (asif_df_mul (asif_df_mul_f third y1) res)
  let step : DF := (asif_df_mul_f d1 (fmaf (fneg 0x3f2aaaab#32) res.hi 0x3f800000#32))
  let s : DF := (asif_df_2sum y1 (fneg step.hi))
  asif_mc_rto_add3 s.hi s.lo (fneg step.lo)

/-- The significand word `m/2^23`, for `m` in `[2^23, 2^24)`. -/
def sig (m : Nat) : W := BitVec.ofNat 32 (126*2^23 + m)

def core (r m : Nat) : W := body (sig m) (BitVec.ofNat 32 r)

/-- `n/2^24` is the result for `a = 2^r*m/2^23`, and `a^(-1/3)` lies strictly between the
midpoints `(2n-1)/2^25` and `(2n+1)/2^25`. -/
def Right (r m n : Nat) : Prop := core r m = Rsqrt.root n ∧ 2^23 ≤ n ∧ n ≤ 2^24 ∧
  2^r*m*((2*n-1)*(2*n-1)*(2*n-1)) < 2^98 ∧ 2^98 < 2^r*m*((2*n+1)*(2*n+1)*(2*n+1))

/-! The same arithmetic for the kernel. -/

noncomputable def bodyFast (m r : W) : W :=
  forceWord (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x40000000#32 0x40800000#32)) fun k =>
  mulF m k fun X => mulF m m fun m2 =>
  fmaF 0xbffc6c70#32 m 0x3ff03567#32 fun p01 => fmaF 0xbfa0459b#32 m 0x3ffa16b7#32 fun p23 =>
  fmaF 0xbddc2a58#32 m 0x3efb7aad#32 fun p45 => fmaF 0x3c24eee1#32 m2 p45 fun p46 =>
  fmaF p46 m2 p23 fun i => fmaF i m2 p01 fun y0 =>
  forceWord (cond (r == 0#32) 0x3f800000#32 (cond (r == 1#32) 0x3f4b2ff5#32 0x3f214518#32)) fun sr =>
  mulF y0 sr fun y0 => mulF y0 y0 fun a => mulF a y0 fun b =>
  fmaF X b (fneg 0x3f800000#32) fun r0 => mulF (fneg y0) 0x3eaaaaab#32 fun t =>
  fmaF t r0 y0 fun y1 =>
  twoProdF y1 y1 fun y2 => dfMulWordF y2 y1 fun y3 => dfMulWordF y3 X fun xy3 =>
  dfAddWordF xy3 (fneg 0x3f800000#32) fun res =>
  dfMulWordF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ y1 fun a3 => dfMulF a3 res fun d1 =>
  fmaF (fneg 0x3f2aaaab#32) res.hi 0x3f800000#32 fun f => dfMulWordF d1 f fun step =>
  twoSumF y1 (fneg step.hi) fun s => twoSumF s.lo (fneg step.lo) fun t =>
  forceWord (LogTools.odded t.hi t.lo) fun o => addF s.hi o fun w => w

theorem bodyFast_eq (m r : W) : bodyFast m r = body m r := by
  simp only [bodyFast, forceWord_eq, mulF_eq, fmaF_eq, addF_eq, twoProdF_eq, dfMulWordF_eq,
    dfMulF_eq, dfAddWordF_eq, twoSumF_eq]
  unfold body
  simp only [LogTools.rto_odded]

/-- The kernel evaluates the core at `(r, m)` and checks `Right`. -/
noncomputable def rightAt (r m : Nat) : Bool :=
  forceWord (bodyFast (sig m) (BitVec.ofNat 32 r)) fun w => Sweep.forceNat (w.toNat - 125*2^23) fun n =>
  Nat.beq w.toNat (125*2^23 + n) && Nat.ble (2^23) n && Nat.ble n (2^24) &&
    Nat.blt (2^r*m*((2*n-1)*(2*n-1)*(2*n-1))) (2^98) &&
    Nat.blt (2^98) (2^r*m*((2*n+1)*(2*n+1)*(2*n+1)))

theorem rightAt_sound {r m : Nat} (h : rightAt r m = true) : ∃ n, Right r m n := by
  simp only [rightAt, forceWord_eq, Sweep.forceNat_eq, bodyFast_eq, Bool.and_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨e, lo⟩, hi⟩, a⟩, b⟩ := h
  refine ⟨_, ?_, lo, hi, a, b⟩
  apply BitVec.eq_of_toNat_eq
  unfold Rsqrt.root
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact e

end AsIf.Rcbrt
