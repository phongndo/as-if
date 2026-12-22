import AsIf.MathCore.SinhPair
import AsIf.MathCore.Expm1Eval

/-!
The steps that `sinhf` and `coshf` share after the core, and their fast versions for the kernel.
`(v, k) = asif_exp_df_scaled x` gives `e^x = v*2^k`.
-/

namespace AsIf.Hyp
open MathCore EFT EFT.Lane Grid Alg

def core (x : W) : DF × W := asif_exp_df_scaled ⟨x, 0#32⟩

/-- `±e^-x/2^k`, with the sign `-` for `neg`. -/
def flip (neg : Bool) (v : DF) (k : W) : DF :=
  cond neg ⟨fmul (fneg (asif_df_div ⟨0x3f800000#32, 0#32⟩ v).hi) (square k),
      fmul (fneg (asif_df_div ⟨0x3f800000#32, 0#32⟩ v).lo) (square k)⟩
    ⟨fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ v).hi (square k),
      fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ v).lo (square k)⟩

/-- `(e^x ± e^-x)/2`. -/
def both (neg : Bool) (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_add (core x).1 (flip neg (core x).1 (core x).2)) ((core x).2 - 1#32)

/-- `e^x/2`. -/
def top (x : W) : W := asif_mc_scale_df_pow2 (core x).1 ((core x).2 - 1#32)

theorem toInt_pred {k : W} (h : -149 ≤ k.toInt - 1) : (k - 1#32).toInt = k.toInt - 1 := by
  have a := BitVec.toInt_lt (x := k)
  rw [BitVec.toInt_sub, show (1#32 : W).toInt = 1 by decide, Int.bmod_eq_of_le] <;> omega

/-- The last step for a pair that is taken apart. -/
theorem scaleF_pred {v : DF} {k : W} {f : W → Bool} (h : scaleF v.hi v.lo (k.toInt - 1) f = true) :
    f (asif_mc_scale_df_pow2 v (k - 1#32)) = true := by
  obtain ⟨a, b⟩ := v
  have low : -149 ≤ k.toInt - 1 := by
    have h := h
    simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  rw [← toInt_pred low] at h
  exact scaleF_sound h

noncomputable def topF (x : W) (f : W → Bool) : Bool := coreF x fun k h l => scaleF h l (k-1) f

theorem topF_sound {x : W} {f : W → Bool} (h : topF x f = true) : f (top x) = true :=
  scaleF_pred (coreF_sound h)

noncomputable def signF (neg : Bool) (a : W) (f : W → Bool) : Bool := cond neg (negF a f) (f a)

theorem signF_eq (neg : Bool) (a : W) (f : W → Bool) : signF neg a f = f (cond neg (fneg a) a) := by
  cases neg
  · rfl
  · exact negF_eq a f

noncomputable def bothF (neg : Bool) (x : W) (f : W → Bool) : Bool := coreF x fun k h l =>
  dfDivF ⟨0x3f800000#32, 0#32⟩ ⟨h, l⟩ fun i => forceWord (square (BitVec.ofInt 32 k)) fun w =>
  signF neg i.hi fun ih => signF neg i.lo fun il => mulF ih w fun ih => mulF il w fun il =>
  dfAddF ⟨h, l⟩ ⟨ih, il⟩ fun r => scaleF r.hi r.lo (k-1) f

theorem bothF_sound {neg : Bool} {x : W} {f : W → Bool} (h : bothF neg x f = true) :
    f (both neg x) = true := by
  have h := coreF_sound h
  unfold both core
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = r at *
  obtain ⟨⟨a, b⟩, k⟩ := r
  dsimp only at h ⊢
  rw [dfDivF_eq, forceWord_eq, signF_eq, signF_eq, mulF_eq, mulF_eq, dfAddF_eq, BitVec.ofInt_toInt] at h
  unfold flip
  generalize asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨a, b⟩ = i at *
  cases neg
  · rw [cond_f, cond_f] at h; rw [cond_f]
    generalize asif_df_add ⟨a, b⟩ ⟨fmul i.hi (square k), fmul i.lo (square k)⟩ = v at *
    exact scaleF_pred h
  · rw [cond_t, cond_t] at h; rw [cond_t]
    generalize asif_df_add ⟨a, b⟩ ⟨fmul (fneg i.hi) (square k), fmul (fneg i.lo) (square k)⟩ = v at *
    exact scaleF_pred h

end AsIf.Hyp
