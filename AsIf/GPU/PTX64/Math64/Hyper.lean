import AsIf.GPU.PTX64.Math64.Exp
import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.Hyper

/-!
The functions behind `expm1`, `cosh`, `sinh` and `tanh` in the PTX module. The search
`asif_m64_hyper_above` is a hypothesis of `hyper_near`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64 AsIf.Machine.Math64.Hyper
open AsIf.Machine.Math64.PowerRound

/-! ### The exponential in steps of `ln 2/128` -/

ptx_lift asif_m64_exp_parts

theorem exp_parts {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_exp_parts Specs.asif_m64_exp_parts := by
  ptx_start asif_m64_exp_parts [exp_core h] [x]
  intro x1 x2 x3 x4 x5
  rw [exp_parts_eq (e := x2) (cvt32 (Places.exp_steps hp).1)]
  exact ⟨index_lt, rfl, rfl, rfl, word_lt _⟩

ptx_lift asif_m64_exp_dd

theorem exp_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_exp_dd Specs.asif_m64_exp_dd := by
  ptx_start asif_m64_exp_dd [exp_parts h] [x]
  refine ⟨hp, ?_⟩
  rw [scale_eq]
  exact ⟨rfl, rfl⟩

ptx_lift asif_m64_exp_far

theorem exp_far {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_exp_far Specs.asif_m64_exp_far := by
  ptx_start asif_m64_exp_far [exp_parts h, dd_code h] [x, d]
  obtain ⟨hx, hd⟩ := hp
  refine ⟨hx, ?_⟩
  obtain ⟨p0, p1, p2⟩ := exp_far_pre hx hd
  rw [exp_far_eq]
  intro x1 x2 w3 x4
  have t : (deq (farU x) (farV x) && BitVec.slt ((asif_m64_exp_parts x).k - lo d) 1023#32) =
      !(!deq x4 (dadd x1 (dadd x2 0xbba5000000000000#64)) || !BitVec.slt w3 1023#32) := by
    rw [Bool.not_or, Bool.not_not, Bool.not_not]
    rfl
  rw [t]
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [a]
  · exact ⟨⟨p0, p1, by decide, by decide, p2⟩, rfl, rfl, word_lt _⟩
  · exact ⟨(exp_far_numbers hx).1, rfl, rfl, word_lt _⟩

/-! ### `exp(x) - 1` -/

ptx_lift asif_m64_expm1_ratio

theorem expm1_ratio {W : World} :
    Fulfils W Lib.asif_m64_expm1_ratio Specs.asif_m64_expm1_ratio := by
  ptx_start asif_m64_expm1_ratio [] [x]
  unfold asif_m64_expm1_ratio asif_m64_two_prod asif_m64_fast_two_sum
  dsimp only
  rw [Math64.Trig.flip_sub (b := dmul (dmul x x) 0x3fc5555555555555#64)
    (Math64.Trig.ne_minus0 (Math64.Trig.dmul_plus (square_plus x) (by decide)))]
  refine ⟨?_, ?_⟩ <;> machine_norm

ptx_lift asif_m64_expm1_core

theorem expm1_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_expm1_core Specs.asif_m64_expm1_core := by
  ptx_start asif_m64_expm1_core [expm1_ratio, exp_parts h] [x]
  refine ⟨fun c => ⟨trivial, ?_⟩, fun c => ⟨hp, ?_⟩⟩
  · simp only [asif_m64_expm1_core, c, Bool.cond_true, asif_m64_dd_norm, asif_m64_dd_mul_d,
      asif_m64_two_prod, asif_m64_fast_two_sum]
    refine ⟨?_, ?_⟩ <;> machine_norm
  · simp only [asif_m64_expm1_core, c, Bool.cond_false, asif_m64_two_sum, asif_m64_fast_two_sum,
      minus_one, ← scale_eq]
    generalize (asif_m64_exp_parts x).p.hi = r
    generalize (asif_m64_exp_parts x).p.lo = l
    generalize up ((asif_m64_exp_parts x).k + 1023#32) <<< 52 = t
    refine ⟨?_, ?_⟩ <;> machine_norm

ptx_lift asif_m64_expm1_guess

theorem expm1_guess {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_expm1_guess Specs.asif_m64_expm1_guess := by
  ptx_start asif_m64_expm1_guess [expm1_core h, dd_near h, exp_far h] [x]
  have w : In x (Places.within 0x4087500000000000) := hp.le _ (by decide)
  refine ⟨fun c => ?_, fun c => ⟨w, ?_⟩⟩
  · rw [guess_far c]
    exact ⟨⟨w, by decide⟩, rfl, rfl, word_lt _⟩
  · rw [guess_near c]
    have p := guess_pre hp c (dlt x 0#64)
    exact ⟨⟨p.1, p.2, by decide, by decide⟩, rfl, rfl, word_lt _⟩

/-! ### The pairs of `cosh`, `sinh` and `tanh` -/

ptx_lift asif_m64_cosh_dd

theorem cosh_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_cosh_dd Specs.asif_m64_cosh_dd := by
  ptx_start asif_m64_cosh_dd [exp_dd h] [a]
  refine ⟨hp, ?_⟩
  simp only [asif_m64_cosh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum]
  refine ⟨?_, ?_⟩ <;> machine_norm

ptx_lift asif_m64_sinh_dd

theorem sinh_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sinh_dd Specs.asif_m64_sinh_dd := by
  ptx_start asif_m64_sinh_dd [expm1_core h] [a]
  refine ⟨hp, ?_⟩
  simp only [asif_m64_sinh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum,
    flip_const (b := 0x3ff0000000000000#64)]
  refine ⟨?_, ?_⟩ <;> machine_norm

ptx_lift asif_m64_tanh_dd

theorem tanh_dd {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_tanh_dd Specs.asif_m64_tanh_dd := by
  ptx_start asif_m64_tanh_dd [expm1_core h] [a]
  refine ⟨twice hp, ?_⟩
  simp only [asif_m64_tanh_dd, asif_m64_dd_add, asif_m64_dd_div, asif_m64_two_sum,
    flip_const (b := 0x4000000000000000#64)]
  refine ⟨?_, ?_⟩ <;> machine_norm

/-! ### The slow path -/

ptx_lift asif_m64_hyper_near

theorem hyper_near {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.asif_m64_hyper_near Specs.asif_m64_hyper_near := by
  ptx_start asif_m64_hyper_near [] [kind, u, c]
  obtain ⟨z, e⟩ := mid_parts c
  extract_lets x1 x2 x3 w4 w5
  have m : x2 = midM c := midM_ors c
  have n : BitVec.ult (clz64 x2) 64#64 = true := by
    rw [m, clz64_up (midM_ne c), BitVec.ult, decide_eq_true_iff, AsIf.Machine.toNat_up]
    exact clzll_lt _
  have way := hyper_near_way (s := w5) (z := x3) (e := w4) hp rfl rfl
    (by unfold x3; rw [n, z, ← m]; rfl) (by rw [e, ← m])
  exact ⟨way.1, (BitVec.add_comm ..).trans way.2⟩

end AsIf.GPU.PTX64.Machine64
