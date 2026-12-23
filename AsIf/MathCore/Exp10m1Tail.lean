import AsIf.MathCore.Exp2m1Tail

/-! The series of `exp10m1f` near 0 on the pair `t = x*ln 10`, `|t| ≤ ln 10/8`: `Program.check` bounds its error. -/

namespace AsIf.Exp10m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp
open AsIf.Exp2 (series)
open AsIf.Exp2m1 (program begin tailSound tail_eq)

set_option Elab.async false

/-- `|t.hi| ≤ 1179/4096` (above `ln 10/8`) and `|t.lo| ≤ 2^-25`: the series is within `600/2^52`;
`400/2^52` fails. -/
theorem analysis : check (2^90) program (begin (1179*2^148) 135)
    (close (2^90) (600*2^108) (2^160*56/100) 99 102 103 Expm1.coeffs) = true := by decide +kernel

/-- **The series on a pair** `|y.hi| ≤ 1179/4096`, `|y.lo| ≤ 2^-25`. -/
theorem tail_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo)
    (hh : Within (rv y.hi) (1179/4096)) (hl : Within (rv y.lo) (2^135/2^160)) :
    Exp.Pair (Power.tail y).hi (Power.tail y).lo ∧ Within (rv (Power.tail y).hi) (56/100) ∧
      Within (rv (Power.tail y).hi + rv (Power.tail y).lo - series Expm1.coeffs (rv y.hi + rv y.lo))
        (600/2^52) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tailSound (H := 1179*2^148) (e := 135) (b := 104) (c := 105) (by decide) fh fl
    (hh.mono (by decide +kernel)) hl analysis
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  clear s
  generalize get (run program [h, l]) 103 = a at *
  generalize get (run program [h, l]) 105 = c at *
  refine ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2.mono (by decide +kernel)⟩

end AsIf.Exp10m1
