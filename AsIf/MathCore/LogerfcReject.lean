import AsIf.MathCore.LogerfcCover

/-!
The checks behind `logerfcf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Logerfc
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Erf (kappa)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a job, with other exceptions, and `n` terms. -/
noncomputable def cellWith (u : Job) (n i : Nat) (skip : List Nat) : Bool :=
  Span.part { u.r with skip := skip } (makeOf u.kind u.neg u.j n 8) i 1

/-! A sweep needs each exception, the right one, enough terms, and the right function. -/

def fall140 : Job := ⟨1, false, 0, span140⟩
theorem fall140_accepts : cellWith fall140 span140.n 0 span140.skip = true := by decide +kernel
theorem fall140_needs_exception : cellWith fall140 span140.n 0 (span140.skip.erase 872996) = false := by decide +kernel
theorem fall140_needs_right_exception : cellWith fall140 span140.n 0 (872997 :: span140.skip.erase 872996) = false := by decide +kernel
theorem fall140_needs_terms : cellWith fall140 2 0 span140.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem fall140_needs_cap : cellWith fall140 span140.n 0 (List.replicate 65 872996) = false := by decide +kernel
theorem fall140_needs_every_cell : (span140.sound && !Span.sound { span140 with c0 := span140.c0+1, count := span140.count-1 } &&
    !Span.sound { span140 with count := span140.count-1 }) = true := by decide +kernel

def far230 : Job := ⟨3, false, 7, span230⟩
theorem far230_accepts : cellWith far230 span230.n 33 span230.skip = true := by decide +kernel
theorem far230_needs_exception : cellWith far230 span230.n 33 (span230.skip.erase 4372160) = false := by decide +kernel
theorem far230_needs_right_exception : cellWith far230 span230.n 33 (4372161 :: span230.skip.erase 4372160) = false := by decide +kernel
theorem far230_needs_terms : cellWith far230 2 33 span230.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem far230_needs_cap : cellWith far230 span230.n 33 (List.replicate 65 4372160) = false := by decide +kernel
theorem far230_needs_every_cell : (span230.sound && !Span.sound { span230 with c0 := span230.c0+1, count := span230.count-1 } &&
    !Span.sound { span230 with count := span230.count-1 }) = true := by decide +kernel

def rise366 : Job := ⟨2, true, 0, span366⟩
theorem rise366_accepts : cellWith rise366 span366.n 0 span366.skip = true := by decide +kernel
theorem rise366_needs_exception : cellWith rise366 span366.n 0 (span366.skip.erase 1858633) = false := by decide +kernel
theorem rise366_needs_right_exception : cellWith rise366 span366.n 0 (1858634 :: span366.skip.erase 1858633) = false := by decide +kernel
theorem rise366_needs_terms : cellWith rise366 2 0 span366.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem rise366_needs_cap : cellWith rise366 span366.n 0 (List.replicate 65 1858633) = false := by decide +kernel
theorem rise366_needs_every_cell : (span366.sound && !Span.sound { span366 with c0 := span366.c0+1, count := span366.count-1 } &&
    !Span.sound { span366 with count := span366.count-1 }) = true := by decide +kernel

def tiny292 : Job := ⟨0, true, 32, span292⟩
theorem tiny292_accepts : cellWith tiny292 span292.n 1 span292.skip = true := by decide +kernel
theorem tiny292_needs_exception : cellWith tiny292 span292.n 1 (span292.skip.erase 1757050) = false := by decide +kernel
theorem tiny292_needs_right_exception : cellWith tiny292 span292.n 1 (1757051 :: span292.skip.erase 1757050) = false := by decide +kernel
theorem tiny292_needs_terms : cellWith tiny292 2 1 span292.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem tiny292_needs_cap : cellWith tiny292 span292.n 1 (List.replicate 65 1757050) = false := by decide +kernel
theorem tiny292_needs_every_cell : (span292.sound && !Span.sound { span292 with c0 := span292.c0+1, count := span292.count-1 } &&
    !Span.sound { span292 with count := span292.count-1 }) = true := by decide +kernel
end AsIf.Logerfc
