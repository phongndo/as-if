import AsIf.MathCore.LogndtrCover

/-!
The checks behind `logndtrf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Logndtr
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Logerfc (Job coverAll)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a job, with other exceptions, and `n` terms. -/
noncomputable def cellWith (u : Job) (n i : Nat) (skip : List Nat) : Bool :=
  Span.part { u.r with skip := skip } (makeOf u.kind u.j n 8) i 1

/-! A sweep needs each exception, the right one, enough terms, and the right function. -/

def fall204 : Job := ⟨1, true, 0, span204⟩
theorem fall204_accepts : cellWith fall204 span204.n 1 span204.skip = true := by decide +kernel
theorem fall204_needs_exception : cellWith fall204 span204.n 1 (span204.skip.erase 3272317) = false := by decide +kernel
theorem fall204_needs_right_exception : cellWith fall204 span204.n 1 (3272318 :: span204.skip.erase 3272317) = false := by decide +kernel
theorem fall204_needs_terms : cellWith fall204 2 1 span204.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem fall204_needs_cap : cellWith fall204 span204.n 1 (List.replicate 65 3272317) = false := by decide +kernel
theorem fall204_needs_every_cell : (span204.sound && !Span.sound { span204 with c0 := span204.c0+1, count := span204.count-1 } &&
    !Span.sound { span204 with count := span204.count-1 }) = true := by decide +kernel

def far259 : Job := ⟨3, true, 9, span259⟩
theorem far259_accepts : cellWith far259 span259.n 29 span259.skip = true := by decide +kernel
theorem far259_needs_exception : cellWith far259 span259.n 29 (span259.skip.erase 3900582) = false := by decide +kernel
theorem far259_needs_right_exception : cellWith far259 span259.n 29 (3900583 :: span259.skip.erase 3900582) = false := by decide +kernel
theorem far259_needs_terms : cellWith far259 2 29 span259.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem far259_needs_cap : cellWith far259 span259.n 29 (List.replicate 65 3900582) = false := by decide +kernel
theorem far259_needs_every_cell : (span259.sound && !Span.sound { span259 with c0 := span259.c0+1, count := span259.count-1 } &&
    !Span.sound { span259 with count := span259.count-1 }) = true := by decide +kernel

def loss14 : Job := ⟨2, false, 0, span14⟩
theorem loss14_accepts : cellWith loss14 span14.n 0 span14.skip = true := by decide +kernel
theorem loss14_needs_exception : cellWith loss14 span14.n 0 (span14.skip.erase 2068473) = false := by decide +kernel
theorem loss14_needs_right_exception : cellWith loss14 span14.n 0 (2068474 :: span14.skip.erase 2068473) = false := by decide +kernel
theorem loss14_needs_terms : cellWith loss14 2 0 span14.skip = false := by decide +kernel
/-- A cell takes at most `cap` inputs to skip. -/
theorem loss14_needs_cap : cellWith loss14 span14.n 0 (List.replicate 65 2068473) = false := by decide +kernel
theorem loss14_needs_every_cell : (span14.sound && !Span.sound { span14 with c0 := span14.c0+1, count := span14.count-1 } &&
    !Span.sound { span14 with count := span14.count-1 }) = true := by decide +kernel

/-! The table: no entry may be off by one, and without it the function is wrong. -/

/-- The magnitudes of an entry. -/
def absOf (l : List W) : W := at1 l 0#32 &&& 0x7fffffff#32
def negOf (l : List W) : Bool := decide (2^31 ≤ (at1 l 0#32).toNat)

theorem entries_exact : (ASIF_HARD_LOGNDTR.all fun l =>
    !entryOk (negOf l) (absOf l) ((at1 l 1#32 &&& 0x7fffffff#32) + 1#32) && !entryOk (negOf l) (absOf l) ((at1 l 1#32 &&& 0x7fffffff#32) - 1#32)) = true := by decide +kernel

theorem table_needed : (ASIF_HARD_LOGNDTR.any fun l => !mainF (negOf l) (absOf l) fun y => entryOk (negOf l) (absOf l) (BitVec.ofNat 32 y)) = true := by
  decide +kernel

/-! The ranges: no job may be missing (tried on every 23th). -/

theorem jobs_needed : ((List.range 12).all fun i =>
    !(coverAll (jobs.eraseIdx (23*i)) false 0x33000000 0x4164cccd && coverAll (jobs.eraseIdx (23*i)) true 0x33000000 0x4b000000)) = true := by decide +kernel

end AsIf.Logndtr
