import AsIf.MathCore.LogerfcCover

/-! `LogerfcReject` continued: the table and the list of jobs. -/

namespace AsIf.Logerfc
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Erf (kappa)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! The table: no entry may be off by one, and without it the function is wrong. -/

/-- The magnitudes of an entry. -/
def absOf (l : List W) : W := at1 l 0#32 &&& 0x7fffffff#32
def negOf (l : List W) : Bool := decide (2^31 ≤ (at1 l 0#32).toNat)

theorem entries_exact : (ASIF_HARD_LOGERFC.all fun l =>
    !entryOk (negOf l) (absOf l) ((at1 l 1#32 &&& 0x7fffffff#32) + 1#32) && !entryOk (negOf l) (absOf l) ((at1 l 1#32 &&& 0x7fffffff#32) - 1#32)) = true := by decide +kernel

theorem table_needed : (ASIF_HARD_LOGERFC.any fun l => !mainF (negOf l) (absOf l) fun y => entryOk (negOf l) (absOf l) (BitVec.ofNat 32 y)) = true := by
  decide +kernel

/-! The ranges: no job may be missing (tried on every 39th). -/

theorem jobs_needed : ((List.range 12).all fun i =>
    !(coverAll (jobs.eraseIdx (39*i)) false 0x20000000 0x4b000000 && coverAll (jobs.eraseIdx (39*i)) true 0x20000000 0x40a00000)) = true := by decide +kernel

end AsIf.Logerfc
