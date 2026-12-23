import AsIf.MathCore.SinfHard
import AsIf.MathCore.TrigP295

/-!
Each check behind `sinf_small` and `cosf_small` fails on a planted error: a wrong result word, a
missing point, dropped exceptions, a smaller margin, a wrong constant, a smaller error bound, and a wrong
table value or sign.
-/

namespace AsIf.Sinf.Reject
open AsIf.Trig AsIf.Sinf MathCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A point check rejects the next word of the sine and the previous word of the cosine. -/
theorem point_sin : (TrigB295.sinB0.take 3).all (fun q => !smallPoint false q.1 (q.2 + 1#32)) = true := by
  decide +kernel

theorem point_cos : (TrigB295.cosB0.take 3).all (fun q => !smallPoint true q.1 (q.2 - 1#32)) = true := by
  decide +kernel

/-- The rounding certificate alone rejects both neighbours. -/
theorem round_neighbours : (TrigB295.sinB0.take 3).all (fun q =>
    !roundOk (angleOf q.1) 0 false (q.2.toNat + 1) && !roundOk (angleOf q.1) 0 false (q.2.toNat - 1)) = true := by
  decide +kernel

/-- The cover check rejects a point list without its first sine. -/
theorem cover_missing : coverOk 115 TrigB295.L0 TrigB295.p0 (TrigB295.sinPts.map Prod.fst).tail
    (TrigB295.cosPts.map Prod.fst) = false := by
  decide +kernel

/-- The sweep rejects a piece whose sine exceptions are dropped. -/
theorem sweep_exceptions : pieceRun (goodClass TrigB295.Δ TrigB295.E errD)
    { TrigB295.p0 with sin := { TrigB295.p0.sin with exc := [] } } = false := by
  decide +kernel

/-- The layout check rejects a margin one unit smaller. -/
theorem layout_margin : layoutOk TrigB295.L0 TrigB295.p0 (TrigB295.Δ - 1) TrigB295.E = false := by
  decide +kernel

/-- The layout check rejects a first lane off by `2^-70`. -/
theorem layout_constant : layoutOk TrigB295.L0 { TrigB295.p0 with z := (TrigB295.p0.z.1 + 2^10, TrigB295.p0.z.2) }
    TrigB295.Δ TrigB295.E = false := by
  decide +kernel

/-- The error table check rejects an entry one unit too small. -/
theorem table_entry : (List.range 38).all (fun j =>
    decide (boundQ j ≤ (Dtab.set 10 (errD 10 - 1)).getD j (2^60))) = false := by
  decide +kernel

/-- The table checks reject the next word and the opposite sign of every entry. -/
theorem hard_sin_value : ASIF_HARD_SIN.all (fun e => !hardOk false [at1 e 0#32, at1 e 1#32 + 1#32]) = true := by
  decide +kernel

theorem hard_sin_sign : ASIF_HARD_SIN.all (fun e =>
    !hardOk false [at1 e 0#32, at1 e 1#32 ^^^ 0x80000000#32]) = true := by
  decide +kernel

theorem hard_cos_value : ASIF_HARD_COS.all (fun e => !hardOk true [at1 e 0#32, at1 e 1#32 - 1#32]) = true := by
  decide +kernel

theorem hard_cos_sign : ASIF_HARD_COS.all (fun e =>
    !hardOk true [at1 e 0#32, at1 e 1#32 ^^^ 0x80000000#32]) = true := by
  decide +kernel

end AsIf.Sinf.Reject
