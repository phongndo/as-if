import AsIf.MathCore.TanpiPoint

/-!
The core `asif_mc_sincos_reduced` for the kernel, like `Tanpi.corePair`, but without its test that the argument lies
in one cell only: on the boundary of two cells (the angles `π|r|/2^t` with `t ≥ 7` often are) the check runs every cell
that may hold the argument, and the C code takes one of them.
-/

namespace AsIf.TrigSinc
open MathCore Stage Program EFT.Lane Real32 Model Poly Sincos Alg

/-- The core with the cell `n`. -/
noncomputable def coreAt (n : Int) (h l : W) (f : W → W → W → W → Bool) : Bool :=
  force2 (fun jh jl => runFast 13 15 addOps [jl, jh, l, h] 4 <| force2 fun dh dl =>
  runFast 7 9 squareOps [dl, dh] 2 <| force2 fun qh ql =>
  runFast 61 63 sinOps [ql, qh, dl, dh] 4 <| force2 fun sh sl =>
  runFast 52 54 cosOps [ql, qh] 2 <| force2 fun ch cl =>
  Tanpi.force4 (fun Sh Sl Ch Cl => runFast 33 35 combineOps [cl, ch, sl, sh, Cl, Ch, Sl, Sh] 8 <|
    force2 fun a b => forceWord (fneg Sh) fun Nh => forceWord (fneg Sl) fun Nl =>
    runFast 33 35 combineOps [cl, ch, sl, sh, Nl, Nh, Cl, Ch] 8 <| force2 fun c d => f a b c d)
    (sinHi n) (sinLo n) (cosHi n) (cosLo n)) (stepHi n) (stepLo n)

/-- Every cell next to the argument that may hold it. -/
noncomputable def coreAll (h l : W) (f : W → W → W → W → Bool) : Bool :=
  forceInt (val h * 2^11) fun x => forceInt (cellOf x) fun n =>
  decide (x.natAbs ≤ 51*2^154) &&
  [n-1, n, n+1].all fun k => !decide ((x - k*turn).natAbs ≤ halfCell) || coreAt k h l f

theorem cell_near {x k : Int} (b : -(halfCell:Int) ≤ x - k*turn ∧ x - k*turn ≤ halfCell) :
    k ∈ [cellOf x - 1, cellOf x, cellOf x + 1] := by
  have t : turn = 71741293860128498979677086312192694140308291584 := rfl
  have c : (halfCell : Int) = 35870821154636113010331836403895352135478411264 := rfl
  unfold cellOf
  rw [c, t] at b
  rw [t]
  generalize hn : (2*x + 71741293860128498979677086312192694140308291584) /
    (2*71741293860128498979677086312192694140308291584) = n
  have d1 := Int.ediv_mul_le (2*x + 71741293860128498979677086312192694140308291584)
    (b := 2*71741293860128498979677086312192694140308291584) (by decide)
  have d2 := Int.lt_ediv_add_one_mul_self (2*x + 71741293860128498979677086312192694140308291584)
    (b := 2*71741293860128498979677086312192694140308291584) (by decide)
  rw [hn] at d1 d2
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- What a passed `coreAll` says about the core. -/
theorem coreAll_sound {h l : W} {f : W → W → W → W → Bool} (fh : finite h)
    (ok : coreAll h l f = true) :
    let r := asif_mc_sincos_reduced ⟨h, l⟩
    f r.1.hi r.1.lo r.2.hi r.2.lo = true := by
  unfold coreAll at ok
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨small, ok⟩ := ok
  obtain ⟨k, ix⟩ := nearest_spec fh (in_iff.mpr (by omega))
  have kb := in_iff.mp ix.cell
  have ok := ok k (cell_near kb)
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  have ok : coreAt k h l f = true := ok.resolve_left (fun n => n (by omega))
  clear small kb
  unfold coreAt at ok
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  rw [force2_eq, fast4 addOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 squareOps _ (by decide) (by decide) (by decide), force2_eq,
    fast4 sinOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 cosOps _ (by decide) (by decide) (by decide), force2_eq, Tanpi.force4_eq,
    fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq, forceWord_eq, forceWord_eq,
    fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq] at ok
  dsimp only
  rw [add_run, square_run, sin_run, cos_run]
  generalize get (run addOps _) 13 = dh at *
  generalize get (run addOps _) 15 = dl at *
  generalize get (run squareOps _) 7 = qh at *
  generalize get (run squareOps _) 9 = ql at *
  generalize get (run sinOps _) 61 = sh at *
  generalize get (run sinOps _) 63 = sl at *
  generalize get (run cosOps _) 52 = ch at *
  generalize get (run cosOps _) 54 = cl at *
  simp only [negate, combine_run]
  exact ok

end AsIf.TrigSinc
