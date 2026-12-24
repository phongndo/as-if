import Lean
import AsIfReal

open Lean

-- The same audit as `tests/Audit.lean`, for the modules that use Mathlib. Every declaration of
-- `AsIfReal` may use only the three standard axioms, and every source file is imported.
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  unless ← (System.FilePath.mk "AsIfReal.lean").pathExists do
    throwError "missing root proof source AsIfReal.lean"
  let mut sources : NameSet := {}
  sources := sources.insert `AsIfReal
  for file in ← System.FilePath.walkDir "AsIfReal" do
    unless file.extension == some "lean" do continue
    let name := (file.withExtension "").components.foldl Name.str Name.anonymous
    sources := sources.insert name
    unless env.header.moduleNames.contains name do
      throwError "proof file outside the AsIfReal import closure: {file}"
  let mut count := 0
  for name in env.header.moduleNames do
    unless (`AsIfReal).isPrefixOf name do continue
    unless sources.contains name do throwError "imported proof without source: {name}"
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      if let .axiomInfo _ := decl then throwError "local axiom: {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do throwError "{decl.name} depends on {ax}"
      if let .thmInfo _ := decl then count := count + 1
  if count == 0 then throwError "no AsIfReal theorems were checked"
  IO.println s!"as-if-real: audited {count} theorems"

-- The statements that the documentation names.
#print axioms AsIfReal.exp2f_correct
#print axioms AsIfReal.exp2f_special
#print axioms AsIfReal.Math64.rounds32_iff
#print axioms AsIfReal.Math64.Nearest.unique
#print axioms AsIfReal.Math64.Nearest.closest
#print axioms AsIfReal.Math64.nearest_cases
#print axioms AsIfReal.Math64.mid_real
#print axioms AsIfReal.Math64.exp_ne_dyadic
#print axioms AsIfReal.Math64.log_ne_dyadic
#print axioms AsIfReal.Math64.sin_ne_dyadic
#print axioms AsIfReal.Math64.cos_ne_dyadic
#print axioms AsIfReal.Math64.rpow_ne_short
#print axioms AsIfReal.Math64.cbrt_every
#print axioms AsIfReal.Math64.rsqrt_every
#print axioms AsIfReal.Math64.fmaf_correct
#print axioms AsIfReal.Math64.fmaf_zero
#print axioms AsIfReal.Math64.fmaf_special
#print axioms AsIfReal.Math64.fmaf_eq_fused
#print axioms AsIfReal.Math64.to_fix_real
#print axioms AsIfReal.Math64.fmodf_correct
#print axioms AsIfReal.Math64.fmodf_special
#print axioms AsIfReal.Math64.hypotf_correct
#print axioms AsIfReal.Math64.hypotf_special
#print axioms AsIfReal.Math64.ln_side_exp_ends
#print axioms AsIfReal.Math64.ln_side_two_ends
#print axioms AsIfReal.Math64.ln_side_powf_ends
#print axioms AsIfReal.Math64.two_sum
#print axioms AsIfReal.Math64.two_prod_exact
#print axioms AsIfReal.Math64.d2f_code
#print axioms AsIfReal.Math64.ExpCore.core_spec
#print axioms AsIfReal.Math64.sinpi_above_ends
#print axioms AsIfReal.Math64.trig_above_ends
#print axioms AsIfReal.Math64.atan2_above_ends
#print axioms AsIfReal.Math64.ddAdd_norm
#print axioms AsIfReal.Math64.ddMul_norm
#print axioms AsIfReal.Math64.PowfNear.near_spec
#print axioms AsIfReal.Math64.rounds32_test
#print axioms AsIfReal.Math64.LogCore.ln_correct
#print axioms AsIfReal.Math64.round32_cases
#print axioms AsIfReal.Math64.exp2_correct
#print axioms AsIfReal.Math64.exp2_special
#print axioms AsIfReal.Math64.analyze_real
#print axioms AsIfReal.Math64.exp_correct
#print axioms AsIfReal.Math64.exp_special
#print axioms AsIfReal.Math64.powf_correct
#print axioms AsIfReal.Math64.powf_negative
#print axioms AsIfReal.Math64.powf_special
#print axioms AsIfReal.Math64.SineCore.core_spec
#print axioms AsIfReal.Math64.SineRound.sine_round
#print axioms AsIfReal.Math64.quarter_turns_real
#print axioms AsIfReal.Math64.atan2f_correct
#print axioms AsIfReal.Math64.atan2f_pairs
#print axioms AsIfReal.Math64.atan2f_axis
#print axioms AsIfReal.Math64.atan2f_vertical
#print axioms AsIfReal.Math64.atan2f_diagonal
#print axioms AsIfReal.Math64.log_every
#print axioms AsIfReal.Math64.log2_every
#print axioms AsIfReal.Math64.sinpi_correct
#print axioms AsIfReal.Math64.sinpi_special
#print axioms AsIfReal.Math64.cospi_correct
#print axioms AsIfReal.Math64.cospi_special
#print axioms AsIfReal.Math64.sin_correct
#print axioms AsIfReal.Math64.sin_zeros
#print axioms AsIfReal.Math64.sin_special
#print axioms AsIfReal.Math64.cos_correct
#print axioms AsIfReal.Math64.cos_zeros
#print axioms AsIfReal.Math64.cos_special
#print axioms AsIfReal.NeighbourCache.dist_near
#print axioms AsIfReal.NeighbourCache.order_kept
#print axioms AsIfReal.NeighbourCache.score_near
#print axioms AsIfReal.NeighbourCache.exact_winner
#print axioms AsIfReal.NeighbourCache.skip_same
