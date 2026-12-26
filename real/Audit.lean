import Lean
import AsIf.Math64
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

-- Lean can run other code for a definition than the one that the theorems are about. A test of the
-- definition then says nothing about them. This reads the tables of the compiler for each module,
-- so it does not matter how a source is written. It accepts only what Lean itself makes.
-- `initialize` is allowed: it gives a value to an opaque constant, and no theorem knows that value.
-- If there is an `f._unsafe_rec`, Lean runs it for `f`. Lean makes one for each recursive `f`, and
-- only for such an `f` or an opaque one is it accepted, and only if no source has it by name. Its
-- body is not compared with `f`.
-- Not seen here is code for `f` that a command writes into the tables that the compiler fills
-- (`declMapExt` of `Lean.IR`, `baseExt` and `monoExt` of `LCNF`), or what a pass with `cpass` does.
-- The source check in `check_audit.py` refuses the words for it. What stays open is a macro that
-- builds such a name, and a command that writes into the tables of `LCNF` without one of the words.
run_cmd do
  let env ← getEnv
  -- Lean makes `T.ctorIdx` for a type `T` and runs `getObjTagNat` for it. Both give the position of
  -- the constructor. This looks at both bodies.
  let index (f g : Name) : Option Unit := do
    let .str t "ctorIdx" := f | none
    let .inductInfo i ← env.find? t | none
    let .defnInfo { value := cases, .. } ← env.find? f | none
    let .defnInfo { value := tag, .. } ← env.find? g | none
    let arity := i.numParams + i.numIndices + 2
    let args := cases.getLambdaBody.getAppArgs
    guard <| cases.getLambdaBody.isAppOfArity (mkCasesOnName t) (arity + i.numCtors)
    guard <| args[arity - 1]! == .bvar 0
    guard <| (List.range i.numCtors).all fun k => args[arity + k]!.getLambdaBody == mkRawNatLit k
    guard <| tag.getLambdaBody.isAppOfArity ``getObjTagNat 2 && tag.getLambdaBody.appArg! == .bvar 0
  -- Whether the equations of `f` mention `f` or a function that is defined together with it.
  let recursive (f : Name) : Bool :=
    let mention (value : Expr) (names : Array Name) :=
      (value.find? fun e => e.isConst && names.contains e.constName!).isSome
    (Elab.Structural.eqnInfoExt.find? env f).any (fun i => mention i.value i.declNames) ||
      (Elab.WF.eqnInfoExt.find? env f).any (fun i => mention i.value i.declNames) ||
      (Elab.PartialFixpoint.eqnInfoExt.find? env f).any fun i => mention i.value i.declNames
  let mut count := 0
  for name in env.header.moduleNames do
    unless (`AsIfReal).isPrefixOf name do continue
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    for (f, g) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
      if (index f g).isNone then throwError "{f} runs the code of {g}"
    for (f, _) in externAttr.ext.getModuleEntries env idx do throwError "{f} runs foreign code"
    for attr in [regularInitAttr, builtinInitAttr] do
      for (f, g) in attr.ext.getModuleEntries env idx do
        unless g.isAnonymous || env.find? f matches some (.opaqueInfo _) do
          throwError "{f} runs the code of {g}"
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
      match entry with
      | .global e | .scoped _ e => throwError "{e.fromDeclName} runs the code of {e.toDeclName}"
    for g in env.header.moduleData[idx.toNat]!.constNames do
      let some f := Compiler.isUnsafeRecName? g | continue
      let made := recursive f || env.find? f matches some (.opaqueInfo _)
      if !made || (declRangeExt.find? env g).isSome then throwError "{f} runs the code of {g}"
    count := count + 1
  IO.println s!"as-if-real: the compiler tables of {count} modules have only known entries"

-- C defines every operation of every function in `kernels/math64`. The list of functions is that of
-- the translations in `AsIf.Math64.Source`. For each public function `f`, `lean_defined64.py` writes
-- the condition `f_defined`, and `f_is_defined` must say that it holds for all arguments, without a
-- hypothesis.
run_cmd do
  let env ← getEnv
  let mut count := 0
  for file in ← System.FilePath.walkDir "../AsIf/Math64/Source" do
    unless file.extension == some "lean" do continue
    let some base := file.fileStem | throwError "no name: {file}"
    let name := `AsIf.Math64.Source ++ Name.mkSimple base
    let some idx := env.getModuleIdx? name | throwError "{name} is not imported"
    for decl in env.header.moduleData[idx.toNat]!.constNames do
      let .str (.str (.str .anonymous "AsIf") "Math64") f := decl | continue
      unless f.startsWith "as_if_" && f.endsWith "_cr" do continue
      let condition := Name.str `AsIf.Math64 (f ++ "_defined")
      unless env.contains condition do throwError "no condition {condition}"
      let short := Name.mkSimple (f ++ "_is_defined")
      let some proof := [`AsIf.Math64, `AsIfReal.Math64].map (· ++ short) |>.find? env.contains
        | throwError "no theorem {short}"
      let some (.thmInfo info) := env.find? proof | throwError "{proof} is no theorem"
      let expected ← Elab.Command.liftTermElabM do
        let value ← Meta.mkConstWithFreshMVarLevels condition
        Meta.forallTelescope (← Meta.inferType value) fun xs _ => do
          Meta.mkForallFVars xs (← Meta.mkEq (mkAppN value xs) (mkConst ``true))
      unless ← Elab.Command.liftTermElabM (Meta.withTransparency .reducible
          (Meta.isDefEq info.type expected)) do
        throwError "{proof} has another statement"
      count := count + 1
  if count == 0 then throwError "no translated functions were found"
  IO.println s!"as-if-real: C defines every operation of {count} functions"

-- The statements that the documentation names.
#print axioms AsIfReal.exp2f_correct
#print axioms AsIfReal.exp2f_special
#print axioms AsIfReal.GateInterval.staged_eq_half
#print axioms AsIfReal.GateInterval.one_comparison_insufficient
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
#print axioms AsIfReal.Math64.atan2f_nan
#print axioms AsIfReal.Math64.cbrt_correct
#print axioms AsIfReal.Math64.rsqrt_correct
#print axioms AsIfReal.Math64.log_correct
#print axioms AsIfReal.Math64.log2_correct
#print axioms AsIfReal.Math64.tan_correct
#print axioms AsIfReal.Math64.tan_zeros
#print axioms AsIfReal.Math64.tan_special
#print axioms AsIfReal.Math64.tanpi_correct
#print axioms AsIfReal.Math64.tanpi_zeros
#print axioms AsIfReal.Math64.tanpi_poles
#print axioms AsIfReal.Math64.tanpi_special
#print axioms AsIfReal.Math64.expm1_correct
#print axioms AsIfReal.Math64.expm1_every
#print axioms AsIfReal.Math64.exp10_correct
#print axioms AsIfReal.Math64.exp10_special
#print axioms AsIfReal.Math64.log1p_correct
#print axioms AsIfReal.Math64.log1p_every
#print axioms AsIfReal.Math64.log10_correct
#print axioms AsIfReal.Math64.log10_every
#print axioms AsIfReal.Math64.asin_correct
#print axioms AsIfReal.Math64.asin_zeros
#print axioms AsIfReal.Math64.asin_special
#print axioms AsIfReal.Math64.acos_correct
#print axioms AsIfReal.Math64.acos_one
#print axioms AsIfReal.Math64.acos_special
#print axioms AsIfReal.Math64.atan_correct
#print axioms AsIfReal.Math64.atan_zeros
#print axioms AsIfReal.Math64.atan_special
#print axioms AsIfReal.Math64.asinpi_correct
#print axioms AsIfReal.Math64.asinpi_every
#print axioms AsIfReal.Math64.acospi_correct
#print axioms AsIfReal.Math64.acospi_every
#print axioms AsIfReal.Math64.atanpi_correct
#print axioms AsIfReal.Math64.atanpi_every
#print axioms AsIfReal.Math64.sinh_correct
#print axioms AsIfReal.Math64.sinh_every
#print axioms AsIfReal.Math64.cosh_correct
#print axioms AsIfReal.Math64.cosh_every
#print axioms AsIfReal.Math64.tanh_correct
#print axioms AsIfReal.Math64.tanh_every
#print axioms AsIfReal.Math64.asinh_correct
#print axioms AsIfReal.Math64.asinh_zeros
#print axioms AsIfReal.Math64.asinh_special
#print axioms AsIfReal.Math64.acosh_correct
#print axioms AsIfReal.Math64.acosh_special
#print axioms AsIfReal.Math64.atanh_correct
#print axioms AsIfReal.Math64.atanh_zeros
#print axioms AsIfReal.Math64.atanh_special
#print axioms AsIfReal.Math64.fma_eq_fused
#print axioms AsIfReal.Math64.fma_correct
#print axioms AsIfReal.Math64.fma_zero
#print axioms AsIfReal.Math64.fma_special
#print axioms AsIfReal.Math64.fmod_correct
#print axioms AsIfReal.Math64.fmod_special
#print axioms AsIfReal.Math64.hypot_correct
#print axioms AsIfReal.Math64.hypot_zero
#print axioms AsIfReal.Math64.hypot_special
#print axioms AsIfReal.Math64.pow_correct
#print axioms AsIfReal.Math64.pow_negative
#print axioms AsIfReal.Math64.pow_special
#print axioms AsIfReal.Math64.atan2_correct
#print axioms AsIfReal.Math64.atan2_pairs
#print axioms AsIfReal.Math64.atan2_axis
#print axioms AsIfReal.Math64.atan2_vertical
#print axioms AsIfReal.Math64.atan2_diagonal
#print axioms AsIfReal.Math64.atan2_nan
#print axioms AsIfReal.Math64.nearest64_iff_ieee
#print axioms AsIfReal.Math64.rounds64_iff_ieee
#print axioms AsIfReal.Math64.hyper_above_ends
#print axioms AsIfReal.Math64.tan_above_ends
#print axioms AsIfReal.Math64.tanpi_above_ends
#print axioms AsIfReal.Math64.PowNear.near_spec
#print axioms AsIf.Math64.as_if_exp_cr_is_defined
#print axioms AsIf.Math64.as_if_exp2_cr_is_defined
#print axioms AsIf.Math64.as_if_exp10_cr_is_defined
#print axioms AsIf.Math64.as_if_expm1_cr_is_defined
#print axioms AsIf.Math64.as_if_sinh_cr_is_defined
#print axioms AsIf.Math64.as_if_cosh_cr_is_defined
#print axioms AsIf.Math64.as_if_tanh_cr_is_defined
#print axioms AsIf.Math64.as_if_log1p_cr_is_defined
#print axioms AsIf.Math64.as_if_pow_cr_is_defined
#print axioms AsIf.Math64.as_if_powf_cr_is_defined
#print axioms AsIfReal.Math64.as_if_sinpi_cr_is_defined
#print axioms AsIfReal.Math64.as_if_cospi_cr_is_defined
#print axioms AsIfReal.Math64.as_if_tanpi_cr_is_defined
#print axioms AsIfReal.NeighbourCache.dist_near
#print axioms AsIfReal.NeighbourCache.order_kept
#print axioms AsIfReal.NeighbourCache.score_near
#print axioms AsIfReal.NeighbourCache.exact_winner
#print axioms AsIfReal.NeighbourCache.skip_same

#print axioms AsIfReal.Machine.cbrt_x86
#print axioms AsIfReal.Machine.cbrt_arm64
#print axioms AsIfReal.Machine.rsqrt_x86
#print axioms AsIfReal.Machine.rsqrt_arm64
#print axioms AsIfReal.Machine.hypot_x86
#print axioms AsIfReal.Machine.hypot_arm64
#print axioms AsIfReal.Machine.hypotf_x86
#print axioms AsIfReal.Machine.hypotf_arm64
#print axioms AsIfReal.Machine.fma_x86
#print axioms AsIfReal.Machine.fma_arm64
#print axioms AsIfReal.Machine.fmaf_x86
#print axioms AsIfReal.Machine.fmaf_arm64
#print axioms AsIfReal.Machine.fmod_x86
#print axioms AsIfReal.Machine.fmod_arm64
#print axioms AsIfReal.Machine.fmodf_x86
#print axioms AsIfReal.Machine.fmodf_arm64
#print axioms AsIfReal.Machine.exp_x86
#print axioms AsIfReal.Machine.exp_arm64
#print axioms AsIfReal.Machine.exp2_x86
#print axioms AsIfReal.Machine.exp2_arm64
#print axioms AsIfReal.Machine.exp10_x86
#print axioms AsIfReal.Machine.exp10_arm64
#print axioms AsIfReal.Machine.expm1_x86
#print axioms AsIfReal.Machine.expm1_arm64
#print axioms AsIfReal.Machine.cosh_x86
#print axioms AsIfReal.Machine.cosh_arm64
#print axioms AsIfReal.Machine.sinh_x86
#print axioms AsIfReal.Machine.sinh_arm64
#print axioms AsIfReal.Machine.tanh_x86
#print axioms AsIfReal.Machine.tanh_arm64
#print axioms AsIfReal.Machine.sin_x86
#print axioms AsIfReal.Machine.sin_arm64
#print axioms AsIfReal.Machine.cos_x86
#print axioms AsIfReal.Machine.cos_arm64
#print axioms AsIfReal.Machine.sinpi_x86
#print axioms AsIfReal.Machine.sinpi_arm64
#print axioms AsIfReal.Machine.cospi_x86
#print axioms AsIfReal.Machine.cospi_arm64
#print axioms AsIfReal.Machine.tan_x86
#print axioms AsIfReal.Machine.tan_arm64
#print axioms AsIfReal.Machine.tanpi_x86
#print axioms AsIfReal.Machine.tanpi_arm64
#print axioms AsIfReal.Machine.log_x86
#print axioms AsIfReal.Machine.log_arm64
#print axioms AsIfReal.Machine.log2_x86
#print axioms AsIfReal.Machine.log2_arm64
#print axioms AsIfReal.Machine.log10_x86
#print axioms AsIfReal.Machine.log10_arm64
#print axioms AsIfReal.Machine.log1p_x86
#print axioms AsIfReal.Machine.log1p_arm64
#print axioms AsIfReal.Machine.asinh_x86
#print axioms AsIfReal.Machine.asinh_arm64
#print axioms AsIfReal.Machine.acosh_x86
#print axioms AsIfReal.Machine.acosh_arm64
#print axioms AsIfReal.Machine.atanh_x86
#print axioms AsIfReal.Machine.atanh_arm64
#print axioms AsIfReal.Machine.atan_x86
#print axioms AsIfReal.Machine.atan_arm64
#print axioms AsIfReal.Machine.atanpi_x86
#print axioms AsIfReal.Machine.atanpi_arm64
#print axioms AsIfReal.Machine.asin_x86
#print axioms AsIfReal.Machine.asin_arm64
#print axioms AsIfReal.Machine.asinpi_x86
#print axioms AsIfReal.Machine.asinpi_arm64
#print axioms AsIfReal.Machine.acos_x86
#print axioms AsIfReal.Machine.acos_arm64
#print axioms AsIfReal.Machine.acospi_x86
#print axioms AsIfReal.Machine.acospi_arm64
#print axioms AsIfReal.Machine.pow_x86
#print axioms AsIfReal.Machine.pow_arm64
#print axioms AsIfReal.Machine.powf_x86
#print axioms AsIfReal.Machine.powf_arm64
#print axioms AsIfReal.Machine.atan2_x86
#print axioms AsIfReal.Machine.atan2_arm64
#print axioms AsIfReal.Machine.atan2f_x86
#print axioms AsIfReal.Machine.atan2f_arm64
#print axioms AsIfReal.Machine.Spec.x86
#print axioms AsIfReal.Machine.Spec.arm64
#print axioms AsIfReal.Machine.places
#print axioms AsIfReal.Machine.LambertW0f.in_range
#print axioms AsIfReal.Machine.LambertW0f.x64
#print axioms AsIfReal.Machine.LambertW0f.a64
#print axioms AsIfReal.Machine.expf_x86
#print axioms AsIfReal.Machine.exp2f_x86
#print axioms AsIfReal.Machine.exp10f_x86
#print axioms AsIfReal.Machine.expm1f_x86
#print axioms AsIfReal.Machine.coshf_x86
#print axioms AsIfReal.Machine.tanh_over_xf_x86
#print axioms AsIfReal.Machine.sigmoid_derivf_x86
#print axioms AsIfReal.Machine.tanh_derivf_x86
#print axioms AsIfReal.Machine.sechf_x86
#print axioms AsIfReal.Machine.exp_neg_sqf_x86
#print axioms AsIfReal.Machine.hypot1f_x86
#print axioms AsIfReal.Machine.lorentz_gammaf_x86
#print axioms AsIfReal.Machine.log_norm_pdf_f_x86
#print axioms AsIfReal.Machine.expf_arm64
#print axioms AsIfReal.Machine.exp2f_arm64
#print axioms AsIfReal.Machine.exp10f_arm64
#print axioms AsIfReal.Machine.expm1f_arm64
#print axioms AsIfReal.Machine.coshf_arm64
#print axioms AsIfReal.Machine.tanh_over_xf_arm64
#print axioms AsIfReal.Machine.sigmoid_derivf_arm64
#print axioms AsIfReal.Machine.tanh_derivf_arm64
#print axioms AsIfReal.Machine.sechf_arm64
#print axioms AsIfReal.Machine.exp_neg_sqf_arm64
#print axioms AsIfReal.Machine.hypot1f_arm64
#print axioms AsIfReal.Machine.lorentz_gammaf_arm64
#print axioms AsIfReal.Machine.log_norm_pdf_f_arm64
#print axioms AsIfReal.Machine.exp2m1f_x86
#print axioms AsIfReal.Machine.exp10m1f_x86
#print axioms AsIfReal.Machine.logf_x86
#print axioms AsIfReal.Machine.log2f_x86
#print axioms AsIfReal.Machine.log10f_x86
#print axioms AsIfReal.Machine.log1pf_x86
#print axioms AsIfReal.Machine.log2p1f_x86
#print axioms AsIfReal.Machine.log10p1f_x86
#print axioms AsIfReal.Machine.sinhf_x86
#print axioms AsIfReal.Machine.tanhf_x86
#print axioms AsIfReal.Machine.asinhf_x86
#print axioms AsIfReal.Machine.acoshf_x86
#print axioms AsIfReal.Machine.cbrtf_x86
#print axioms AsIfReal.Machine.rsqrtf_x86
#print axioms AsIfReal.Machine.rcbrtf_x86
#print axioms AsIfReal.Machine.sigmoidf_x86
#print axioms AsIfReal.Machine.siluf_x86
#print axioms AsIfReal.Machine.gelu_tanhf_x86
#print axioms AsIfReal.Machine.softplusf_x86
#print axioms AsIfReal.Machine.logsigmoidf_x86
#print axioms AsIfReal.Machine.softsignf_x86
#print axioms AsIfReal.Machine.eluf_x86
#print axioms AsIfReal.Machine.seluf_x86
#print axioms AsIfReal.Machine.cloglogf_x86
#print axioms AsIfReal.Machine.invcloglogf_x86
#print axioms AsIfReal.Machine.log1mexpf_x86
#print axioms AsIfReal.Machine.invsoftplusf_x86
#print axioms AsIfReal.Machine.sinh_over_xf_x86
#print axioms AsIfReal.Machine.coshm1f_x86
#print axioms AsIfReal.Machine.logcoshf_x86
#print axioms AsIfReal.Machine.rsqrt1pf_x86
#print axioms AsIfReal.Machine.sqrt1pm1f_x86
#print axioms AsIfReal.Machine.norm_pdf_f_x86
#print axioms AsIfReal.Machine.cauchy_pdff_x86
#print axioms AsIfReal.Machine.log_cauchy_pdff_x86
#print axioms AsIfReal.Machine.laplace_cdff_x86
#print axioms AsIfReal.Machine.gumbel_cdff_x86
#print axioms AsIfReal.Machine.exp2m1f_arm64
#print axioms AsIfReal.Machine.exp10m1f_arm64
#print axioms AsIfReal.Machine.logf_arm64
#print axioms AsIfReal.Machine.log2f_arm64
#print axioms AsIfReal.Machine.log10f_arm64
#print axioms AsIfReal.Machine.log1pf_arm64
#print axioms AsIfReal.Machine.log2p1f_arm64
#print axioms AsIfReal.Machine.log10p1f_arm64
#print axioms AsIfReal.Machine.sinhf_arm64
#print axioms AsIfReal.Machine.tanhf_arm64
#print axioms AsIfReal.Machine.asinhf_arm64
#print axioms AsIfReal.Machine.acoshf_arm64
#print axioms AsIfReal.Machine.cbrtf_arm64
#print axioms AsIfReal.Machine.rsqrtf_arm64
#print axioms AsIfReal.Machine.rcbrtf_arm64
#print axioms AsIfReal.Machine.sigmoidf_arm64
#print axioms AsIfReal.Machine.siluf_arm64
#print axioms AsIfReal.Machine.gelu_tanhf_arm64
#print axioms AsIfReal.Machine.softplusf_arm64
#print axioms AsIfReal.Machine.logsigmoidf_arm64
#print axioms AsIfReal.Machine.softsignf_arm64
#print axioms AsIfReal.Machine.eluf_arm64
#print axioms AsIfReal.Machine.seluf_arm64
#print axioms AsIfReal.Machine.cloglogf_arm64
#print axioms AsIfReal.Machine.invcloglogf_arm64
#print axioms AsIfReal.Machine.log1mexpf_arm64
#print axioms AsIfReal.Machine.invsoftplusf_arm64
#print axioms AsIfReal.Machine.sinh_over_xf_arm64
#print axioms AsIfReal.Machine.coshm1f_arm64
#print axioms AsIfReal.Machine.logcoshf_arm64
#print axioms AsIfReal.Machine.rsqrt1pf_arm64
#print axioms AsIfReal.Machine.sqrt1pm1f_arm64
#print axioms AsIfReal.Machine.norm_pdf_f_arm64
#print axioms AsIfReal.Machine.cauchy_pdff_arm64
#print axioms AsIfReal.Machine.log_cauchy_pdff_arm64
#print axioms AsIfReal.Machine.laplace_cdff_arm64
#print axioms AsIfReal.Machine.gumbel_cdff_arm64
#print axioms AsIfReal.Machine.sinf_x86
#print axioms AsIfReal.Machine.cosf_x86
#print axioms AsIfReal.Machine.tanf_x86
#print axioms AsIfReal.Machine.sinpif_x86
#print axioms AsIfReal.Machine.cospif_x86
#print axioms AsIfReal.Machine.tanpif_x86
#print axioms AsIfReal.Machine.asinf_x86
#print axioms AsIfReal.Machine.acosf_x86
#print axioms AsIfReal.Machine.asinpif_x86
#print axioms AsIfReal.Machine.acospif_x86
#print axioms AsIfReal.Machine.erfinvf_x86
#print axioms AsIfReal.Machine.mishf_x86
#print axioms AsIfReal.Machine.erff_x86
#print axioms AsIfReal.Machine.lgammaf_x86
#print axioms AsIfReal.Machine.trigammaf_x86
#print axioms AsIfReal.Machine.e1f_x86
#print axioms AsIfReal.Machine.e1ef_x86
#print axioms AsIfReal.Machine.dawsnf_x86
#print axioms AsIfReal.Machine.sincf_x86
#print axioms AsIfReal.Machine.exprelf_x86
#print axioms AsIfReal.Machine.sinf_arm64
#print axioms AsIfReal.Machine.cosf_arm64
#print axioms AsIfReal.Machine.tanf_arm64
#print axioms AsIfReal.Machine.sinpif_arm64
#print axioms AsIfReal.Machine.cospif_arm64
#print axioms AsIfReal.Machine.tanpif_arm64
#print axioms AsIfReal.Machine.asinf_arm64
#print axioms AsIfReal.Machine.acosf_arm64
#print axioms AsIfReal.Machine.asinpif_arm64
#print axioms AsIfReal.Machine.acospif_arm64
#print axioms AsIfReal.Machine.erfinvf_arm64
#print axioms AsIfReal.Machine.mishf_arm64
#print axioms AsIfReal.Machine.erff_arm64
#print axioms AsIfReal.Machine.lgammaf_arm64
#print axioms AsIfReal.Machine.trigammaf_arm64
#print axioms AsIfReal.Machine.e1f_arm64
#print axioms AsIfReal.Machine.e1ef_arm64
#print axioms AsIfReal.Machine.dawsnf_arm64
#print axioms AsIfReal.Machine.sincf_arm64
#print axioms AsIfReal.Machine.exprelf_arm64
#print axioms AsIfReal.Machine.atanf_x86
#print axioms AsIfReal.Machine.atanpif_x86
#print axioms AsIfReal.Machine.atanhf_x86
#print axioms AsIfReal.Machine.logndtrf_x86
#print axioms AsIfReal.Machine.logitf_x86
#print axioms AsIfReal.Machine.digammaf_x86
#print axioms AsIfReal.Machine.i0f_x86
#print axioms AsIfReal.Machine.i1f_x86
#print axioms AsIfReal.Machine.k0f_x86
#print axioms AsIfReal.Machine.k1f_x86
#print axioms AsIfReal.Machine.k0ef_x86
#print axioms AsIfReal.Machine.k1ef_x86
#print axioms AsIfReal.Machine.log1p_div_xf_x86
#print axioms AsIfReal.Machine.atan_over_xf_x86
#print axioms AsIfReal.Machine.cauchy_cdff_x86
#print axioms AsIfReal.Machine.atanf_arm64
#print axioms AsIfReal.Machine.atanpif_arm64
#print axioms AsIfReal.Machine.atanhf_arm64
#print axioms AsIfReal.Machine.logndtrf_arm64
#print axioms AsIfReal.Machine.logitf_arm64
#print axioms AsIfReal.Machine.digammaf_arm64
#print axioms AsIfReal.Machine.i0f_arm64
#print axioms AsIfReal.Machine.i1f_arm64
#print axioms AsIfReal.Machine.k0f_arm64
#print axioms AsIfReal.Machine.k1f_arm64
#print axioms AsIfReal.Machine.k0ef_arm64
#print axioms AsIfReal.Machine.k1ef_arm64
#print axioms AsIfReal.Machine.log1p_div_xf_arm64
#print axioms AsIfReal.Machine.atan_over_xf_arm64
#print axioms AsIfReal.Machine.cauchy_cdff_arm64
#print axioms AsIfReal.Machine.geluf_x86
#print axioms AsIfReal.Machine.erfcf_x86
#print axioms AsIfReal.Machine.erfcxf_x86
#print axioms AsIfReal.Machine.logerfcf_x86
#print axioms AsIfReal.Machine.normcdfinvf_x86
#print axioms AsIfReal.Machine.erfcinvf_x86
#print axioms AsIfReal.Machine.tgammaf_x86
#print axioms AsIfReal.Machine.i0ef_x86
#print axioms AsIfReal.Machine.geluf_arm64
#print axioms AsIfReal.Machine.erfcf_arm64
#print axioms AsIfReal.Machine.erfcxf_arm64
#print axioms AsIfReal.Machine.logerfcf_arm64
#print axioms AsIfReal.Machine.normcdfinvf_arm64
#print axioms AsIfReal.Machine.erfcinvf_arm64
#print axioms AsIfReal.Machine.tgammaf_arm64
#print axioms AsIfReal.Machine.i0ef_arm64
#print axioms AsIfReal.Machine.normcdff_x86
#print axioms AsIfReal.Machine.i1ef_x86
#print axioms AsIfReal.Machine.lambert_w0f_x86
#print axioms AsIfReal.Machine.normcdff_arm64
#print axioms AsIfReal.Machine.i1ef_arm64
#print axioms AsIfReal.Machine.lambert_w0f_arm64
#print axioms AsIfReal.Machine.y0f_x86
#print axioms AsIfReal.Machine.y1f_x86
#print axioms AsIfReal.Machine.y0f_arm64
#print axioms AsIfReal.Machine.y1f_arm64
#print axioms AsIfReal.Machine.j0f_x86
#print axioms AsIfReal.Machine.j1f_x86
#print axioms AsIfReal.Machine.j0f_arm64
#print axioms AsIfReal.Machine.j1f_arm64
#print axioms AsIfReal.Machine.Witness32.x86
#print axioms AsIfReal.Machine.Witness32.arm64
#print axioms AsIfReal.Machine.Witness32.expf_x86
#print axioms AsIfReal.Machine.Witness32.exp2f_x86
#print axioms AsIfReal.Machine.Witness32.exp10f_x86
#print axioms AsIfReal.Machine.Witness32.expm1f_x86
#print axioms AsIfReal.Machine.Witness32.exp2m1f_x86
#print axioms AsIfReal.Machine.Witness32.exp10m1f_x86
#print axioms AsIfReal.Machine.Witness32.logf_x86
#print axioms AsIfReal.Machine.Witness32.log2f_x86
#print axioms AsIfReal.Machine.Witness32.log10f_x86
#print axioms AsIfReal.Machine.Witness32.log1pf_x86
#print axioms AsIfReal.Machine.Witness32.log2p1f_x86
#print axioms AsIfReal.Machine.Witness32.log10p1f_x86
#print axioms AsIfReal.Machine.Witness32.sinf_x86
#print axioms AsIfReal.Machine.Witness32.cosf_x86
#print axioms AsIfReal.Machine.Witness32.tanf_x86
#print axioms AsIfReal.Machine.Witness32.sinpif_x86
#print axioms AsIfReal.Machine.Witness32.cospif_x86
#print axioms AsIfReal.Machine.Witness32.tanpif_x86
#print axioms AsIfReal.Machine.Witness32.asinf_x86
#print axioms AsIfReal.Machine.Witness32.acosf_x86
#print axioms AsIfReal.Machine.Witness32.atanf_x86
#print axioms AsIfReal.Machine.Witness32.asinpif_x86
#print axioms AsIfReal.Machine.Witness32.acospif_x86
#print axioms AsIfReal.Machine.Witness32.atanpif_x86
#print axioms AsIfReal.Machine.Witness32.sinhf_x86
#print axioms AsIfReal.Machine.Witness32.coshf_x86
#print axioms AsIfReal.Machine.Witness32.tanhf_x86
#print axioms AsIfReal.Machine.Witness32.asinhf_x86
#print axioms AsIfReal.Machine.Witness32.acoshf_x86
#print axioms AsIfReal.Machine.Witness32.atanhf_x86
#print axioms AsIfReal.Machine.Witness32.erfinvf_x86
#print axioms AsIfReal.Machine.Witness32.cbrtf_x86
#print axioms AsIfReal.Machine.Witness32.rsqrtf_x86
#print axioms AsIfReal.Machine.Witness32.rcbrtf_x86
#print axioms AsIfReal.Machine.Witness32.sigmoidf_x86
#print axioms AsIfReal.Machine.Witness32.siluf_x86
#print axioms AsIfReal.Machine.Witness32.geluf_x86
#print axioms AsIfReal.Machine.Witness32.gelu_tanhf_x86
#print axioms AsIfReal.Machine.Witness32.softplusf_x86
#print axioms AsIfReal.Machine.Witness32.logsigmoidf_x86
#print axioms AsIfReal.Machine.Witness32.mishf_x86
#print axioms AsIfReal.Machine.Witness32.softsignf_x86
#print axioms AsIfReal.Machine.Witness32.eluf_x86
#print axioms AsIfReal.Machine.Witness32.seluf_x86
#print axioms AsIfReal.Machine.Witness32.erff_x86
#print axioms AsIfReal.Machine.Witness32.erfcf_x86
#print axioms AsIfReal.Machine.Witness32.erfcxf_x86
#print axioms AsIfReal.Machine.Witness32.normcdff_x86
#print axioms AsIfReal.Machine.Witness32.logndtrf_x86
#print axioms AsIfReal.Machine.Witness32.logerfcf_x86
#print axioms AsIfReal.Machine.Witness32.logitf_x86
#print axioms AsIfReal.Machine.Witness32.normcdfinvf_x86
#print axioms AsIfReal.Machine.Witness32.cloglogf_x86
#print axioms AsIfReal.Machine.Witness32.invcloglogf_x86
#print axioms AsIfReal.Machine.Witness32.erfcinvf_x86
#print axioms AsIfReal.Machine.Witness32.tgammaf_x86
#print axioms AsIfReal.Machine.Witness32.lgammaf_x86
#print axioms AsIfReal.Machine.Witness32.digammaf_x86
#print axioms AsIfReal.Machine.Witness32.trigammaf_x86
#print axioms AsIfReal.Machine.Witness32.j0f_x86
#print axioms AsIfReal.Machine.Witness32.j1f_x86
#print axioms AsIfReal.Machine.Witness32.y0f_x86
#print axioms AsIfReal.Machine.Witness32.y1f_x86
#print axioms AsIfReal.Machine.Witness32.i0f_x86
#print axioms AsIfReal.Machine.Witness32.i1f_x86
#print axioms AsIfReal.Machine.Witness32.i0ef_x86
#print axioms AsIfReal.Machine.Witness32.i1ef_x86
#print axioms AsIfReal.Machine.Witness32.k0f_x86
#print axioms AsIfReal.Machine.Witness32.k1f_x86
#print axioms AsIfReal.Machine.Witness32.k0ef_x86
#print axioms AsIfReal.Machine.Witness32.k1ef_x86
#print axioms AsIfReal.Machine.Witness32.e1f_x86
#print axioms AsIfReal.Machine.Witness32.e1ef_x86
#print axioms AsIfReal.Machine.Witness32.log1mexpf_x86
#print axioms AsIfReal.Machine.Witness32.invsoftplusf_x86
#print axioms AsIfReal.Machine.Witness32.lambert_w0f_x86
#print axioms AsIfReal.Machine.Witness32.dawsnf_x86
#print axioms AsIfReal.Machine.Witness32.sincf_x86
#print axioms AsIfReal.Machine.Witness32.exprelf_x86
#print axioms AsIfReal.Machine.Witness32.log1p_div_xf_x86
#print axioms AsIfReal.Machine.Witness32.tanh_over_xf_x86
#print axioms AsIfReal.Machine.Witness32.atan_over_xf_x86
#print axioms AsIfReal.Machine.Witness32.sinh_over_xf_x86
#print axioms AsIfReal.Machine.Witness32.sigmoid_derivf_x86
#print axioms AsIfReal.Machine.Witness32.tanh_derivf_x86
#print axioms AsIfReal.Machine.Witness32.coshm1f_x86
#print axioms AsIfReal.Machine.Witness32.logcoshf_x86
#print axioms AsIfReal.Machine.Witness32.sechf_x86
#print axioms AsIfReal.Machine.Witness32.exp_neg_sqf_x86
#print axioms AsIfReal.Machine.Witness32.rsqrt1pf_x86
#print axioms AsIfReal.Machine.Witness32.sqrt1pm1f_x86
#print axioms AsIfReal.Machine.Witness32.hypot1f_x86
#print axioms AsIfReal.Machine.Witness32.lorentz_gammaf_x86
#print axioms AsIfReal.Machine.Witness32.norm_pdf_f_x86
#print axioms AsIfReal.Machine.Witness32.log_norm_pdf_f_x86
#print axioms AsIfReal.Machine.Witness32.cauchy_pdff_x86
#print axioms AsIfReal.Machine.Witness32.cauchy_cdff_x86
#print axioms AsIfReal.Machine.Witness32.log_cauchy_pdff_x86
#print axioms AsIfReal.Machine.Witness32.laplace_cdff_x86
#print axioms AsIfReal.Machine.Witness32.gumbel_cdff_x86
#print axioms AsIfReal.Machine.Witness32.expf_arm64
#print axioms AsIfReal.Machine.Witness32.exp2f_arm64
#print axioms AsIfReal.Machine.Witness32.exp10f_arm64
#print axioms AsIfReal.Machine.Witness32.expm1f_arm64
#print axioms AsIfReal.Machine.Witness32.exp2m1f_arm64
#print axioms AsIfReal.Machine.Witness32.exp10m1f_arm64
#print axioms AsIfReal.Machine.Witness32.logf_arm64
#print axioms AsIfReal.Machine.Witness32.log2f_arm64
#print axioms AsIfReal.Machine.Witness32.log10f_arm64
#print axioms AsIfReal.Machine.Witness32.log1pf_arm64
#print axioms AsIfReal.Machine.Witness32.log2p1f_arm64
#print axioms AsIfReal.Machine.Witness32.log10p1f_arm64
#print axioms AsIfReal.Machine.Witness32.sinf_arm64
#print axioms AsIfReal.Machine.Witness32.cosf_arm64
#print axioms AsIfReal.Machine.Witness32.tanf_arm64
#print axioms AsIfReal.Machine.Witness32.sinpif_arm64
#print axioms AsIfReal.Machine.Witness32.cospif_arm64
#print axioms AsIfReal.Machine.Witness32.tanpif_arm64
#print axioms AsIfReal.Machine.Witness32.asinf_arm64
#print axioms AsIfReal.Machine.Witness32.acosf_arm64
#print axioms AsIfReal.Machine.Witness32.atanf_arm64
#print axioms AsIfReal.Machine.Witness32.asinpif_arm64
#print axioms AsIfReal.Machine.Witness32.acospif_arm64
#print axioms AsIfReal.Machine.Witness32.atanpif_arm64
#print axioms AsIfReal.Machine.Witness32.sinhf_arm64
#print axioms AsIfReal.Machine.Witness32.coshf_arm64
#print axioms AsIfReal.Machine.Witness32.tanhf_arm64
#print axioms AsIfReal.Machine.Witness32.asinhf_arm64
#print axioms AsIfReal.Machine.Witness32.acoshf_arm64
#print axioms AsIfReal.Machine.Witness32.atanhf_arm64
#print axioms AsIfReal.Machine.Witness32.erfinvf_arm64
#print axioms AsIfReal.Machine.Witness32.cbrtf_arm64
#print axioms AsIfReal.Machine.Witness32.rsqrtf_arm64
#print axioms AsIfReal.Machine.Witness32.rcbrtf_arm64
#print axioms AsIfReal.Machine.Witness32.sigmoidf_arm64
#print axioms AsIfReal.Machine.Witness32.siluf_arm64
#print axioms AsIfReal.Machine.Witness32.geluf_arm64
#print axioms AsIfReal.Machine.Witness32.gelu_tanhf_arm64
#print axioms AsIfReal.Machine.Witness32.softplusf_arm64
#print axioms AsIfReal.Machine.Witness32.logsigmoidf_arm64
#print axioms AsIfReal.Machine.Witness32.mishf_arm64
#print axioms AsIfReal.Machine.Witness32.softsignf_arm64
#print axioms AsIfReal.Machine.Witness32.eluf_arm64
#print axioms AsIfReal.Machine.Witness32.seluf_arm64
#print axioms AsIfReal.Machine.Witness32.erff_arm64
#print axioms AsIfReal.Machine.Witness32.erfcf_arm64
#print axioms AsIfReal.Machine.Witness32.erfcxf_arm64
#print axioms AsIfReal.Machine.Witness32.normcdff_arm64
#print axioms AsIfReal.Machine.Witness32.logndtrf_arm64
#print axioms AsIfReal.Machine.Witness32.logerfcf_arm64
#print axioms AsIfReal.Machine.Witness32.logitf_arm64
#print axioms AsIfReal.Machine.Witness32.normcdfinvf_arm64
#print axioms AsIfReal.Machine.Witness32.cloglogf_arm64
#print axioms AsIfReal.Machine.Witness32.invcloglogf_arm64
#print axioms AsIfReal.Machine.Witness32.erfcinvf_arm64
#print axioms AsIfReal.Machine.Witness32.tgammaf_arm64
#print axioms AsIfReal.Machine.Witness32.lgammaf_arm64
#print axioms AsIfReal.Machine.Witness32.digammaf_arm64
#print axioms AsIfReal.Machine.Witness32.trigammaf_arm64
#print axioms AsIfReal.Machine.Witness32.j0f_arm64
#print axioms AsIfReal.Machine.Witness32.j1f_arm64
#print axioms AsIfReal.Machine.Witness32.y0f_arm64
#print axioms AsIfReal.Machine.Witness32.y1f_arm64
#print axioms AsIfReal.Machine.Witness32.i0f_arm64
#print axioms AsIfReal.Machine.Witness32.i1f_arm64
#print axioms AsIfReal.Machine.Witness32.i0ef_arm64
#print axioms AsIfReal.Machine.Witness32.i1ef_arm64
#print axioms AsIfReal.Machine.Witness32.k0f_arm64
#print axioms AsIfReal.Machine.Witness32.k1f_arm64
#print axioms AsIfReal.Machine.Witness32.k0ef_arm64
#print axioms AsIfReal.Machine.Witness32.k1ef_arm64
#print axioms AsIfReal.Machine.Witness32.e1f_arm64
#print axioms AsIfReal.Machine.Witness32.e1ef_arm64
#print axioms AsIfReal.Machine.Witness32.log1mexpf_arm64
#print axioms AsIfReal.Machine.Witness32.invsoftplusf_arm64
#print axioms AsIfReal.Machine.Witness32.lambert_w0f_arm64
#print axioms AsIfReal.Machine.Witness32.dawsnf_arm64
#print axioms AsIfReal.Machine.Witness32.sincf_arm64
#print axioms AsIfReal.Machine.Witness32.exprelf_arm64
#print axioms AsIfReal.Machine.Witness32.log1p_div_xf_arm64
#print axioms AsIfReal.Machine.Witness32.tanh_over_xf_arm64
#print axioms AsIfReal.Machine.Witness32.atan_over_xf_arm64
#print axioms AsIfReal.Machine.Witness32.sinh_over_xf_arm64
#print axioms AsIfReal.Machine.Witness32.sigmoid_derivf_arm64
#print axioms AsIfReal.Machine.Witness32.tanh_derivf_arm64
#print axioms AsIfReal.Machine.Witness32.coshm1f_arm64
#print axioms AsIfReal.Machine.Witness32.logcoshf_arm64
#print axioms AsIfReal.Machine.Witness32.sechf_arm64
#print axioms AsIfReal.Machine.Witness32.exp_neg_sqf_arm64
#print axioms AsIfReal.Machine.Witness32.rsqrt1pf_arm64
#print axioms AsIfReal.Machine.Witness32.sqrt1pm1f_arm64
#print axioms AsIfReal.Machine.Witness32.hypot1f_arm64
#print axioms AsIfReal.Machine.Witness32.lorentz_gammaf_arm64
#print axioms AsIfReal.Machine.Witness32.norm_pdf_f_arm64
#print axioms AsIfReal.Machine.Witness32.log_norm_pdf_f_arm64
#print axioms AsIfReal.Machine.Witness32.cauchy_pdff_arm64
#print axioms AsIfReal.Machine.Witness32.cauchy_cdff_arm64
#print axioms AsIfReal.Machine.Witness32.log_cauchy_pdff_arm64
#print axioms AsIfReal.Machine.Witness32.laplace_cdff_arm64
#print axioms AsIfReal.Machine.Witness32.gumbel_cdff_arm64
#print axioms AsIfReal.Machine.Witness32.sincos
#print axioms AsIfReal.Machine.sincosf_x86
#print axioms AsIfReal.Machine.sincosf_arm64
#print axioms AsIfReal.Machine.Witness32.sincosf_x86
#print axioms AsIfReal.Machine.Witness32.sincosf_arm64
#print axioms AsIfReal.PTX64.cbrt
#print axioms AsIfReal.PTX64.acos
#print axioms AsIfReal.PTX64.acosh
#print axioms AsIfReal.PTX64.acospi
#print axioms AsIfReal.PTX64.asin
#print axioms AsIfReal.PTX64.asinh
#print axioms AsIfReal.PTX64.asinpi
#print axioms AsIfReal.PTX64.atan
#print axioms AsIfReal.PTX64.atan2
#print axioms AsIfReal.PTX64.atan2f
#print axioms AsIfReal.PTX64.atanh
#print axioms AsIfReal.PTX64.atanpi
#print axioms AsIfReal.PTX64.cos
#print axioms AsIfReal.PTX64.cosh
#print axioms AsIfReal.PTX64.cospi
#print axioms AsIfReal.PTX64.exp
#print axioms AsIfReal.PTX64.exp10
#print axioms AsIfReal.PTX64.exp2
#print axioms AsIfReal.PTX64.expm1
#print axioms AsIfReal.PTX64.fmaf
#print axioms AsIfReal.PTX64.fmodf
#print axioms AsIfReal.PTX64.hypot
#print axioms AsIfReal.PTX64.hypotf
#print axioms AsIfReal.PTX64.log
#print axioms AsIfReal.PTX64.log10
#print axioms AsIfReal.PTX64.log1p
#print axioms AsIfReal.PTX64.log2
#print axioms AsIfReal.PTX64.rsqrt
#print axioms AsIfReal.PTX64.sin
#print axioms AsIfReal.PTX64.sinh
#print axioms AsIfReal.PTX64.sinpi
#print axioms AsIfReal.PTX64.tan
#print axioms AsIfReal.PTX64.tanh
#print axioms AsIfReal.PTX64.tanpi
#print axioms AsIfReal.PTX64.fma
#print axioms AsIfReal.PTX64.fmod
#print axioms AsIfReal.PTX64.pow
#print axioms AsIfReal.PTX64.powf
#print axioms AsIfReal.TPU32.expf
#print axioms AsIfReal.TPU32.cbrtf
#print axioms AsIfReal.TPU32.tgammaf
#print axioms AsIfReal.TPU32.y1f
#print axioms AsIfReal.TPU64.One.exp
#print axioms AsIfReal.TPU64.One.cbrt
#print axioms AsIfReal.TPU64.Pairs.pow
#print axioms AsIfReal.TPU64.Pairs.hypot
