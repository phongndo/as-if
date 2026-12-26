import Lean.Util.CollectAxioms
import CheckObjects

/-!
Read the declarations exported by the generated module. A transport
must use the named execution theorem with the entire original type as
its predicate, abstracting all occurrences of the code or instruction
list. A constant predicate would let a proof ignore the extracted bytes.
-/

open Lean

-- Even two distinct, correctly extracted functions can have equal bytes.
example : AsIf.X86.AXPBY.bytesAXPBY16 = AsIf.X86.MoETop2Merge.bytesMoETop2Merge16 :=
  by decide +kernel

example : AsIf.AArch64.AXPBYNEON.bytes = AsIf.AArch64.MoETop2MergeNEON.bytes :=
  by decide +kernel

-- Lean shares the tails of long list literals with let bindings. Eliminate
-- those without unfolding a byte constant. Every element must be a byte.
private def readLiteral (literal : Expr) (name : Name) : MetaM String := do
  let mut value ← Meta.zetaReduce literal
  let mut bytes := #[]
  repeat
    match value.getAppFnArgs with
    | (`List.nil, #[_]) => break
    | (`List.cons, #[_, x, xs]) =>
      let some b := x.nat? | throwError "expected a byte in {name}"
      unless b < 256 do throwError "byte out of range in {name}"
      bytes := bytes.push (toString b)
      value := xs
    | _ => throwError "nonliteral object bytes in {name}"
  if bytes.isEmpty then throwError "empty object in {name}"
  return String.intercalate "," bytes.toList

private def checkApplication (name : Name) (t : TheoremVal)
    (code literal : Expr) (source object : Name) (decoder : Option Name) :
    Elab.Command.CommandElabM Unit := do
  let (subject, pred, equality, theoremRef) ← match t.value.getAppFnArgs, decoder with
  | (`LeafContracts.onCode, #[_, model, actual, p, eq, proof]), none => do
    unless model == code && actual == literal do throwError "wrong code in {name}"
    unless t.type == (mkApp p literal).headBeta do
      throwError "missing extracted bytes in {name}"
    pure (model, p, eq, proof)
  | (`LeafContracts.onInstructions, #[_, _, model, actual, ops, decode, p, eq, parsed, proof]),
      some d => do
    unless model == code && actual == literal && parsed.isConstOf d do
      throwError "wrong decode in {name}"
    let some (_, decoded, instructions) := (← getConstInfo d).type.eq?
      | throwError "missing decoder equality for {name}"
    unless decoded == mkApp decode code && instructions.isAppOfArity `Option.some 2 &&
        instructions.appArg! == ops do throwError "wrong decoded program in {name}"
    let (`Exists, #[_, .lam _ _ body _]) := t.type.getAppFnArgs
      | throwError "missing program in {name}"
    let (`And, #[ok, result]) := body.getAppFnArgs | throwError "missing execution in {name}"
    let some (_, lhs, rhs) := ok.eq? | throwError "missing byte equality in {name}"
    unless lhs == mkApp decode literal && rhs.isAppOfArity `Option.some 2 &&
        rhs.appArg! == mkBVar 0 && result == (mkApp p (mkBVar 0)).headBeta do
      throwError "missing shared decoded program in {name}"
    pure (ops, p, eq, proof)
  | _, _ => throwError "unexpected derivation of {name}"
  unless equality.isConstOf object && theoremRef.isConstOf source do
    throwError "wrong object or execution theorem for {name}"
  let .lam _ _ body _ := pred | throwError "missing predicate for {name}"
  unless body.hasLooseBVar 0 && (body.find? (· == subject)).isNone &&
      (mkApp pred subject).headBeta == (← getConstInfo source).type do
    throwError "changed execution statement in {name}"

private def reject (object owner theoremName : Name) (bridge : Option Name)
    (reason : String) : MetaM Unit := do
  let message ← try
      let _ ← LeafContracts.transport object owner theoremName bridge
      pure ""
    catch e => e.toMessageData.toString
  unless message.contains reason do
    throwError "expected {reason} for {theoremName}, got {message}"

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CheckObjects | throwError "missing CheckObjects"
  let origin (name : Name) := env.getModuleIdxFor? name == some idx
  let mut bytes : NameMap Name := {}
  for line in (← IO.FS.readFile "tools/byte-bindings.txt").splitOn "\n" do
    if line.isEmpty then continue
    let c :: s :: _ := line.splitOn " " | throwError "invalid byte binding"
    bytes := bytes.insert s.toName c.toName
  let mut raw := 0
  let mut decoded := 0
  let mut returns := 0
  for line in (← IO.FS.readFile "tools/leaf-contracts.txt").splitOn "\n" do
    if line.isEmpty then continue
    let s :: _ :: _ :: _ :: thm :: rest := line.splitOn " " | throwError "invalid leaf contract"
    let some constant := bytes.find? s.toName | throwError "unexpected leaf {s}"
    bytes := bytes.erase s.toName
    let object := Name.mkSimple ("object_" ++ s)
    let name := (`Extracted).str s
    let .thmInfo t ← getConstInfo name | throwError "missing execution proof {name}"
    let .thmInfo b ← getConstInfo object | throwError "missing object proof {object}"
    let some (_, code, literal) := b.type.eq? | throwError "missing equality for {object}"
    unless origin name && origin object && code.isConstOf constant do
      throwError "wrong theorem owner or byte constant for {name}"
    let contents ← Elab.Command.liftTermElabM (readLiteral literal name)
    IO.println s!"ELF literal {s} {contents}"
    let bridge := rest.head?.map String.toName
    checkApplication name t code literal thm.toName object bridge
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} uses {ax}"
    -- A flat decoder can occur in either transport shape. Derive its
    -- presence from the checked statement, independently of the generator.
    let isRv := (t.type.find? (·.isConstOf `AsIf.RISCV.ISA.decodeBytes)).isSome
    let isArm := (t.type.find? (·.isConstOf `AsIf.AArch64.ISA.decodeBytes)).isSome
    if isRv || isArm then
      let finish := (`Returns).str s
      let .thmInfo ret ← getConstInfo finish | throwError "missing return proof in {name}"
      let property := if isRv then `LeafReturns.RISCV.Finishes else `LeafReturns.AArch64.Finishes
      unless isRv != isArm && origin finish && ret.type == mkApp (mkConst property) literal do
        throwError "wrong return statement in {name}"
      for ax in ← collectAxioms finish do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{finish} uses {ax}"
      returns := returns + 1
    if bridge.isSome then decoded := decoded + 1 else raw := raw + 1
  unless bytes.isEmpty && raw > 0 && decoded > 0 do throwError "incomplete byte contracts"
  Elab.Command.liftTermElabM do
    -- Different function in the same object. A theorem that assumes Run.
    reject `object_as_if_hypotf_lt_block16 `AsIf.X86.HypotBlock
      `AsIf.X86.HypotBlock.block8_correct none "does not establish execution"
    reject `object_as_if_bf16_4x2_narrow `AsIf.X86.DotNarrow
      `AsIf.X86.Dot.Narrow.result none "does not establish execution"
    -- A byte search or a test for definitional equality confuses these.
    reject `object_as_if_axpby16_avx512 `AsIf.X86.MoETop2Merge
      `AsIf.X86.MoETop2Merge.moe_top2_merge16_avx512_correct none "does not establish execution"
    reject `object_as_if_axpby_neon_loop `AsIf.AArch64.MoETop2MergeNEON
      `AsIf.AArch64.MoETop2MergeNEON.neon_moe_top2_merge_correct none "does not establish execution"
    -- Wrong decoder, then the right decoder and a theorem for another list.
    reject `object_as_if_rmsnorm_scale_rvv_step `AsIf.RISCV.RMSNormRVV
      `AsIf.RISCV.RMSNormRVV.rvv_rmsnorm_scale_correct
      (some `AsIf.RISCV.RMSNormRVV.decode_sq_ok) "does not decode"
    reject `object_as_if_rmsnorm_scale_rvv_step `AsIf.RISCV.RMSNormRVV
      `AsIf.RISCV.RMSNormRVV.rvv_rmsnorm_sq_correct
      (some `AsIf.RISCV.RMSNormRVV.decode_ok) "does not evaluate"
  IO.println s!"ELF contracts checked {raw} byte statements and {decoded} decoded lists, {returns} final returns, rejected 6 wrong links"
