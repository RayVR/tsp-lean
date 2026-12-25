import ImportGraph.Imports

/-! Put the imports for one group of project modules before this file. -/

open Lean Meta Elab Command

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

/-- Keep the type from Lean. Give the outer binders and the result in different fields. -/
private def describe (ci : ConstantInfo) (p : Position) : MetaM Json := do
  let env ← getEnv
  let doc := (← findSimpleDocString? env ci.name).getD ""
  let refs (e : Expr) := e.getUsedConstants.map (·.toString)
  let (args, result) ← forallTelescope ci.type fun xs body => do
    let args ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return (d.userName.eraseMacroScopes.toString, (← ppExpr d.type).pretty)
    return (args, (← ppExpr body).pretty)
  return json% {
    name: $(ci.name.toString), kind: $(kind ci), line: $(p.line), col: $(p.column),
    doc: $doc, privateName: $(isPrivateName ci.name), internal: $(ci.name.isInternal),
    statement: $((← ppExpr ci.type).pretty), binders: $args, conclusion: $result,
    typeRefs: $(refs ci.type), valueRefs: $((ci.value? true).map refs |>.getD #[]) }

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let modules := (env.header.imports.map (·.module)).erase `Init |>.erase `ImportGraph.Imports
  if modules.isEmpty then return
  let path := System.FilePath.mk (← readThe Core.Context).fileName
  let out ← IO.FS.Handle.mk (path.withExtension "jsonl") .write
  for md in modules do
    let some idx := env.getModuleIdx? md | throwError "Unknown module {md}"
    let docs := (getModuleDoc? env md).getD #[] |>.map (·.doc)
    let imports := (env.importsOf md).map (·.toString)
    out.putStrLn (json% {module: $(md.toString), imports: $imports, docs: $docs}).compress
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if let some ranges ← findDeclarationRanges? ci.name then
        out.putStrLn (← describe ci ranges.selectionRange.pos).compress
    out.flush
