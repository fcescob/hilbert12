import Export.Parse
import Lean.Replay

/-! Read proof terms, not executable prover extensions, from the pinned
PadicLogarithms export. The only installed constants are those that the
kernel has checked over mathlib and the three field-calculus modules. -/
open Lean

def main (files : List String) : IO Unit := do
  let [file] := files | throw <| IO.userError "expected the PadicLogarithms solution export"
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `Mathlib},
    {module := `OAI.NumberTheory.Transcendence.Fields.Kaehler}]
  let base ← importModules imports {}
  let decls ← IO.FS.withFile file .read fun handle => do
    let data ← Export.parseStream (.ofHandle handle)
    pure <| data.constMap.filter fun n _ => !base.contains n
  for (n, ci) in decls do
    if ci.isAxiom then throw <| IO.userError s!"unexpected axiom in export: {n}"
  IO.println s!"Replaying {decls.size} declarations in Lean's kernel."
  let env ← base.toKernelEnv.replay decls
  let target := `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms
  let some (.thmInfo _) := env.find? target | throw <| IO.userError s!"missing theorem {target}"
  let constants := env.constants.foldStage2 (fun cs _ c => cs.push c) #[]
  saveModuleData "PadicCertificates.olean" `PadicCertificates {
    isModule := false, imports, constants, constNames := constants.map (·.name),
    extraConstNames := #[], entries := #[] }
  IO.println s!"Kernel accepted {constants.size} declarations, including {target}."
