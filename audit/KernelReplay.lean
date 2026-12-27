import Lean
import Lean.Replay

/-! Read compiled proof terms, without calling tactics from the development.
Walk the raw dependency graph (including opaque bodies and inductive families)
rather than relying on cached axiom reports. Then submit the project and the
non-mathlib proof dependencies to a fresh kernel. Run after `lake build Universal`.
-/
open Lean

private def project (m : Name) : Bool :=
  [`Universal, `OrbitField, `NormalFourier, `TorsionSeparation, `TwistedTorsion,
    `CircularDescent].any (·.isPrefixOf m)

private def proofClosure (src : Kernel.Environment) (roots : Array Name) :
    IO (Std.HashSet Name × NameSet) := do
  let mut seen := ({} : Std.HashSet Name)
  let mut axioms := ({} : NameSet)
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := src.find? n | throw <| IO.userError s!"missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"nonlogical dependency: {n}"
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"nonstandard axiom: {n}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do stack := stack.push dep
    if let .inductInfo i := ci then
      for dep in i.all do unless seen.contains dep do stack := stack.push dep
  return (seen, axioms)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Universal}] {}
  let base ← importModules #[{module := `Mathlib}, {module := `Lean}] {}
  let mut roots := #[]
  let mut modules := 0
  let mut compilerOnly := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless project m do continue
    modules := modules + 1
    for n in data.constNames do
      let some ci := src.toKernelEnv.find? n | throw <| IO.userError s!"missing project constant {n}"
      if (ci.isUnsafe || ci.isPartial) && n.toString.endsWith "._unsafe_rec" then
        compilerOnly := compilerOnly + 1
      else
        roots := roots.push n
  for n in #[`TorsionFields.manuscript, `TorsionFields.hilbert12_generation,
             `TorsionFields.rational_arguments,
             `TorsionFields.Ground.short_plan, `TorsionFields.Five.example_verified] do
    unless roots.contains n do throw <| IO.userError s!"missing root theorem: {n}"
  let (core, _) ← proofClosure src.toKernelEnv
    #[`TorsionFields.hilbert12_generation, `TorsionFields.rational_arguments]
  for n in core do
    if let some i := src.getModuleIdxFor? n then
      let m := src.header.moduleNames[i.toNat]!
      if (`OAI).isPrefixOf m || (`TauCeti).isPrefixOf m then
        throw <| IO.userError s!"generation unexpectedly uses {m}"
  let (mainProof, _) ← proofClosure src.toKernelEnv #[`TorsionFields.manuscript]
  let critical := `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
  unless mainProof.contains critical do throw <| IO.userError "missing critical-line proof"
  IO.println "Generation is independent of the analytic acceleration; the manuscript includes it."
  let (used, axs) ← proofClosure src.toKernelEnv roots
  IO.println s!"{roots.size} logical declarations in {modules} project modules; {compilerOnly} compiler-only recursors"
  IO.println s!"Raw transitive closure: {used.size} declarations; axioms: {axs.toList}"
  let mut needed : Std.HashMap Name ConstantInfo := {}
  let mut origins : NameSet := {}
  for n in used do
    if base.contains n then continue
    let some i := src.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    origins := origins.insert src.header.moduleNames[i.toNat]!
    needed := needed.insert n (src.toKernelEnv.find? n).get!
  for n in roots do
    unless needed.contains n do throw <| IO.userError s!"base already contained {n}"
  IO.println s!"Replaying {needed.size} declarations from {origins.size} modules over Lean and mathlib."
  let verified ← base.toKernelEnv.replay needed
  for (n, _) in needed do
    if (verified.find? n).isNone then throw <| IO.userError s!"missing after replay: {n}"
  IO.println s!"Kernel accepted all {needed.size} declarations."
