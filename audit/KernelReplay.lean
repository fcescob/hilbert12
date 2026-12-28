import Lean
import Lean.Replay

/-! Read compiled proof terms, without calling tactics from the development.
Walk the raw dependency graph (including opaque bodies and inductive families)
rather than relying on cached axiom reports. Then submit the project and the
non-mathlib proof dependencies to a fresh kernel. `sh verify.sh research`
adds the integer-value theorems and the geometric development.
-/
open Lean

private def project (m : Name) : Bool :=
  [`Universal, `OrbitField, `NormalFourier, `TorsionSeparation, `TwistedTorsion,
    `CircularDescent, `Research].any (·.isPrefixOf m)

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

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["research"] do
    throw <| IO.userError "expected no arguments or 'research'"
  let research := args == ["research"]
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := if research then `Research else `Universal}] {}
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
  if research then
    let some (.thmInfo proof) := src.toKernelEnv.find? `TorsionFields.hilbert12_combined
      | throw <| IO.userError "missing combined theorem"
    unless proof.type == .const `Hilbert12.Hilbert12Combined [] do
      throw <| IO.userError "the combined proof must prove the external proposition directly"
    for n in #[`TorsionFields.RayWave.integer_arguments,
               `TorsionFields.hilbert12_combined,
               `TorsionFields.Combined.classical_cm,
               `TorsionFields.Combined.j_weber_ray,
               `TorsionFields.Combined.entire_recipe,
               `TorsionFields.Combined.hit_iff,
               `TorsionFields.Combined.eventually_separates,
               `TorsionFields.RayWave.integer_lattice,
               `TorsionFields.RayWave.Code.signed_samples,
               `TorsionFields.RayWave.Code.simultaneous_trace,
               `TorsionFields.RayWave.Code.onResidues_action,
               `TorsionFields.RayWave.Code.distribution,
               `TorsionFields.RayWave.Code.exact_density,
               `TorsionFields.RayWave.Concrete.integer_cubic,
               `TorsionFields.Geometry.proper_periodicity,
               `TorsionFields.Geometry.periodic_iff_terminal_preimage,
               `TorsionFields.Geometry.Model.periodicField_eq_finiteField,
               `TorsionFields.Geometry.Model.finiteField_abelian,
               `TorsionFields.Geometry.zero_dimensional,
               `TorsionFields.Geometry.norm_field,
               `TorsionFields.Geometry.Model.stableSubsystem_periodicField,
               `TorsionFields.Geometry.Model.finite_over_stable_iff,
               `TorsionFields.Geometry.Disk.jets_of_fixing_finiteField,
               `TorsionFields.Geometry.realizes_of_classified_no_cm,
               `TorsionFields.Geometry.CMReflex.mem_diagonal_iff,
               `TorsionFields.Geometry.CMModel.exists_good_model,
               `TorsionFields.Geometry.CMModel.Wild.frobeniusAt_descEnd,
               `TorsionFields.Geometry.RankTest.ray_character_monomial,
               `TorsionFields.Geometry.RankTest.extend_qp_character,
               `TorsionFields.Geometry.SemisimpleFamily.finite_additive_character,
               `TorsionFields.Geometry.Model.agree_on_finite_tower,
               `TorsionFields.Geometry.Model.Vector.tendsto_eigen_of_fixing_finiteField,
               `TorsionFields.Geometry.IdealCharacter.WeightLaw.exists_integral,
               `TorsionFields.Geometry.Model.finite_powered_branch,
               `TorsionFields.Geometry.Model.uniform_etale_returns,
               `TorsionFields.Geometry.Model.exists_uniform_model_open,
               `TorsionFields.Geometry.Model.dense_finiteOrbit,
               `TorsionFields.Geometry.Model.normalExceptional_eq,
               `TorsionFields.Geometry.Model.exists_normal_anchor_square,
               `TorsionFields.Geometry.Model.SplitChart.jacobian_prime_eq_p_smul,
               `TorsionFields.Geometry.Model.SplitChart.Diagonal.not_sq_dvd_value_prime,
               `TorsionFields.Geometry.Model.eventually_act_of_jets_on_geometric_inverse,
               `TorsionFields.Geometry.Model.eigenbasis_of_towerTests,
               `TorsionFields.Geometry.Model.weightLaw_of_tendsto,
               `TorsionFields.Geometry.Model.GenericEtaleOn.exists_tangent_eigenbasis,
               `TorsionFields.Geometry.Model.exists_allowed_of_splitCharts,
               `TorsionFields.Geometry.Model.jetsTendstoId_of_tangentMatrix,
               `TorsionFields.Geometry.Model.rowFields_le_of_recurring,
               `TorsionFields.Geometry.LubinCoordinates.IsLift.exists_conjugacy,
               `TorsionFields.Geometry.VerticalBranch.exists_uniform_etale_chart,
               `TorsionFields.Geometry.frobenius_generate_prime_norm,
               `TorsionFields.Geometry.CMModel.finiteNorm_uniformizer,
               `TorsionFields.Geometry.CMModel.exists_conjugate_isogenies,
               `TorsionFields.Geometry.CMModel.GoodModel.special_centralizer,
               `TorsionFields.Geometry.CMModel.existsUnique_linear_extension,
               `TorsionFields.Geometry.CMModel.hasInvariantAffineCover,
               `TorsionFields.Geometry.CMModel.norm_conjugate_le_sqrt,
               `TorsionFields.Geometry.CMModel.exists_comparisons,
               `TorsionFields.Geometry.CMModel.Comparisons.defect_pow,
               `TorsionFields.Geometry.CMModel.eventually_word_of_absoluteFrobAt,
               `TorsionFields.Geometry.CMModel.word_list,
               `TorsionFields.Geometry.CMModel.exists_formula,
               `TorsionFields.Geometry.CMModel.HasFormula.frobenius,
               `TorsionFields.Geometry.CMModel.HasFormula.periodicField,
               `TorsionFields.Geometry.HalfRow.proper_model,
               `TorsionFields.Geometry.Classified.realizes,
               `TorsionFields.Geometry.Model.controlled_of_surjective,
               `TorsionFields.Geometry.Model.finiteOver_stable,
               `TorsionFields.Geometry.Model.classified,
               `TorsionFields.Geometry.exact_proper_fields,
               `TorsionFields.Geometry.realizes_infinite_iff,
               `TorsionFields.Geometry.realizes_all_iff_contains,
               `TorsionFields.Geometry.geometric_exponential_threshold,
               `TorsionFields.Geometry.Model.OpenChart.exists_convergent_ray,
               `TorsionFields.Geometry.RankTest.matrix_signedRay_kernel,
               `TorsionFields.Geometry.KernelResidue.eventually_pairs,
               `TorsionFields.Geometry.Model.universal_kernel,
               `TorsionFields.Geometry.Model.finiteField_finiteOver_allRows,
               `TorsionFields.Geometry.UnitSpectrum.unitTorus_iff,
               `TorsionFields.Geometry.geometric_criterion,
               `TorsionFields.Geometry.realizes_comparison_extension,
               `TorsionFields.Geometry.Model.missing_cyclic_layers,
               `TorsionFields.Geometry.unbounded_exponent,
               `TorsionFields.Geometry.maximal_abelian_iff_rank_zero,
               `TorsionFields.Geometry.Wei.comparison_formula,
               `TorsionFields.Geometry.Wei.field_eq_adjacent,
               `TorsionFields.Geometry.Wei.not_geometric_real_abelian,
               `TorsionFields.Geometry.comparison_dimension_iff,
               `TorsionFields.Geometry.comparison_contains_iff,
               `TorsionFields.Geometry.sharp_cm_dimension,
               `TorsionFields.Geometry.HalfRow.exists_marked_tower,
               `TorsionFields.Geometry.CMModel.HasFormula.fixes_level_iff_unique,
               `TorsionFields.Geometry.Dyadic.open_counterexample,
               `TorsionFields.Geometry.integral_test,
               `TorsionFields.Geometry.exponential_threshold,
               `TorsionFields.Rigidity.InverseSpectrum.frobenius_inverse_density,
               `TorsionFields.Rigidity.ProperRealization.realization,
               `TorsionFields.Rigidity.PrimeGrid.Split.padic_valuation,
               `TorsionFields.Rigidity.CM.GridCounts.type_orbit_ncard_le,
               `TorsionFields.RayWave.Code.groundReciprocity,
               `TorsionFields.RayWave.Code.trace_intersection,
               `TorsionFields.Rigidity.Boundary.cofinite_rigidity,
               `TorsionFields.Rigidity.GridCount.torsion_nonzero] do
      unless roots.contains n do throw <| IO.userError s!"missing research theorem: {n}"
  let mut generation := #[`TorsionFields.hilbert12_generation, `TorsionFields.rational_arguments]
  if research then
    generation := generation ++ #[`TorsionFields.RayWave.integer_arguments,
      `TorsionFields.RayWave.integer_lattice, `TorsionFields.RayWave.Code.groundReciprocity]
  let (core, _) ← proofClosure src.toKernelEnv generation
  for n in core do
    if let some i := src.getModuleIdxFor? n then
      let m := src.header.moduleNames[i.toNat]!
      if (`OAI).isPrefixOf m || (`TauCeti).isPrefixOf m then
        throw <| IO.userError s!"generation unexpectedly uses {m}"
  let (mainProof, _) ← proofClosure src.toKernelEnv #[`TorsionFields.manuscript]
  let critical := `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
  unless mainProof.contains critical do throw <| IO.userError "missing critical-line proof"
  if research then
    let (survey, _) ← proofClosure src.toKernelEnv #[`TorsionFields.RayWave.Code.signed_samples]
    unless survey.contains critical do throw <| IO.userError "missing integer survey acceleration"
    let (geo, geoAxioms) ← proofClosure src.toKernelEnv #[
      `TorsionFields.Geometry.exact_proper_fields, `TorsionFields.Geometry.geometric_criterion,
      `TorsionFields.Geometry.sharp_cm_dimension, `TorsionFields.Geometry.Model.missing_cyclic_layers,
      `TorsionFields.Geometry.Wei.not_geometric_real_abelian]
    -- The CM comparison uses the effective degree-one prime bound. This is
    -- a proved input, distinct from either theorem about analytic generators.
    for n in #[critical, `TorsionFields.Geometry.ray_generate_prime_norm_le] do
      unless geo.contains n do throw <| IO.userError s!"missing geometric prime input: {n}"
    for n in #[`TorsionFields.hilbert12_generation, `TorsionFields.RayWave.integer_arguments] do
      if geo.contains n then throw <| IO.userError s!"geometric classification unexpectedly uses {n}"
    IO.println s!"Geometric theorem closure: {geo.size} declarations; axioms: {geoAxioms.toList}"
    IO.println "Geometry uses the critical-line proof for degree-one primes, not the analytic generators."
  IO.println "Analytic generation is independent of the prime bound; the manuscript includes it."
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
  if research then
    -- Check the proof *against* the original definitions. The class-field
    -- library is not imported into the kernel in which we replay them.
    let published ← importModules #[{module := `PublishedCombined}] {}
    let (spec, _) ← proofClosure published.toKernelEnv #[`Hilbert12.Hilbert12Combined]
    let mut count := 0
    for n in spec do
      if base.contains n then continue
      let some i := published.getModuleIdxFor? n | throw <| IO.userError s!"unowned specification constant: {n}"
      unless published.header.moduleNames[i.toNat]! == `PublishedCombined do
        throw <| IO.userError s!"unexpected dependency of the standalone problem: {n}"
      needed := needed.insert n (published.toKernelEnv.find? n).get!
      count := count + 1
    unless count > 0 && spec.contains `Hilbert12.Hilbert12Combined do
      throw <| IO.userError "empty published problem"
    origins := origins.insert `PublishedCombined
    IO.println s!"Using {count} independently compiled declarations from the published Hilbert12Combined."
  for n in roots do
    unless needed.contains n do throw <| IO.userError s!"base already contained {n}"
  IO.println s!"Replaying {needed.size} declarations from {origins.size} modules over Lean and mathlib."
  let verified ← base.toKernelEnv.replay needed
  for (n, _) in needed do
    if (verified.find? n).isNone then throw <| IO.userError s!"missing after replay: {n}"
  IO.println s!"Kernel accepted all {needed.size} declarations."
