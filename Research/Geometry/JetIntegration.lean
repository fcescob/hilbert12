import Research.Geometry.JetIntegrationSeries
import Research.Geometry.JetLattice
import Research.Geometry.JetRestriction

/-! At a finite place, convergence of the tangent action at a smooth generic
point forces convergence of the integral images of all generic jets. The
special fiber of the full pullback need not be smooth or irreducible. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  (Y : Model K) [IsProper Y.π] (w : Place D)
local notation "F" => w.adicCompletion D
local notation "O" => (w.adicCompletionIntegers D : Type)
variable [Algebra K (w.adicCompletion D)] (Z : Y.Pt (w.adicCompletion D))
  {J : Type} [Fintype J] [DecidableEq J]
  (B : Module.Basis J (w.adicCompletion D) (Y.TangentSpace Z))
  (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
  {g : Spec (.of (w.adicCompletionIntegers D)) ⟶ Base K}
  {z : Spec (.of (w.adicCompletionIntegers D)) ⟶ pullback Y.π g}
  {a₀ : Y.returnSubmonoid Z} {d : J → w.adicCompletion D}
local notation "y" => z (closedPoint O)

/-- At the specified integral section, one nonresonant generic return
controls every jet of every other return. Only the generic tangent basis
is fixed, without a choice of integral coordinates or lattice. -/
theorem jetsTendstoId_of_tangentMatrix {l : Filter (Y.returnSubmonoid Z)}
    (hU : Y.tangentPoint Z ∈ U) (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)
    (hJ : Y.tangentMatrix Z B a₀ = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    (hl : Tendsto (Y.tangentMatrix Z B) l (𝓝 1)) :
    JetsTendstoId (sectionPrime z y rfl) l
      (fun a => loop (Y.baseEnd g a.val) y (fixed_reduction (Y.integralJetSection_fixed Z hz hZ a) rfl)) := by
  have hg := Y.integralJetSection_base Z hz hZ
  have hfix := Y.integralJetSection_fixed Z hz hZ
  obtain ⟨C, hC⟩ := Y.exists_tendsto_coordEnd Z B U hU hJ hn hl
  obtain ⟨φ, hφ, hker, hloop⟩ := Y.exists_jetRestriction hg hz hZ C hfix
  let : Algebra O ((pullback Y.π g).presheaf.stalk y) := (stalkBase (pullback.snd Y.π g) y).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π g)
  have := adicCompletionIntegers_finite_residue w
  have := finite_stalk_residue (z := z) rfl
  have := sectionPrime_finite (π := pullback.snd Y.π g) («y» := y) rfl hz rfl
  apply jetsTendstoId_of_coeff w φ hφ hker
  intro r m
  exact (hC (φ r) m).congr fun a => congrArg (MvPowerSeries.coeff m) (hloop a r).symm

/-- Reindexing lets the filter live on returns before an extension of the
coefficient field, or on an arbitrary family of such returns. -/
theorem jetsTendstoId_of_tangentMatrix_along {I : Type*} {l : Filter I}
    (a : I → Y.returnSubmonoid Z) (hU : Y.tangentPoint Z ∈ U)
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)
    (hJ : Y.tangentMatrix Z B a₀ = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    (hl : Tendsto (fun i => Y.tangentMatrix Z B (a i)) l (𝓝 1)) :
    JetsTendstoId (sectionPrime z y rfl) l (fun i => loop (Y.baseEnd g (a i).val) y
      (fixed_reduction (Y.integralJetSection_fixed Z hz hZ (a i)) rfl)) := by
  have ht : Tendsto (Y.tangentMatrix Z B) (l.map a) (𝓝 1) := by
    rw [tendsto_map'_iff]; exact hl
  exact Y.jetsTendstoId_of_tangentMatrix w Z B U hU hz hZ hJ hn ht

#print axioms jetsTendstoId_of_tangentMatrix
#print axioms jetsTendstoId_of_tangentMatrix_along
end TorsionFields.Geometry.Model
