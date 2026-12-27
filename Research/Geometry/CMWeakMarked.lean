import Research.Geometry.CMDivision
import Research.Geometry.CMWeakField
import Lib.Shimura.WeakNeron.ProjectiveCharts.WeakModel

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/PhysicalCMMarkedProlongation.
Use the generic uniformisation count and the common projective inertia field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory New New.Variety NumberField IsLocalRing

namespace TorsionFields.Geometry.CMModel

/-- The projective model and all levels of auxiliary torsion use the same inertia field.
The generic fibre there admits a finite family of weak Néron charts. -/
theorem marked_prolongation_of_unramified_division {K : IntermediateField ℚ ℂ} [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
    {ι : Type} [Finite ι] (L : LineBundle C.left ι) (emb : L.IsProjEmbedding C.hom)
    {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (unram : ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      WeakNeron.SH V F ∧
      {m : ℕ | (m : ResidueField V) ≠ 0 ∧ Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} = m ^ (2 * g)}.Infinite ∧
      (∃ (ι : Type) (_ : Finite ι) (N : LineBundle Y.left ι), N.IsProjEmbedding Y.hom) ∧
      ∃ (n : ℕ) (M : Fin n → WeakNeron.Model V Y),
        (∀ i, (M i).Irr) ∧ WeakNeron.HasWeakNeronLifting M := by
  obtain ⟨T, fin, hs, counts, N, hN⟩ := strictLocal_counts_of_unramified_division hp L emb dim
    (card_geometric_division_of_uniformisation hp u dim rank Ω) hv unram
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj X
  have := hs.1
  have := hs.2.2.1
  have := hs.2.2.2
  exact ⟨T, fin, hs, counts, ⟨ι, inferInstance, N, hN⟩, WeakNeron.exists_weakNeron V F inferInstance Y
    (inferInstanceAs (Smooth (pullback.snd X.hom f))) hN⟩

end TorsionFields.Geometry.CMModel
