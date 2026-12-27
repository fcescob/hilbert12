import Research.Geometry.TowerEigenbasisSplit

/-! Simultaneous eigenvectors at a finite-orbit point of the generic étale open. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory IntermediateField Module
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] {Y : Model K} [IsProper Y.π] {Z : Y.Pt D} {U : Y.X.Opens}
  [Smooth (U.ι ≫ Y.π)]

/-- The compositum of the two normal closures contains the test field and
a copy of each base-field embedding, without needing a chosen `K`-algebra
structure on the test field. -/
theorem GenericEtaleOn.nonempty_towerTest (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U)
    {n : Type} [Fintype n] [DecidableEq n] (B : Basis n D (Y.TangentSpace Z))
    (E : Type) [Field E] [Algebra D E] [FiniteDimensional D E] (a : Y.returnSubmonoid Z) :
    Nonempty (Y.TowerTest (Y.change i Z) (Y.tangentMatrix Z B) E a) := by
  have : NumberField E := NumberField.of_module_finite D E
  let F := normalClosure ℚ E ℂ
  let G := normalClosure ℚ K ℂ
  have : IsNormalClosure ℚ E F := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  have : IsNormalClosure ℚ K G := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  have : Normal ℚ F := IsNormalClosure.normal (K := E)
  have : Normal ℚ G := IsNormalClosure.normal (K := K)
  let L := F ⊔ G
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : Normal ℚ L := normal_sup ℚ ℂ F G
  have : IsGalois ℚ L := IsGalois.mk
  let e : E →ₐ[ℚ] L := (inclusion (le_sup_left : F ≤ L)).comp
    ((normalClosure.algHomEquiv ℚ E ℂ).symm IsAlgClosed.lift)
  let j (σ : Emb K) : K →ₐ[ℚ] L := (inclusion (le_sup_right : G ≤ L)).comp
    ((normalClosure.algHomEquiv ℚ K ℂ).symm σ)
  apply he.nonempty_towerTest_of_galois i ho hU B a e.toRingHom j
  intro σ τ h
  apply (normalClosure.algHomEquiv ℚ K ℂ).symm.injective
  exact AlgHom.ext fun x => (inclusion (le_sup_right : G ≤ L)).injective (DFunLike.congr_fun h x)

/-- The tangent action has one eigenbasis over a finite extension, simultaneously
for all the return operators. -/
theorem GenericEtaleOn.exists_tangent_eigenbasis (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧ NumberField E ∧
      ∃ (C : Basis (Fin (finrank D (Y.TangentSpace Z))) E
          (Y.TangentSpace (Y.change (IsScalarTower.toAlgHom K D E) Z)))
        (χ : Fin (finrank D (Y.TangentSpace Z)) → Y.returnSubmonoid Z →* Eˣ),
        ∀ j, (Y.tangentVector _ (C j)).Nonzero ∧
          (Y.tangentVector _ (C j)).Eigen (IdealCharacter.ofSubmonoid (χ j)) := by
  apply eigenbasis_of_towerTests Z ho (he.tangentAction_isUnit hU)
  intro E hE a
  exact he.nonempty_towerTest i ho hU (finBasis D (Y.TangentSpace Z)) E a

#print axioms GenericEtaleOn.nonempty_towerTest
#print axioms GenericEtaleOn.exists_tangent_eigenbasis
end TorsionFields.Geometry.Model
