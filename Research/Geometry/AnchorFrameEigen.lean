import Research.Geometry.TowerEigenbasis
import Research.Geometry.FirstOrderBaseChange

/-! Simultaneous eigenvectors over one normal coefficient field, with the
complex embedding prescribed on the original field of definition. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory IntermediateField Module
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D}

/-- Extend a geometric eigenbasis and reindex its return characters by the
actual stabilizer upstairs. This also handles a stabilizer inherited from
an earlier field of definition. -/
private theorem extend_eigenbasis {J : Type} {S : Submonoid (Id K)}
    (hS : Y.returnSubmonoid P = S) (B : Basis J D (Y.TangentSpace P))
    (χ : J → S →* Dˣ)
    (hχ : ∀ k, (Y.tangentVector P (B k)).Eigen (IdealCharacter.ofSubmonoid (χ k)))
    {E : Type} [Field E] [Algebra K E] (u : D →ₐ[K] E) :
    ∃ χ' : J → Y.returnSubmonoid (Y.change u P) →* Eˣ, ∀ k,
      (Y.tangentVector (Y.change u P) (Y.tangentBasisChange P u B k)).Eigen
        (IdealCharacter.ofSubmonoid (χ' k)) := by
  have h : Y.returnSubmonoid (Y.change u P) ≤ S := (Y.returnSubmonoid_change P u).le.trans hS.le
  let χ' (k : J) := (Units.map u.toMonoidHom).comp ((χ k).comp (Submonoid.inclusion h))
  refine ⟨χ', fun k => ?_⟩
  rw [Y.tangentVector_tangentBasisChange]
  intro a ha
  have he := (Y.tangentVector P (B k)).extendMap_eigen u.toRingHom (hχ k) a (h ha)
  rw [IdealCharacter.ofSubmonoid_apply _ _ (h ha)] at he
  rw [IdealCharacter.ofSubmonoid_apply (χ' k) a ha]
  exact he

variable [Algebra K ℂ] [NumberField D]

/-- Take the two normal closures in `ℂ`. The algebra structure on their
compositum is induced by the chosen lift of `D`, not an arbitrary embedding of `K`. -/
private theorem exists_galois_with_labels (i : D →ₐ[K] ℂ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
      (u : D →ₐ[K] E) (t : E →ₐ[K] ℂ) (j : Emb K → K →ₐ[ℚ] E),
      t.comp u = i ∧ ∀ τ, (t.restrictScalars ℚ).comp (j τ) = τ := by
  let F := normalClosure ℚ D ℂ
  let G := normalClosure ℚ K ℂ
  have : IsNormalClosure ℚ D F := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  have : IsNormalClosure ℚ K G := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  have : Normal ℚ F := IsNormalClosure.normal (K := D)
  have : Normal ℚ G := IsNormalClosure.normal (K := K)
  let L := F ⊔ G
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : Normal ℚ L := normal_sup ℚ ℂ F G
  have : IsGalois ℚ L := IsGalois.mk
  let u₀ : D →ₐ[ℚ] L := (inclusion (le_sup_left : F ≤ L)).comp
    ((normalClosure.algHomEquiv ℚ D ℂ).symm (i.restrictScalars ℚ))
  have hu : L.val.comp u₀ = i.restrictScalars ℚ :=
    (normalClosure.algHomEquiv ℚ D ℂ).apply_symm_apply _
  let : Algebra K L := (u₀.toRingHom.comp (algebraMap K D)).toAlgebra
  let u : D →ₐ[K] L := { u₀.toRingHom with commutes' := fun _ => rfl }
  let t : L →ₐ[K] ℂ := { L.val.toRingHom with
    commutes' := fun x => (DFunLike.congr_fun hu (algebraMap K D x)).trans (i.commutes x) }
  let j (τ : Emb K) : K →ₐ[ℚ] L := (inclusion (le_sup_right : G ≤ L)).comp
    ((normalClosure.algHomEquiv ℚ K ℂ).symm τ)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, u, t, j,
    AlgHom.ext fun x => DFunLike.congr_fun hu x,
    fun τ => (normalClosure.algHomEquiv ℚ K ℂ).apply_symm_apply τ⟩

variable [IsProper Y.π] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]

/-- Enlarge the field that splits the tangent representation once more so
that all conjugates of the point's field and every base label are available.
The basis still counts each geometric eigenline with multiplicity. -/
theorem GenericEtaleOn.exists_galois_eigenbasis (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i P)) (hP : Y.tangentPoint P ∈ U) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
      (u : D →ₐ[K] E) (t : E →ₐ[K] ℂ) (j : Emb K → K →ₐ[ℚ] E),
      t.comp u = i ∧ (∀ τ, (t.restrictScalars ℚ).comp (j τ) = τ) ∧
      ∃ (B : Basis (Fin (finrank D (Y.TangentSpace P))) E (Y.TangentSpace (Y.change u P)))
        (χ : Fin (finrank D (Y.TangentSpace P)) → Y.returnSubmonoid (Y.change u P) →* Eˣ),
        ∀ k, (Y.tangentVector _ (B k)).Eigen (IdealCharacter.ofSubmonoid (χ k)) := by
  obtain ⟨L, hL, hN, B, χ, hχ⟩ := he.exists_tangent_eigenbasis i ho hP
  let d := IsScalarTower.toAlgHom K D L
  let : Algebra D ℂ := i.toRingHom.toAlgebra
  have : IsScalarTower K D ℂ := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let e : L →ₐ[D] ℂ := IsAlgClosed.lift
  obtain ⟨E, hE, hNE, hKE, hg, u, t, j, hu, hj⟩ := exists_galois_with_labels (e.restrictScalars K)
  refine ⟨E, hE, hNE, hKE, hg, u.comp d, t, j, ?_, hj, ?_⟩
  · rw [← AlgHom.comp_assoc, hu]
    exact AlgHom.ext fun x => e.commutes x
  · rw [Y.change_comp]
    exact ⟨Y.tangentBasisChange _ u B,
      extend_eigenbasis (Y.returnSubmonoid_change P d) B χ (fun k => (hχ k).2) u⟩

#print axioms GenericEtaleOn.exists_galois_eigenbasis
end TorsionFields.Geometry.Model
