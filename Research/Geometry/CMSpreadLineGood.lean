import Research.Geometry.CMGoodModel
import Research.Geometry.CMSpreadLine

/-! Projective parallelogram lines for a marked complex CM model after finite extension. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New New.ModelDescent NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 1500000

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]

/-- A closed point on the generic fibre of the coefficient ring gives a specialization
into a finite extension, compatible with the original map on integers. -/
private theorem line_coefficients_specialization {C : Type} [Field C] [Algebra L C]
    [Algebra (𝓞 L) C] [IsScalarTower (𝓞 L) L C]
    (S : Subalgebra (𝓞 L) C) [Algebra.FiniteType (𝓞 L) S] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra L K) (_ : FiniteDimensional L K)
      (φ : S →+* K), φ.comp (algebraMap (𝓞 L) S) = (algebraMap L K).comp (algebraMap (𝓞 L) L) := by
  obtain ⟨s, hs⟩ := (Subalgebra.fg_iff_finiteType S).mpr inferInstance
  let R := Algebra.adjoin L (s : Set C)
  have : Algebra.FiniteType L R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have le : S ≤ R.restrictScalars (𝓞 L) := by
    rw [← hs]
    exact Algebra.adjoin_le fun _ hx => Algebra.subset_adjoin hx
  let u : S →+* R := (Subalgebra.inclusion le).toRingHom
  have hu : u.comp (algebraMap (𝓞 L) S) = (algebraMap L R).comp (algebraMap (𝓞 L) L) :=
    RingHom.ext fun x => Subtype.ext (IsScalarTower.algebraMap_apply (𝓞 L) L C x)
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ L m
  refine ⟨R ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing L (R ⧸ m),
    q.toRingHom.comp u, ?_⟩
  rw [RingHom.comp_assoc, hu]
  exact RingHom.ext fun x => q.commutes (algebraMap (𝓞 L) L x)

variable {E : Type} [Field E] [CMType E] {η : L →+* ℂ} {τ : F →+* ℂ}

/-- The projective parallelogram line is defined already over the field of the model. -/
def GoodModel.HasGenericLine (G : GoodModel E L η) : Prop :=
  let X := (Over.pullback (specMap (algebraMap (𝓞 L) L))).obj G.A
  ∃ M : LineBundle X.left G.ι, M.IsProjEmbedding X.hom ∧ M.picClass.ParallelogramLaw

private theorem GoodModel.hasGenericLine_of_map (G : GoodModel E L η)
    (j : L →+* F) (e : τ.comp j = η) {D : Type} [CommRing D] {f : 𝓞 L →+* D}
    {σ : D →+* F} (hσ : σ.comp f = j.comp (algebraMap (𝓞 L) L))
    {Y : Over (Spec (.of D))} [AddObj Y] [ModuleObj (𝓞 E) Y]
    {q : (Over.map (specMap f)).obj Y ⟶ G.A} (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    (N : LineBundle Y.left G.ι) (emb : N.IsProjEmbedding Y.hom) (par : N.picClass.ParallelogramLaw) :
    (G.extend j e).HasGenericLine := by
  have h := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := (G.extend j e).A)
    (specMap (algebraMap (𝓞 F) F))
  have k := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := G.A)
    (specMap (RingOfIntegers.mapRingHom j))
  have comm : (algebraMap (𝓞 F) F).comp (RingOfIntegers.mapRingHom j) =
      j.comp (algebraMap (𝓞 L) L) := rfl
  obtain ⟨_, hr, _⟩ := compose_linear_base_changes (spMap_comp_eq comm) h k
  exact projective_parallelogram_of_factorization (spMap_comp_eq hσ) hq N emb par hr

/-- A generic line defined over a smaller number field suffices on every extension. -/
theorem GoodModel.HasGenericLine.extend {G : GoodModel E L η} (h : G.HasGenericLine)
    (j : L →+* F) (e : τ.comp j = η) : (G.extend j e).HasGenericLine := by
  obtain ⟨M, emb, par⟩ := h
  exact G.hasGenericLine_of_map j e (σ := j) rfl (Variety.isGroupBaseChange_counit
    (O := 𝓞 E) (A := G.A) (specMap (algebraMap (𝓞 L) L))) M emb par

/-- Starting with only the complex embedding in `GoodModel`, specialize its finite
coefficients on the prescribed group. The resulting generic line need not be the
original complex line, while the marked complex group and its action are unchanged. -/
theorem GoodModel.exists_generic_line_extension (G : GoodModel E L η) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : L →+* K) (σ : K →+* ℂ)
      (e : σ.comp j = η), (G.extend j e).HasGenericLine := by
  let _ : Algebra L ℂ := η.toAlgebra
  let _ : Algebra (𝓞 L) ℂ := (η.comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨S, _, _, _, _, _, _, N, _, hq, _, he, _, hp⟩ :=
    exists_marked_parallelogram_spread G.A G.X G.cartesian G.N G.emb G.par
  obtain ⟨K, _, _, _, φ, hφ⟩ := line_coefficients_specialization S
  let _ := NumberField.of_module_finite L K
  let σ : K →ₐ[L] ℂ := IsAlgClosed.lift
  have e : σ.toRingHom.comp (algebraMap L K) = η := σ.comp_algebraMap
  exact ⟨K, inferInstance, inferInstance, algebraMap L K, σ.toRingHom, e,
    G.hasGenericLine_of_map (algebraMap L K) e hφ hq N he hp⟩

/-- The exceptional set is supported on the prime divisors of one nonzero integer.
At every other place the line exists over the residue field itself. -/
theorem GoodModel.HasGenericLine.exists_residue_line {G : GoodModel E L η} (h : G.HasGenericLine) :
    ∃ (d : 𝓞 L) (hd : d ≠ 0), ∀ v : HeightOneSpectrum (𝓞 L), v ∉ lineExceptional d hd →
      let B := (Over.pullback (specMap (Ideal.Quotient.mk v.asIdeal))).obj G.A
      ∃ N : LineBundle B.left G.ι, N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw := by
  obtain ⟨M, emb, par⟩ := h
  obtain ⟨d, hd, hs⟩ := exists_residue_projective_parallelogram G.A _
    (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := G.A) (specMap (algebraMap (𝓞 L) L))) M emb par
  refine ⟨d, hd, fun v hv => ?_⟩
  obtain ⟨N, he, hp, _⟩ := hs v hv
  exact ⟨N, he, hp⟩

#print axioms GoodModel.exists_generic_line_extension
#print axioms GoodModel.HasGenericLine.extend
#print axioms GoodModel.HasGenericLine.exists_residue_line
end TorsionFields.Geometry.CMModel
