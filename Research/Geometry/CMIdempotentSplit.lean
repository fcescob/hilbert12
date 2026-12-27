import Lib.General.Geometry.GeometricPoints
import New.Derivatives.Vacuum.PhysicalExponentialUniformisation

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry CommRingCat New

namespace TorsionFields.Geometry.CMModel

/- Adapted from AxiomMath/erh-totally-real, `New/Derivatives/Vacuum/ClosedSubgroupOfPoints.lean`
and `BottomCMModelConstruction.lean`. We use the preimage lattice for an arbitrary split
period space and compute the dimension from a smooth chart at the identity. -/
private theorem parallelogram_pull {S : Scheme} {A B : Over S} [AddObj A] [AddObj B]
    {c : Pic A.left} (hc : c.ParallelogramLaw) (i : B ⟶ A) [IsAdditive i] :
    (Pic.pull i.left c).ParallelogramLaw := by
  intro T x y
  have key (z : T ⟶ B) : (Pic.pull i.left c).atPoint z = c.atPoint (z ≫ i) :=
    (Pic.pull_comp (q := z.left) (p := i.left) c).symm
  simp only [key, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
  exact hc (x ≫ i) (y ≫ i)

private theorem exists_smooth_dimension (B : Over (Spec (of ℂ))) [IsAbelianScheme B] :
    ∃ d, SmoothOfRelativeDimension d B.hom := by
  let x := (0 : ComplexPoint B).left (default : Spec (of ℂ))
  obtain ⟨U, hU, V, hV, hx, hVU, h⟩ := Smooth.exists_isStandardSmooth B.hom x
  obtain ⟨d, hd⟩ := exists_isStandardSmoothOfRelativeDimension h
  obtain ⟨y, -⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
  exact ⟨d, AddObj.property_of_isOpenImmersion B.hom (inferInstance : AddObj B) hV.fromSpec
    ⟨y⟩ (smoothOfRelativeDimension_fromSpec_comp hU hV hVU hd)⟩

/-- A splitting of the period space inducing a closed algebraic retract gives the
uniformisation of the retract, with the original exponential followed by the projection. -/
theorem uniformisation_of_split_periods {V W I : Type} [FinComplexSpace V] [FinComplexSpace W]
    [Finite I] {A B : Over (Spec (of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B]
    (u : Uniformisation A W) {N : LineBundle A.left I} (hN : N.IsProjEmbedding A.hom)
    (hpar : N.picClass.ParallelogramLaw) (j : V →L[ℂ] W) (r : W →L[ℂ] V)
    (hrj : Function.LeftInverse r j) (i : B ⟶ A) (ρ : A ⟶ B)
    [IsClosedImmersion i.left] [IsAdditive i] [IsAdditive ρ] (hiρ : i ≫ ρ = 𝟙 B)
    (hr : ∀ w, u.expMap w ≫ ρ ≫ i = u.expMap (j (r w))) :
    (N.pull i.left).IsProjEmbedding B.hom ∧ (N.pull i.left).picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℂ V) B.hom ∧
      ∃ v : Uniformisation B V, (∀ z, v.expMap z = u.expMap (j z) ≫ ρ) ∧
        ∀ z, z ∈ v.lattice ↔ j z ∈ u.lattice := by
  let e : V →+ ComplexPoint B := AddMonoidHom.mk' (fun z ↦ u.expMap (j z) ≫ ρ) fun x y ↦ by
    rw [map_add, map_add, add_comp]
  have he (z : V) : e z ≫ i = u.expMap (j z) := by
    change (u.expMap (j z) ≫ ρ) ≫ i = _
    rw [Category.assoc, hr, hrj z]
  have hs : Function.Surjective e := by
    intro b
    obtain ⟨w, hw⟩ := u.surjective (b ≫ i)
    refine ⟨r w, ?_⟩
    change u.expMap (j (r w)) ≫ ρ = b
    rw [← hr, hw]
    simp [hiρ]
  let L := ZLattice.comap ℂ u.lattice j.toLinearMap
  have : DiscreteTopology L := ZLattice.comap_discreteTopology ℂ u.lattice j.continuous hrj.injective
  have hk (z : V) : e z = 0 ↔ z ∈ L := by
    change e z = 0 ↔ j z ∈ u.lattice
    rw [u.eq_zero_iff, ← he]
    exact ⟨fun h ↦ by rw [h, AddMonObj.zero_comp], fun h ↦ by
      simpa [hiρ] using congrArg (· ≫ ρ) h⟩
  have hol : HolomorphicAt (atGeneric e) 0 :=
    HasGermAt.comp_hom ((u.holomorphicAt (j 0)).comp (j.analyticAt 0)) ρ.left
  have hM : (N.pull i.left).IsProjEmbedding B.hom := by simpa using hN.comp i.left
  obtain ⟨d, hd⟩ := exists_smooth_dimension B
  obtain ⟨v⟩ := hM.nonempty_uniformisation hd
  obtain ⟨v', hv', hL⟩ := v.exists_with_exponential e hol hs L hk
  refine ⟨hM, parallelogram_pull hpar i, ?_, v', fun z ↦ ?_, fun z ↦ ?_⟩
  · rwa [v'.finrank_eq_relativeDimension hd]
  · rw [hv']; rfl
  · rw [hL]; rfl

#print axioms uniformisation_of_split_periods

end TorsionFields.Geometry.CMModel
