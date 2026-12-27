import Research.Geometry.Statement

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField GlobalClassFieldTheory.GlobalClassFields
open GlobalClassFieldTheory.Reciprocity RayClass
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

private theorem exists_embedding_KAb (E : Type) [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E] : Nonempty (E →ₐ[K] KAb K) := by
  let j : E →ₐ[K] ℂ := IsAlgClosed.lift
  let : IsAbelianGalois K j.fieldRange := IsAbelianGalois.of_algHom j.equivFieldRange.symm.toAlgHom
  let : FiniteDimensional K j.fieldRange :=
    Module.Finite.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
  exact ⟨(inclusion (abelian_le_KAb j.fieldRange)).comp j.equivFieldRange.toAlgHom⟩

/-- Fixing the invariants of an idelic subgroup implies agreement with that subgroup
on each finite abelian layer, with the representative allowed to vary with the layer. -/
theorem exists_recK_finite_agreement (D : Subgroup (IdeleGroup K)) (u : IdeleGroup K)
    (hu : recK K u ∈ (fixedField (D.map (recK K))).fixingSubgroup)
    (E : Type) [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    ∃ d ∈ D, globalArtinMonoidHom (L := E) (u / d) = 1 := by
  obtain ⟨j⟩ := exists_embedding_KAb (K := K) E
  let : Algebra E (KAb K) := j.toRingHom.toAlgebra
  let : IsScalarTower K E (KAb K) := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let r : Gal(KAb K/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hm : r (recK K u) ∈ ((D.map (recK K)).map r) := by
    rw [← fixingSubgroup_fixedField ((D.map (recK K)).map r), IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply (algebraMap E (KAb K)).injective
    rw [show r (recK K u) = (recK K u).restrictNormal E from rfl, AlgEquiv.restrictNormal_commutes]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mp hu
    rw [mem_fixedField_iff]
    intro σ hσ
    rw [← AlgEquiv.restrictNormal_commutes]
    exact congrArg (algebraMap E (KAb K))
      ((mem_fixedField_iff _ _).mp hx _ (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩))
  rw [Subgroup.map_map] at hm
  obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp hm
  refine ⟨d,hd,?_⟩
  have he' : r (recK K (u / d)) = 1 := by
    rw [map_div, map_div, div_eq_one]
    exact he.symm
  change r ((infiniteGlobalArtinMonoidHom K (KAb K) (u / d))⁻¹) = 1 at he'
  rw [map_inv, inv_eq_one, show r = AlgEquiv.restrictNormalHom E from rfl,
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower] at he'
  exact he'

/-- Principal ideles absorb the global ambiguity in each signed ray test. -/
theorem exists_recK_ray_agreement (D : Subgroup (IdeleGroup K))
    (hp : IdeleGroup.principalSubgroup K ≤ D) (u : IdeleGroup K)
    (hu : recK K u ∈ (fixedField (D.map (recK K))).fixingSubgroup) (m : Modulus K) :
    ∃ d ∈ D, u / d ∈ m.ideleCongruenceSubgroup := by
  obtain ⟨d,hd,h⟩ := exists_recK_finite_agreement D u hu (rayClassField K m)
  have hc : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (u / d) ∈ m.congruenceSubgroup := by
    rw [← rayClassField_ideleClassNorm_range_over_original,
      ← globalIdeleClassArtinMonoidHom_eq_one_iff, globalIdeleClassArtinMonoidHom_mk]
    exact h
  rw [Modulus.congruenceSubgroup, ← Subgroup.mem_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_assoc, sup_idem, Subgroup.mem_sup] at hc
  obtain ⟨a, ha, b, hb, he⟩ := hc
  exact ⟨d * b, D.mul_mem hd (hp hb), by rwa [← div_div, ← he, mul_div_cancel_right]⟩

/-- Closed subgroups containing both the principal ideles and all ideles supported
at infinity are detected exactly by the fixed field, without a completion of the test. -/
theorem recK_mem_fixingSubgroup_iff (D : Subgroup (IdeleGroup K))
    (hp : IdeleGroup.principalSubgroup K ≤ D)
    (hi : ∀ a : IdeleGroup K, a.2 = 1 → a ∈ D) (hc : IsClosed (D : Set (IdeleGroup K)))
    (u : IdeleGroup K) : recK K u ∈ (fixedField (D.map (recK K))).fixingSubgroup ↔ u ∈ D := by
  refine ⟨fun hu => ?_, fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
    (mem_fixedField_iff _ _).mp hx _ (Subgroup.mem_map.mpr ⟨u,h,rfl⟩)⟩
  by_contra hn
  let f : FiniteIdeleGroup K → IdeleGroup K := fun a => (u.1, u.2 / a)
  have hf : Continuous f := continuous_const.prodMk (continuous_const.div' continuous_id)
  obtain ⟨m,hm⟩ := exists_finiteCongruenceSubgroup_subset
    (hc.isOpen_compl.preimage hf) (by change f 1 ∉ D; simpa only [f,div_one,Prod.mk.eta] using hn)
  obtain ⟨d,hd,he⟩ := exists_recK_ray_agreement D hp u hu (Modulus.narrowOfFinite m)
  rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite] at he
  apply hm he.2
  change f (u / d).2 ∈ D
  rw [← div_mul_cancel (f (u / d).2) d, D.mul_mem_cancel_right hd]
  apply hi
  simp only [f, Prod.snd_div, div_div_cancel, div_self']

end TorsionFields.Geometry
