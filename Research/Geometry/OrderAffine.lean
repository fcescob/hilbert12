import Research.Geometry.IdealAction
import Research.ProperRealization
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IntermediateField

variable {K : Type} [Field K] [NumberField K]

namespace OrderAffine

abbrev structureMap (K R : Type) [Field K] [NumberField K] [CommRing R] [Algebra (𝓞 K) R] :
    Spec (CommRingCat.of R) ⟶ Base K := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) R))

variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]

/-- The order congruence implies Frobenius on the whole fiber, including
its points with values in nonreduced algebras. -/
theorem frobeniusAt (v : Place K) (f : R →ₐ[𝓞 K] R)
    (hf : ∀ x, f x - x ^ norm v ∈ v.asIdeal.map (algebraMap (𝓞 K) R)) :
    FrobeniusAt (structureMap K R) (Spec.map (CommRingCat.ofHom f.toRingHom)) v := by
  intro A _ i hi F hF P hP
  obtain ⟨p, rfl⟩ := Spec.map_surjective P
  rw [structureMap, ← Spec.map_comp] at hP
  have he : p.hom.comp (algebraMap (𝓞 K) R) = i :=
    CommRingCat.hom_ext_iff.mp (Spec.map_injective hP)
  have hk : v.asIdeal.map (algebraMap (𝓞 K) R) ≤ RingHom.ker p.hom := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, he]
    exact hi
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change p.hom (f x) = F (p.hom x)
  have hx := RingHom.mem_ker.mp (hk (hf x))
  rwa [map_sub, map_pow, sub_eq_zero, ← hF] at hx

variable (f : Place K → (R →ₐ[𝓞 K] R)) (hc : ∀ v w, Function.Commute (f v) (f w))
    (hf : ∀ v x, f v x - x ^ norm v ∈ v.asIdeal.map (algebraMap (𝓞 K) R))

include hc in
private theorem action :
    ∃ ψ : Id K → (Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)),
      (∀ v, ψ (primeId v) = Spec.map (CommRingCat.ofHom (f v).toRingHom)) ∧
      ψ 1 = 𝟙 _ ∧ (∀ a b, ψ (a * b) = ψ a ≫ ψ b) ∧
      ∀ a, ψ a ≫ structureMap K R = structureMap K R := by
  apply exists_idealAction_over (fun v ↦ Spec.map (CommRingCat.ofHom (f v).toRingHom))
  · intro v w
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ hc v w x))
  · intro v
    rw [structureMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ (f v).commutes x))

variable [Module.Finite (𝓞 K) R] [Module.Flat (𝓞 K) R]

/-- The affine integral model attached to a finite flat algebra with commuting lifts. -/
def model : Model K := by
  have : IsFinite (structureMap K R) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  exact {
    X := Spec (CommRingCat.of R)
    π := structureMap K R
    flat := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    ψ := (action f hc).choose
    over := (action f hc).choose_spec.2.2.2
    one := (action f hc).choose_spec.2.1
    mul := (action f hc).choose_spec.2.2.1
    frobenius := fun v ↦ by
      rw [(action f hc).choose_spec.1]
      exact frobeniusAt v (f v) (hf v) }

lemma model_prime (v : Place K) :
    (model f hc hf).ψ (primeId v) = Spec.map (CommRingCat.ofHom (f v).toRingHom) :=
  (action f hc).choose_spec.1 v

lemma model_finite : IsFinite (model f hc hf).π :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (𝓞 K) R))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)

variable {E : Type} [Field E] [Algebra K E]

/-- Algebra maps give precisely the points of the generic fiber. -/
def point (x : R →ₐ[𝓞 K] E) : (model f hc hf).Pt E :=
  ⟨Spec.map (CommRingCat.ofHom x.toRingHom), by
    change Spec.map _ ≫ structureMap K R = genericMap K E
    rw [structureMap, genericMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun k ↦ x.commutes k))⟩

lemma point_surjective : Function.Surjective (point f hc hf (E := E)) := by
  rintro ⟨P, hP⟩
  change Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of R) at P
  obtain ⟨p, rfl⟩ := Spec.map_surjective P
  change Spec.map p ≫ structureMap K R = genericMap K E at hP
  rw [structureMap, genericMap, ← Spec.map_comp] at hP
  have he := CommRingCat.hom_ext_iff.mp (Spec.map_injective hP)
  exact ⟨{ p.hom with commutes' := fun k ↦ RingHom.congr_fun he k }, rfl⟩

/-- A rational point ensures the discrete generic fiber is nonempty. -/
lemma dim_eq_zero (x : R →ₐ[𝓞 K] K) : (model f hc hf).dim = 0 := by
  let Y := model f hc hf
  have : IsFinite Y.π := model_finite f hc hf
  have : IsLocallyArtinian Y.genericFiber :=
    .of_locallyQuasiFinite (pullback.snd Y.π (genericMap K K))
  let P := point f hc hf x
  let q : Spec (CommRingCat.of K) ⟶ Y.genericFiber :=
    pullback.lift P.val (𝟙 _) (by rw [P.property, Category.id_comp])
  obtain ⟨t⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  have : Nonempty (TopologicalSpace.IrreducibleCloseds Y.genericFiber) :=
    ⟨⟨{q t}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) Order.krullDim_nonneg

variable [Algebra K ℂ]

/-- All local evaluations descend along a field of definition, not just
values of global sections. -/
private lemma pointField_change_le (Z : Model K) (H : IntermediateField K ℂ) (Q : Z.Pt H) :
    Z.pointField (Z.change H.val Q) ≤ H := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨U, h, s, rfl⟩
  let i := CommRingCat.ofHom H.val.toRingHom
  have hQ : ⊤ ≤ Q.val ⁻¹ᵁ U := by
    intro x _
    obtain ⟨y, rfl⟩ := (Spec.map i).surjective x
    exact h (show y ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)
  have e := (Spec.map i).appLE_comp_appLE Q.val U ⊤ ⊤ hQ (by simp)
  have et : (Spec.map i).appLE ⊤ ⊤ (by simp) = (Spec.map i).appTop :=
    (Spec.map i).appLE_eq_app
  rw [et] at e
  change (((Spec.map i ≫ Q.val).appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom).hom s) ∈ H
  rw [← e, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact ((Scheme.ΓSpecIso (CommRingCat.of H)).hom.hom ((Q.val.appLE U ⊤ hQ).hom s)).property

lemma mem_coords (x : R →ₐ[𝓞 K] ℂ) (r : R) :
    x r ∈ (model f hc hf).coords (point f hc hf x) := by
  refine ⟨⊤, by simp, (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r, ?_⟩
  let i := CommRingCat.ofHom x.toRingHom
  have et : (Spec.map i).appLE ⊤ ⊤ (by simp) = (Spec.map i).appTop :=
    (Spec.map i).appLE_eq_app
  change (((Scheme.ΓSpecIso _).inv ≫ (Spec.map i).appLE ⊤ ⊤ (by simp) ≫
    (Scheme.ΓSpecIso _).hom).hom r) = x r
  rw [et, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- For a finite flat order whose geometric values generate `H`, every
geometric point descends to `H`, and the finite-orbit field is exactly `H`. -/
theorem finiteField_eq (H : IntermediateField K ℂ) [FiniteDimensional K H]
    (he : adjoin K {z : ℂ | ∃ x : R →ₐ[𝓞 K] ℂ, z ∈ Set.range x} = H) :
    (model f hc hf).finiteField = H := by
  let Y := model f hc hf
  have desc (x : R →ₐ[𝓞 K] ℂ) : ∃ Q : Y.Pt H, Y.change H.val Q = point f hc hf x := by
    have hx (r : R) : x r ∈ H := he.le (subset_adjoin K _ ⟨x, r, rfl⟩)
    let y : R →ₐ[𝓞 K] H :=
      { x.toRingHom.codRestrict H hx with commutes' := fun k ↦ Subtype.ext (x.commutes k) }
    refine ⟨point f hc hf y, Subtype.ext ?_⟩
    change Spec.map (CommRingCat.ofHom H.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom y.toRingHom) = Spec.map (CommRingCat.ofHom x.toRingHom)
    rw [← Spec.map_comp]
    rfl
  apply le_antisymm
  · apply (Y.fieldOf_le_iff Y.FiniteOrbit H).mpr
    intro P _ _
    obtain ⟨x, rfl⟩ := point_surjective f hc hf P
    obtain ⟨Q, hQ⟩ := desc x
    rw [← hQ]
    exact pointField_change_le _ H Q
  · have : Finite (Y.Pt ℂ) := Finite.of_surjective _ (point_surjective f hc hf)
    refine he.ge.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨x, r, rfl⟩
    have hD : Y.Defined (point f hc hf x) := ⟨H, inferInstance, desc x⟩
    have hF : Y.FiniteOrbit (point f hc hf x) := Set.toFinite _
    exact (Y.fieldOf_le_iff Y.FiniteOrbit Y.finiteField).mp le_rfl _ hD hF
      (subset_adjoin K _ (mem_coords f hc hf x r))

end OrderAffine

open Rigidity.ProperRealization

/-- Every finite abelian subextension of `ℂ/K` occurs on a proper
zero-dimensional model, with the lifts defined also at the ramified primes. -/
theorem exists_orderModel [Algebra K ℂ] (H : IntermediateField K ℂ)
    [FiniteDimensional K H] [IsAbelianGalois K H] :
    ∃ Y : Model K, IsProper Y.π ∧ Y.dim = 0 ∧ Y.finiteField = H := by
  let : NumberField H := NumberField.of_module_finite K H
  obtain ⟨hfin, hflat, _, f, hc, hf, _⟩ := realization.{0, 0, 0} K H
  have := OrderAffine.model_finite f hc hf
  refine ⟨OrderAffine.model f hc hf, inferInstance, OrderAffine.dim_eq_zero f hc hf ?_,
    OrderAffine.finiteField_eq f hc hf H ?_⟩
  · exact (Algebra.ofId (𝓞 K) K).comp (augmentation _)
  · exact (pointField_eq K H ℂ).trans H.fieldRange_val

#print axioms exists_orderModel
end TorsionFields.Geometry
