import Research.Geometry.PointFiber
import Research.Geometry.FieldBounds
import Research.Geometry.DiagonalKernelLocal

/-! Local reciprocity on return loci. A single return on a proper model already
forces a finite orbit. Unit idèles supported at return places fix the point
field, even when their support is infinite. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 AlgebraicGeometry IntermediateField GlobalClassFieldTheory.Reciprocity
open scoped Classical IsMulCommutative NumberField

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- The arithmetic normalization takes the inverse of the finite Artin symbol;
this does not change its kernel. The inclusion into `KAb K` is the given one
inside `ℂ`. -/
theorem recK_fixes_iff_globalArtin_eq_one (E : IntermediateField K ℂ) [NumberField E]
    [IsAbelianGalois K E] (u : IdeleGroup K) :
    Fixes (recK K u) E ↔ globalArtinMonoidHom (L := E) u = 1 := by
  let j := inclusion (abelian_le_KAb E)
  let : Algebra E (KAb K) := j.toRingHom.toAlgebra
  let : IsScalarTower K E (KAb K) := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have he : AlgEquiv.restrictNormalHom E (recK K u) = (globalArtinMonoidHom (L := E) u)⁻¹ := by
    change AlgEquiv.restrictNormalHom E ((infiniteGlobalArtinMonoidHom K (KAb K) u)⁻¹) = _
    rw [map_inv, restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower]
  rw [← inv_eq_one, ← he]
  constructor
  · intro h
    refine AlgEquiv.ext fun x => j.injective ?_
    exact ((recK K u).restrictNormal_commutes E x).trans (h (j x) x.property)
  · intro h x hx
    let y : E := ⟨x, hx⟩
    exact ((recK K u).restrictNormal_commutes E y).symm.trans
      (congrArg (fun σ : Gal(E/K) => j (σ y)) h)

/-- Integral units away from the finite conductor contribute only trivial
local factors. There is no restriction on the number of such factors. -/
theorem recK_fixes_of_conductor_support {E : IntermediateField K ℂ} (hE : IsFiniteAbelian K E)
    {f : Modulus K} (hf : (cft K).IsConductor E f) {u : IdeleGroup K} (harch : u.1 = 1)
    (hu : u ∈ IdeleGroup.integralAtFinitePlaces) (hs : ∀ v : Place K, f.finite ≤ v.asIdeal → u.2 v = 1) :
    Fixes (recK K u) E := by
  let : FiniteDimensional K E := hE.1
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAbelianGalois K E := { toIsGalois := hE.2.1, is_comm.comm := hE.2.2 }
  rw [recK_fixes_iff_globalArtin_eq_one, globalArtinMonoidHom_apply]
  refine (congrArg₂ (· * ·) (Fintype.prod_eq_one _ fun v => ?_)
    (finprod_eq_one_of_forall_eq_one fun v => ?_)).trans (one_mul _)
  · rw [IdeleGroup.infiniteComponent_apply, harch]
    exact map_one (chosenInfinitePlaceArtinMonoidHom (L := E) v)
  · by_cases hv : f.finite ≤ v.asIdeal
    · rw [IdeleGroup.finiteComponent_apply, hs v hv, map_one]
    apply chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
    · exact (FiniteIdeleGroup.mem_integralSubgroup_iff u.2).mp hu v
    · exact (DivisionPoints.Ray.not_finite_le_iff_forall_isUnramifiedAt (cft K) E hE hf
        v.asIdeal v.isPrime v.ne_bot).mp hv _
        (finitePlaceExtensionCentre_liesOver v (chosenFinitePlaceExtension (L := E) v)).over.symm

namespace Model
variable (Y : Model K) [IsProper Y.π] {P : Y.Pt ℂ} {v : Place K} {u : IdeleGroup K}

/-- Every translate belongs to the same finite fixed locus. -/
theorem finiteOrbit_of_returns (hr : Y.Returns P v) : Y.FiniteOrbit P := by
  obtain ⟨n, hn, he⟩ := hr
  refine (Y.finite_return_points v hn).subset ?_
  rintro _ ⟨a, rfl⟩
  exact (Y.act_comm a _ P).trans (congrArg (Y.act a) he)

theorem periodic_of_returns (hr : Y.Returns P v) : Y.Periodic P :=
  Y.finiteOrbit_periodic (Y.defined_of_returns hr) (Y.finiteOrbit_of_returns hr)

/-- Unit idèles supported on any set of return places act trivially on the
point field. If the support is empty even the point need not be algebraic. -/
theorem recK_fixes_pointField_of_returns_on_support (harch : u.1 = 1)
    (hu : u ∈ IdeleGroup.integralAtFinitePlaces) (hr : ∀ v : Place K, u.2 v ≠ 1 → Y.Returns P v) :
    Fixes (recK K u) (Y.pointField P) := by
  by_cases ho : Y.FiniteOrbit P
  · have hd := Y.defined_of_finiteOrbit ho
    have ha := Y.finiteOrbit_abelian P hd ho
    have hE : IsFiniteAbelian K (Y.pointField P) :=
      ⟨(Y.defined_iff P).mp hd, ha.toIsGalois, fun _ _ => mul_comm' _ _⟩
    obtain ⟨f, hf, _⟩ := (cft K).existsUnique_signedConductor _ hE
    refine recK_fixes_of_conductor_support hE hf harch hu fun v hv => ?_
    by_contra hn
    exact Y.conductor_avoids_return hd ho hf (hr v hn) hv
  · have he : u = 1 := by
      refine Prod.ext harch (RestrictedProduct.ext _ _ fun v => ?_)
      by_contra hn
      exact ho (Y.finiteOrbit_of_returns (hr v hn))
    rw [he, map_one]
    exact fun _ _ => rfl

/-- The full local unit group acts trivially, not just some open subgroup. -/
theorem recK_fixes_pointField_of_return (hr : Y.Returns P v) {x : (v.adicCompletion K)ˣ}
    (hx : x ∈ (v.adicCompletionIntegers K).units) :
    Fixes (recK K (IdeleGroup.finitePlaceIdele v x)) (Y.pointField P) := by
  refine Y.recK_fixes_pointField_of_returns_on_support rfl ?_ ?_
  · apply (FiniteIdeleGroup.mem_integralSubgroup_iff _).mpr
    intro w
    change IdeleGroup.finiteComponent w (IdeleGroup.finitePlaceIdele v x) ∈ (w.adicCompletionIntegers K).units
    by_cases hw : w = v
    · rwa [hw, IdeleGroup.finitePlaceIdele_finiteComponent_same]
    · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x hw]
      exact Subgroup.one_mem _
  · intro w hw
    have he : w = v := by
      by_contra hn
      exact hw (IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x hn)
    rwa [he]

theorem recK_fixes_pointField_of_localOrder_zero (hr : Y.Returns P v) {x : (v.adicCompletion K)ˣ}
    (hx : (FiniteIdeleGroup.localOrder v x).toAdd = 0) :
    Fixes (recK K (IdeleGroup.finitePlaceIdele v x)) (Y.pointField P) :=
  Y.recK_fixes_pointField_of_return hr ((FiniteIdeleGroup.localOrder_eq_zero_iff v x).mp hx)

variable {ℓ : Place ℚ}

/-- One complete rational block. No row, splitting or good-prime condition
is imposed on the integral idèle. -/
theorem recK_fixes_pointField_of_single_block (harch : u.1 = 1)
    (hu : u ∈ IdeleGroup.integralAtFinitePlaces) (hs : ∀ w : Place ℚ, w ≠ ℓ → component K w u = 1)
    (hr : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = ℓ → Y.Returns P v) :
    Fixes (recK K u) (Y.pointField P) := by
  refine Y.recK_fixes_pointField_of_returns_on_support harch hu fun v hv => hr v ?_
  by_contra hn
  have he := component_block (finitePlaceBelow (K := ℚ) v) u ⟨v, rfl⟩
  rw [hs _ hn, Units.val_one, map_one] at he
  exact hv (Units.ext he.symm)

private lemma pointField_le_KAb_of_returns_above
    (hr : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = ℓ → Y.Returns P v) :
    Y.pointField P ≤ KAb K := by
  obtain ⟨v, hv⟩ := exists_place_above K ℓ
  have h := hr v (IsDedekindDomain.HeightOneSpectrum.ext hv.over.symm)
  exact (Y.fieldOf_le_iff _ _).mp Y.finiteField_le_KAb P
    (Y.defined_of_returns h) (Y.finiteOrbit_of_returns h)

/-- Simultaneous fixedness on the compositum of the point fields for the
whole return locus above `ℓ`. -/
theorem recK_fixes_return_field_of_single_block (harch : u.1 = 1)
    (hu : u ∈ IdeleGroup.integralAtFinitePlaces) (hs : ∀ w : Place ℚ, w ≠ ℓ → component K w u = 1) :
    Fixes (recK K u) (Y.fieldOf fun P => ∀ v : Place K,
      finitePlaceBelow (K := ℚ) v = ℓ → Y.Returns P v) := by
  rw [fixes_iff_le _ ((Y.fieldOf_le_iff _ _).mpr fun _ _ hr => Y.pointField_le_KAb_of_returns_above hr),
    Y.fieldOf_le_iff]
  intro P _ hr
  exact (fixes_iff_le _ (Y.pointField_le_KAb_of_returns_above hr)).mp
    (Y.recK_fixes_pointField_of_single_block harch hu hs hr)

/-- Any complex lift of this reciprocity element fixes the actual point. -/
theorem change_eq_of_single_block (harch : u.1 = 1) (hu : u ∈ IdeleGroup.integralAtFinitePlaces)
    (hs : ∀ w : Place ℚ, w ≠ ℓ → component K w u = 1)
    (hr : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = ℓ → Y.Returns P v)
    {σ : Gal(ℂ/K)} (hσ : σ.restrictNormal (KAb K) = recK K u) : Y.change σ.toAlgHom P = P := by
  have hf := Y.recK_fixes_pointField_of_single_block harch hu hs hr
  rw [← hσ] at hf
  refine (Y.change_eq_iff σ P).mpr fun x hx => ?_
  let y : KAb K := ⟨x, Y.pointField_le_KAb_of_returns_above hr hx⟩
  exact (σ.restrictNormal_apply (KAb K) y).symm.trans (congrArg Subtype.val (hf y hx))

end Model

#print axioms recK_fixes_iff_globalArtin_eq_one
#print axioms recK_fixes_of_conductor_support
#print axioms Model.finiteOrbit_of_returns
#print axioms Model.periodic_of_returns
#print axioms Model.recK_fixes_pointField_of_returns_on_support
#print axioms Model.recK_fixes_pointField_of_return
#print axioms Model.recK_fixes_pointField_of_localOrder_zero
#print axioms Model.recK_fixes_pointField_of_single_block
#print axioms Model.recK_fixes_return_field_of_single_block
#print axioms Model.change_eq_of_single_block
end TorsionFields.Geometry
