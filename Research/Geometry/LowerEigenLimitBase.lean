import Research.Geometry.TangentDiskLimit
import Research.Geometry.TangentMatrixChange

/-! Actual valuation rings and sections for the lower-field argument. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open IsDedekindDomain.HeightOneSpectrum ReturnComparison

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D] [Algebra K D]
  {v : Place K}

namespace VerticalBranch
variable (w : Place D)
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D

abbrev completionEmbedding : D →ₐ[K] F := IsScalarTower.toAlgHom K D F

abbrev completionBase : Spec (.of O) ⟶ Base K :=
  sp ((algebraMap (𝓞 D) O).comp (algebraMap (𝓞 K) (𝓞 D)))

lemma completionBase_generic : sp (algebraMap O F) ≫ completionBase (K := K) w =
    genericMap K F := by
  rw [completionBase, ← sp_comp]
  rfl

omit [NumberField K] in
lemma completionBase_center (hw : w.asIdeal.LiesOver v.asIdeal) :
    completionBase w (closedPoint O) = ⟨v.asIdeal, inferInstance⟩ := by
  apply PrimeSpectrum.ext
  change (Ideal.under (𝓞 D) (maximalIdeal O)).under (𝓞 K) = v.asIdeal
  have hw' : Ideal.under (𝓞 D) (maximalIdeal O) = w.asIdeal := by
    ext x
    rw [Ideal.mem_under, mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
      valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem, not_not]
  rw [hw', ← hw.over]

lemma completionBase_card (hw : w.asIdeal.LiesOver v.asIdeal) :
    Nat.card (ResidueField O) = norm v ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  let e := GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField w
  exact (Nat.card_congr e.symm.toEquiv).trans
    (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm

end VerticalBranch

namespace Model
open VerticalBranch
variable (Y : Model K) (P : Y.Pt D) (w : Place D)
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D
local notation "g" => completionBase (K := K) w
local notation "Z" => Y.change (completionEmbedding w) P

/-- The extension is fixed by all returns of the generic point. -/
theorem exists_completion_section [IsProper Y.π] :
    ∃ z : Spec (.of O) ⟶ pullback Y.π g, z ≫ pullback.snd Y.π g = 𝟙 _ ∧
      sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = (Z).val ∧
      ∀ a, Y.act a Z = Z → z ≫ Y.baseEnd g a = z := by
  have hg : sp (algebraMap O F) ≫ g = sp (RingHom.id F) ≫ genericMap K F := by
    rw [completionBase_generic, sp, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  obtain ⟨z, hz, hp, hr⟩ := Y.exists_return_section Z _ hg
  rw [show sp (RingHom.id F) = 𝟙 _ from Spec.map_id _, Category.id_comp] at hp
  exact ⟨z, hz, hp, hr⟩

/-- Increase the return period by the residue degree. When `w` lies over `v`,
this arranges the required Frobenius congruence on the residue field. -/
theorem exists_completion_return (hret : Y.Returns P v) :
    ∃ r : ℕ, 0 < r ∧ w.asIdeal.inertiaDeg (𝓞 K) ∣ r ∧ Y.act (primeId v ^ r) Z = Z := by
  obtain ⟨n, hn, h⟩ := (Y.returns_change (completionEmbedding w) P v).mpr hret
  let d := w.asIdeal.inertiaDeg (𝓞 K)
  have hd : 0 < d := Ideal.inertiaDeg_pos _ _
  refine ⟨n * d, mul_pos hn hd, dvd_mul_left _ _, ?_⟩
  rw [pow_mul]
  exact (Y.returnSubmonoid Z).pow_mem (show primeId v ^ n ∈ Y.returnSubmonoid Z from h) d

end Model

#print axioms VerticalBranch.completionBase_generic
#print axioms VerticalBranch.completionBase_center
#print axioms VerticalBranch.completionBase_card
#print axioms Model.exists_completion_section
#print axioms Model.exists_completion_return
end TorsionFields.Geometry
