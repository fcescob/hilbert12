import Research.Geometry.WeiBase
import Research.Geometry.LocalAction

/-! Rational reciprocity and the cyclotomic compositum in the fixed ambient field. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open IntermediateField RayClass GlobalClassFieldTheory.Reciprocity
open GlobalClassFieldTheory.GlobalClassFields
open scoped Classical IsMulCommutative

attribute [local instance] cyclotomicRat cyclotomicRatAbelian

/-- The signed moduli coming from positive integers are cofinal over `ℚ`. -/
private lemma rationalModulus_cofinal (m : Modulus ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ m ≤ rationalModulus n := by
  let n := ∏ v ∈ m.finitePart.support, Rat.HeightOneSpectrum.natGenerator v ^ m.finitePart v
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
    pow_ne_zero _ (Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero
  refine ⟨n, hn, fun v => ?_, fun _ _ => Finset.mem_univ _⟩
  rw [rationalModulus_finitePart_apply]
  by_cases hv : v ∈ m.finitePart.support
  · exact ((Rat.HeightOneSpectrum.prime_natGenerator v).pow_dvd_iff_le_factorization hn).mp
      (Finset.dvd_prod_of_mem _ hv)
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Nat.zero_le _

/-- Fixing the actual complex roots of unity kills the Artin action at each
abstract cyclotomic level, irrespective of the choice of embedding. -/
private lemma artin_cyclotomic_eq_one {u : IdeleGroup ℚ}
    (hu : Fixes (recK ℚ u) (fullCyclotomic ℚ)) (n : ℕ) [NeZero n] :
    globalArtinMonoidHom (L := CyclotomicField n ℚ) u = 1 := by
  obtain ⟨j, _⟩ := cyclotomic_layer ℚ n
  let : Algebra (CyclotomicField n ℚ) (KAb ℚ) := j.toRingHom.toAlgebra
  let : IsScalarTower ℚ (CyclotomicField n ℚ) (KAb ℚ) := IsScalarTower.of_algHom j
  let C := CyclotomicField n ℚ
  have hr : AlgEquiv.restrictNormalHom C (recK ℚ u) = (globalArtinMonoidHom (L := C) u)⁻¹ := by
    change AlgEquiv.restrictNormalHom C ((infiniteGlobalArtinMonoidHom ℚ (KAb ℚ) u)⁻¹) = _
    rw [map_inv, restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower]
  rw [← inv_eq_one, ← hr]
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {n} ℚ C
  intro k hk _
  change k = n at hk
  subst k
  let z := IsCyclotomicExtension.zeta n ℚ C
  have hz : IsPrimitiveRoot z n := IsCyclotomicExtension.zeta_spec n ℚ C
  have ht : IsOfFinOrder ((j z : KAb ℚ) : ℂ) :=
    (hz.map_of_injective ((KAb ℚ).val.comp j).injective).isOfFinOrder (NeZero.ne n)
  have hf := hu (j z) (subset_adjoin ℚ _ ht)
  refine ⟨z, hz, j.injective ?_⟩
  exact ((recK ℚ u).restrictNormal_commutes C z).trans hf

/-- Kronecker–Weber inside `ℂ`: the kernel on roots of unity lies in the
Artin kernel of every finite abelian extension of the rationals. -/
theorem KAb_rat_eq_fullCyclotomic : KAb ℚ = fullCyclotomic ℚ := by
  refine le_antisymm ((le_iff_recK_fixes le_rfl (fullCyclotomic_le_KAb ℚ)).mpr ?_)
    (fullCyclotomic_le_KAb ℚ)
  intro u hu x hx
  obtain ⟨E, _, _, hE⟩ := mem_KAb.mp hx
  let : NumberField E := NumberField.of_module_finite ℚ E
  suffices Fixes (recK ℚ u) E from this x hE
  rw [recK_fixes_iff_globalArtin_eq_one, ← globalIdeleClassArtinMonoidHom_mk,
    globalIdeleClassArtinMonoidHom_eq_one_iff]
  let H := ideleClassNormConductorialSubgroup (K := ℚ) (L := E)
  obtain ⟨n, hn, hle⟩ := rationalModulus_cofinal H.fullConductor
  let : NeZero n := ⟨hn⟩
  apply H.fullConductor_isDefiningModulus
  apply Modulus.congruenceSubgroup_antitone hle
  rw [← rationalCyclotomicField_ideleClassNorm_range_eq_rationalCongruenceSubgroup n hn,
    ← globalIdeleClassArtinMonoidHom_eq_one_iff, globalIdeleClassArtinMonoidHom_mk]
  exact artin_cyclotomic_eq_one hu n

/-- Base change of the rational maximal abelian extension adjoins exactly
all roots of unity, with no number-field hypothesis on the new base. -/
theorem fullCyclotomic_eq_adjoin_KAb_rat (K : Type) [Field K] [Algebra K ℂ] :
    fullCyclotomic K = adjoin K (KAb ℚ : Set ℂ) := by
  let : CharZero K := (algebraMap K ℂ).charZero
  rw [KAb_rat_eq_fullCyclotomic, fullCyclotomic, fullCyclotomic, adjoin_adjoin_right]

#print axioms KAb_rat_eq_fullCyclotomic
#print axioms fullCyclotomic_eq_adjoin_KAb_rat
end TorsionFields.Geometry.Wei
