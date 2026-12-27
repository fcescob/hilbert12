import Research.Geometry.OpenIntegral
import Research.Geometry.TangentMatrix

/-! A common exceptional set of places for every number-field realization
of a fixed scheme point. Clear the denominators of the affine coordinates
in its residue field, before choosing a realization. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter ReturnComparison

private lemma mem_valuation_of_int_multiple {F D : Type} [Field F] [Field D]
    (i : F →+* D) (O : ValuationSubring D) {n : ℤ} (hu : IsUnit (n : O))
    {t : F} (ht : _root_.IsIntegral ℤ (n • t)) : i t ∈ O := by
  have hm := ht.map_of_comp_eq (algebraMap ℤ O) i (RingHom.ext_int ..)
  rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm] at hm
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  have hi := hm.of_mul_unit (r := r) (by rw [← map_intCast (algebraMap O D), ← map_mul, hr, map_one])
  obtain ⟨u, he⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← he]
  exact u.property

/-- A single integer works for all embeddings in all number fields. In the
absence of any such embedding the conclusion is vacuous. -/
private lemma exists_chart_denominator {A F : Type} [CommRing A] [Field F]
    [Algebra.FiniteType ℤ A] (s : A →+* F) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ {D : Type} [Field D] [NumberField D] (i : F →+* D)
      (O : ValuationSubring D), IsUnit (n : O) → ∀ a : A, i (s a) ∈ O := by
  classical
  by_cases h : Algebra.IsAlgebraic ℤ F
  · obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
    obtain ⟨n, hn, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (t.image s)
    refine ⟨n, hn, ?_⟩
    intro D _ _ i O hu a
    have ha : a ∈ Algebra.adjoin ℤ (t : Set A) := by rw [ht]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact mem_valuation_of_int_multiple i O hu (hi _ (Finset.mem_image_of_mem s ha))
    | algebraMap r =>
      change i (s (r : A)) ∈ O
      rw [map_intCast, map_intCast]
      exact intCast_mem O r
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  · refine ⟨1, one_ne_zero, ?_⟩
    intro D _ _ i
    have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have : Algebra.IsAlgebraic ℤ D := .trans ℤ ℚ D
    exact (h (.of_injective i.toIntAlgHom i.injective)).elim

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

private lemma finiteType_chart {B : CommRingCat.{0}} (j : Spec B ⟶ Y.X) [IsOpenImmersion j] :
    Algebra.FiniteType ℤ B := by
  let i := Spec.preimage (j ≫ Y.π)
  let := i.hom.toAlgebra
  have hi : i.hom.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := i)).mp
    rw [show Spec.map i = j ≫ Y.π from Spec.map_preimage _]
    infer_instance
  exact .trans (inferInstanceAs (Algebra.FiniteType ℤ (𝓞 K))) hi

/-- Outside a finite set downstairs, all points over `x` extend at every
prolongation, simultaneously over every number field. -/
theorem eventually_integralAt_tangentPoint (x : Y.X) :
    ∀ᶠ v : Place K in cofinite, ∀ {D : Type} [Field D] [NumberField D] [Algebra K D]
      (P : Y.Pt D), Y.tangentPoint P = x → ∀ w : Place D,
        w.asIdeal.LiesOver v.asIdeal → Y.IntegralAt P w := by
  let U := Y.X.affineOpenCover
  let j := U.f (U.idx x)
  have := Y.finiteType_chart j
  let F := IsLocalRing.ResidueField (Y.X.presheaf.stalk x)
  obtain ⟨s, hs⟩ := PlaceLocal.factor_chart (R := F) j (Y.X.fromSpecResidueField x) (by
    erw [Scheme.fromSpecResidueField_apply]
    exact U.covers x)
  change sp s ≫ j = Y.X.fromSpecResidueField x at hs
  obtain ⟨n, hn, hint⟩ := exists_chart_denominator s
  filter_upwards [PlaceLocal.eventually_avoid (n : 𝓞 K) (Int.cast_ne_zero.mpr hn)] with v hv
  intro D _ _ _ P hP w hw
  obtain ⟨i, hi⟩ : ∃ i : F →+* D,
      sp i ≫ Y.X.fromSpecResidueField x = P.val := by
    subst x
    exact ⟨(Scheme.descResidueField (Scheme.stalkClosedPointTo P.val)).hom,
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField D Y.X P.val⟩
  let O := w.valuationSubringAtPrime D
  have hnw : (n : 𝓞 D) ∉ w.asIdeal := by
    simpa only [map_intCast] using (Ideal.mem_of_liesOver w.asIdeal v.asIdeal (n : 𝓞 K)).not.mp hv
  have hu : IsUnit (n : O) := by
    rw [← map_intCast (algebraMap (𝓞 D) O)]
    exact IsLocalization.map_units O (⟨n, hnw⟩ : w.asIdeal.primeCompl)
  let t := (i.comp s).codRestrict O (hint i O hu)
  have he : (algebraMap O D).comp t = i.comp s := rfl
  apply integralAt_of_extension (sp t ≫ j)
  rw [← Category.assoc, ← sp_comp, he, sp_comp, Category.assoc, hs, hi]

#print axioms eventually_integralAt_tangentPoint
end TorsionFields.Geometry.Model
