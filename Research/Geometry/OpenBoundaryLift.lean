import Research.Geometry.OpenBoundary
import Research.Geometry.OpenIntegral
import Research.Geometry.TangentMatrix

/-! Lift integrality backwards through an operator away from a denominator
on the target chart. The source point need only be in its chart generically. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing ReturnComparison

private lemma mem_valuation_of_integral_multiple {A B D : Type} [CommRing A] [CommRing B]
    [Field D] [Algebra A B] (O : ValuationSubring D) (s : A →+* O) (t : B →+* D)
    (he : (algebraMap O D).comp s = t.comp (algebraMap A B)) {h : A} (hu : IsUnit (s h))
    (hint : ∀ b : B, ∃ n : ℕ, _root_.IsIntegral A (algebraMap A B h ^ n * b)) :
    ∀ b : B, t b ∈ O := by
  intro b
  obtain ⟨n, hn⟩ := hint b
  have hm := hn.map_of_comp_eq s t he
  have hh : t (algebraMap A B h) = algebraMap O D (s h) := (RingHom.congr_fun he h).symm
  rw [map_mul, map_pow, hh, ← map_pow, mul_comm] at hm
  obtain ⟨r, hr⟩ := (hu.pow n).exists_left_inv
  have hi := hm.of_mul_unit (r := r) (by rw [← map_mul, hr, map_one])
  obtain ⟨u, hu'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← hu']
  exact u.property

private lemma isUnit_of_mem_basicOpen {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] [IsLocalRing R] (s : Γ(X,U) →+* R) {h : Γ(X,U)}
    (hr : (sp s ≫ hU.fromSpec) (closedPoint R) ∈ X.basicOpen h) : IsUnit (s h) := by
  change sp s (closedPoint R) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen h at hr
  rw [hU.fromSpec_preimage_basicOpen] at hr
  exact notMem_maximalIdeal.mp hr

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D] [Algebra K D]

/-- If the image extends at `w` and its reduction avoids the denominator,
every source coordinate takes values in the valuation ring. -/
theorem integralAt_of_act {Y : Model K} {U₁ U₂ : Y.X.Opens} {a : Id K}
    (ha₁ : IsAffineOpen U₁) (ha₂ : IsAffineOpen U₂) (e : U₁ ≤ Y.ψ a ⁻¹ᵁ U₂)
    {h : Γ(Y.X,U₂)}
    (hint : let f := ((Y.ψ a).appLE U₂ U₁ e).hom
            letI := f.toAlgebra
            ∀ t : Γ(Y.X,U₁), ∃ n : ℕ, _root_.IsIntegral Γ(Y.X,U₂) (f h ^ n * t))
    {P : Y.Pt D} {w : Place D} (hP : Y.tangentPoint P ∈ U₁)
    (Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X)
    (hZ : sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = (Y.act a P).val)
    (hr : Z (closedPoint (w.valuationSubringAtPrime D)) ∈ Y.X.basicOpen h) :
    Y.IntegralAt P w := by
  let O := w.valuationSubringAtPrime D
  obtain ⟨t, ht⟩ := PlaceLocal.factor_chart ha₁.fromSpec P.val
    (by rw [ha₁.range_fromSpec]; exact hP)
  obtain ⟨s, hs⟩ := PlaceLocal.factor_chart ha₂.fromSpec Z
    (by rw [ha₂.range_fromSpec]; exact Y.X.basicOpen_le h hr)
  change sp t ≫ ha₁.fromSpec = P.val at ht
  change sp s ≫ ha₂.fromSpec = Z at hs
  have hu : IsUnit (s h) := isUnit_of_mem_basicOpen ha₂ s (by rw [hs]; exact hr)
  let f := ((Y.ψ a).appLE U₂ U₁ e).hom
  let := f.toAlgebra
  have hsquare : sp f ≫ ha₂.fromSpec = ha₁.fromSpec ≫ Y.ψ a :=
    IsAffineOpen.SpecMap_appLE_fromSpec (Y.ψ a) ha₂ ha₁ e
  have he : (algebraMap O D).comp s = t.comp f := by
    apply sp_inj
    apply (cancel_mono ha₂.fromSpec).mp
    rw [sp_comp, sp_comp, Category.assoc, hs, hZ, Category.assoc, hsquare, ← Category.assoc, ht]
    rfl
  let u := t.codRestrict O (mem_valuation_of_integral_multiple O s t he hu hint)
  have hext : (algebraMap O D).comp u = t := rfl
  apply integralAt_of_extension (sp u ≫ ha₁.fromSpec)
  rw [← Category.assoc, ← sp_comp, hext, ht]

#print axioms integralAt_of_act
end TorsionFields.Geometry.Model
