import Mathlib.AlgebraicGeometry.ValuativeCriterion

noncomputable section
namespace TorsionFields.Geometry.ProperGraph
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u v w
variable {X : Scheme.{u}} {k L : Type u} [CommRing k] [Field L]

/-- Evaluate sections on a chart containing a point with values in a ring. -/
def chartEval {R : Type u} [CommRing R] (P : Spec (CommRingCat.of R) ⟶ X)
    (U : X.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

lemma chartEval_comp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (Q : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens) (h : ⊤ ≤ Q ⁻¹ᵁ U) :
    chartEval (Spec.map (CommRingCat.ofHom f) ≫ Q) U ((Spec.map _).preimage_mono h) =
      f.comp (chartEval Q U h) := by
  let g := CommRingCat.ofHom f
  have e : (Spec.map g ≫ Q).appLE U ⊤ ((Spec.map g).preimage_mono h) =
      Q.appLE U ⊤ h ≫ (Spec.map g).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE (Spec.map g) Q U ⊤ ⊤ h le_rfl).symm
  unfold chartEval
  rw [e, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

variable [Algebra k L] (π : X ⟶ Spec (CommRingCat.of k)) [UniversallyClosed π]
    (P : Spec (CommRingCat.of L) ⟶ X) (hP : P ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {ι : Type v} (U : ι → X.Opens) (cover : ∀ x : X, ∃ i, x ∈ U i)

include hP cover in
/-- Extend the generic point over a valuation ring, and choose a chart at its center.
All functions on this chart evaluate in the valuation ring. -/
theorem exists_chart_in_valuationSubring (V : ValuationSubring L)
    (hk : ∀ a : k, algebraMap k L a ∈ V) :
    ∃ (i : ι) (h : ⊤ ≤ P ⁻¹ᵁ U i), Set.range (chartEval P (U i) h) ⊆ V := by
  let j := (algebraMap k L).codRestrict V.toSubring hk
  let g := Spec.map (CommRingCat.ofHom (algebraMap V L))
  have comm : P ≫ π = g ≫ Spec.map (CommRingCat.ofHom j) := by
    rw [hP, ← Spec.map_comp]
    rfl
  have hc : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have hv : ValuativeCriterion.Existence π := hc.1
  let sq : ValuativeCommSq π := ⟨V, L, P, Spec.map (CommRingCat.ofHom j), ⟨comm⟩⟩
  obtain ⟨Q, hQ, -⟩ := (hv sq).exists_lift
  change g ≫ Q = P at hQ
  obtain ⟨i, hi⟩ := cover (Q (closedPoint V))
  have h : ⊤ ≤ Q ⁻¹ᵁ U i := fun x _ =>
    ((specializes_closedPoint x).map Q.continuous).mem_open (U i).2 hi
  rw [← hQ]
  refine ⟨i, g.preimage_mono h, ?_⟩
  rw [chartEval_comp (algebraMap V L) Q (U i) h]
  rintro _ ⟨s, rfl⟩
  exact (chartEval Q (U i) h s).property

include hP cover in
/-- Chartwise integrality at a field-valued point descends to the coefficient ring.
Universal closedness (in particular properness) suffices. Neither affineness of the
charts nor injectivity of `C → L` nor nonvanishing of `z` is needed. -/
theorem isIntegral_of_chart (C : Type w) [CommRing C] [Algebra k C] [Algebra C L]
    [IsScalarTower k C L] (z : L)
    (hz : ∀ (i : ι) (h : ⊤ ≤ P ⁻¹ᵁ U i),
      _root_.IsIntegral (Algebra.adjoin C (Set.range (chartEval P (U i) h))) z) :
    _root_.IsIntegral C z := by
  change z ∈ (integralClosure C L).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure C L).toSubring),
    Subring.mem_iInf]
  rintro ⟨V, hV⟩
  have hC : ∀ c : C, algebraMap C L c ∈ V := fun c =>
    hV ((integralClosure C L).algebraMap_mem c)
  have hk : ∀ a : k, algebraMap k L a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply k C L]
    exact hC _
  obtain ⟨i, h, hi⟩ := exists_chart_in_valuationSubring π P hP U cover V hk
  let W : Subalgebra C L := { V.toSubring with algebraMap_mem' := hC }
  have hle : Algebra.adjoin C (Set.range (chartEval P (U i) h)) ≤ W :=
    Algebra.adjoin_le hi
  have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  exact (Subring.integralClosure_subring_le_iff (S := Algebra.adjoin C
    (Set.range (chartEval P (U i) h))) (T := V.toSubring)).mpr hle (hz i h)

#print axioms exists_chart_in_valuationSubring
#print axioms isIntegral_of_chart

end TorsionFields.Geometry.ProperGraph
