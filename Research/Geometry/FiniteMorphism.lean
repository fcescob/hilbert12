import Research.Geometry.IdealAction
import Research.Geometry.ReturnComparisonRing
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Finiteness of the ideal operators on the generic fiber, and of a prime
operator over the corresponding local base. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

variable {K : Type} [Field K] [NumberField K]

namespace Model
variable (Y : Model K) {S : Scheme.{0}} (g : S ⟶ Base K)

/-- The ideal operator after an arbitrary change of base. -/
def baseEnd (a : Id K) : pullback Y.π g ⟶ pullback Y.π g :=
  pullback.lift (pullback.fst Y.π g ≫ Y.ψ a) (pullback.snd Y.π g)
    (by rw [Category.assoc, Y.over, pullback.condition])

@[reassoc (attr := simp)] lemma baseEnd_fst (a : Id K) :
    Y.baseEnd g a ≫ pullback.fst Y.π g = pullback.fst Y.π g ≫ Y.ψ a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma baseEnd_snd (a : Id K) :
    Y.baseEnd g a ≫ pullback.snd Y.π g = pullback.snd Y.π g :=
  pullback.lift_snd _ _ _

lemma isPullback_baseEnd (a : Id K) :
    IsPullback (pullback.fst Y.π g) (Y.baseEnd g a) (Y.ψ a) (pullback.fst Y.π g) := by
  refine .of_bot ?_ (Y.baseEnd_fst g a).symm (.of_hasPullback Y.π g)
  rw [Y.baseEnd_snd, Y.over]
  exact .of_hasPullback _ _

@[simp] lemma baseEnd_one : Y.baseEnd g 1 = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [Y.one]

lemma baseEnd_mul (a b : Id K) : Y.baseEnd g (a * b) = Y.baseEnd g a ≫ Y.baseEnd g b := by
  apply pullback.hom_ext <;> simp [Y.mul]

/-- The ideal operator restricted to the generic fiber. -/
def genericEnd (a : Id K) : Y.genericFiber ⟶ Y.genericFiber := Y.baseEnd (genericMap K K) a

@[reassoc (attr := simp)] lemma genericEnd_fst (a : Id K) :
    Y.genericEnd a ≫ pullback.fst Y.π (genericMap K K) =
      pullback.fst Y.π (genericMap K K) ≫ Y.ψ a := Y.baseEnd_fst _ a

@[reassoc (attr := simp)] lemma genericEnd_snd (a : Id K) :
    Y.genericEnd a ≫ pullback.snd Y.π (genericMap K K) =
      pullback.snd Y.π (genericMap K K) := Y.baseEnd_snd _ a

@[simp] lemma genericEnd_one : Y.genericEnd 1 = 𝟙 _ := Y.baseEnd_one _

lemma genericEnd_mul (a b : Id K) : Y.genericEnd (a * b) = Y.genericEnd a ≫ Y.genericEnd b :=
  Y.baseEnd_mul _ a b

end Model

omit [NumberField K] in
private lemma specializes_of_isUnit (v : Place K) {R : Type} [CommRing R]
    (i : 𝓞 K →+* R) (hi : ∀ x ∉ v.asIdeal, IsUnit (i x)) (s : Spec (CommRingCat.of R)) :
    Spec.map (CommRingCat.ofHom i) s ⤳ (⟨v.asIdeal, inferInstance⟩ : Base K) := by
  refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
  intro x hx
  by_contra hn
  exact s.isPrime.ne_top (s.asIdeal.eq_top_of_isUnit_mem hx (hi x hn))

lemma genericMap_specializes {F : Type} [Field F] [Algebra K F] (v : Place K)
    (s : Spec (CommRingCat.of F)) : genericMap K F s ⤳ (⟨v.asIdeal, inferInstance⟩ : Base K) := by
  refine specializes_of_isUnit v ((algebraMap K F).comp (algebraMap (𝓞 K) K)) ?_ s
  intro x hx
  have hn : x ≠ 0 := by rintro rfl; exact hx v.asIdeal.zero_mem
  have hu : IsUnit ((algebraMap (𝓞 K) K) x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hn)
  exact hu.map (algebraMap K F)

private lemma quasiFiniteAt_of_finite_fiber {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) (hf : (f ⁻¹' {f x}).Finite) : f.QuasiFiniteAt x := by
  have : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hf
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- Properness makes the image of the non-quasi-finite locus closed in the base.
If the given fiber avoids that locus, so do all its generalizations. -/
private theorem isFinite_of_quasiFiniteAt_over {X Y Z A B : Scheme.{0}}
    (π : X ⟶ Z) [UniversallyClosed π] {ψ : X ⟶ Y} [IsProper ψ]
    {f : A ⟶ X} {g : B ⟶ Y} {φ : A ⟶ B} (sq : IsPullback f φ ψ g)
    (s : Z) (hq : ∀ x : X, π x = s → ψ.QuasiFiniteAt x)
    (hs : ∀ z : A, π (f z) ⤳ s) : IsFinite φ := by
  have : IsProper φ := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  let U := ψ.quasiFiniteLocus
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    by_contra hn
    obtain ⟨x, hx, he⟩ := (hs z).mem_closed (π.isClosedMap _ U.isOpen.isClosed_compl)
      ⟨f z, hn, rfl⟩
    exact hx (hq x he)
  let l := IsOpenImmersion.lift U.ι f hr
  have top : IsPullback l (𝟙 A) U.ι f :=
    .of_vert_isIso_mono ⟨by rw [Category.id_comp]; exact IsOpenImmersion.lift_fac ..⟩
  have sq' := top.paste_vert sq
  rw [Category.id_comp] at sq'
  have : LocallyQuasiFinite φ :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) sq' inferInstance
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- A proper scheme with one finite special fiber is finite on the generic fiber. -/
theorem isFinite_pullback_snd_genericMap {X : Scheme.{0}} (f : X ⟶ Base K) [IsProper f]
    (v : Place K) (h : (f ⁻¹' {⟨v.asIdeal, inferInstance⟩}).Finite) :
    IsFinite (pullback.snd f (genericMap K K)) := by
  refine isFinite_of_quasiFiniteAt_over f (.of_hasPullback f (genericMap K K))
    ⟨v.asIdeal, inferInstance⟩ (fun x hx ↦ quasiFiniteAt_of_finite_fiber f x ?_) (fun z ↦ ?_)
  · rw [hx]; exact h
  · rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact genericMap_specializes v _

#print axioms isFinite_pullback_snd_genericMap

namespace FrobeniusAt
variable {X : Scheme.{0}} {π : X ⟶ Base K} {ψ : X ⟶ X} {v : Place K}

/-- Test the Frobenius identity on the residue field of the point itself;
the point need not be closed in the fiber. -/
lemma apply_eq (h : FrobeniusAt π ψ v) {x : X} (hx : π x = ⟨v.asIdeal, inferInstance⟩) :
    ψ x = x := by
  let p : Spec (X.residueField x) := ⟨⊥, inferInstance⟩
  obtain ⟨i, hi⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ π)
  have he : Spec.map i p = ⟨v.asIdeal, inferInstance⟩ := by
    rw [hi, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hx]
  have hv : v.asIdeal ≤ RingHom.ker i.hom := (congrArg PrimeSpectrum.asIdeal he).ge
  obtain ⟨F, hF⟩ := ReturnComparison.exists_frobenius v i.hom hv
  have e := h _ i.hom hv F hF (X.fromSpecResidueField x) hi.symm
  have heq := congrArg (fun m : Spec (X.residueField x) ⟶ X ↦ m p) e
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, Scheme.Hom.comp_apply] at heq
  exact heq.trans (Scheme.fromSpecResidueField_apply x _)

/-- The whole fiber of `ψ` above such a point has just one underlying point. -/
lemma quasiFiniteAt [LocallyOfFiniteType ψ] (h : FrobeniusAt π ψ v) (ho : ψ ≫ π = π)
    {x : X} (hx : π x = ⟨v.asIdeal, inferInstance⟩) : ψ.QuasiFiniteAt x := by
  have hf : (ψ ⁻¹' {ψ x}).Finite := by
    refine (Set.finite_singleton x).subset fun y (hy : ψ y = ψ x) ↦ ?_
    have hp : π y = ⟨v.asIdeal, inferInstance⟩ := by
      calc
        π y = π (ψ y) := by rw [← Scheme.Hom.comp_apply, ho]
        _ = _ := by rw [hy, h.apply_eq hx, hx]
    exact (h.apply_eq hp).symm.trans (hy.trans (h.apply_eq hx))
  exact quasiFiniteAt_of_finite_fiber ψ x hf

/-- Any base change supported over generalizations of `v` makes the lift finite. -/
theorem isFinite_of_isPullback [IsProper π] (h : FrobeniusAt π ψ v) (ho : ψ ≫ π = π)
    {A B : Scheme.{0}} {f : A ⟶ X} {g : B ⟶ X} {φ : A ⟶ B} (sq : IsPullback f φ ψ g)
    (hs : ∀ z : A, π (f z) ⤳ (⟨v.asIdeal, inferInstance⟩ : Base K)) : IsFinite φ := by
  have : IsProper (ψ ≫ π) := ho.symm ▸ inferInstanceAs (IsProper π)
  have : IsProper ψ := .of_comp ψ π
  exact isFinite_of_quasiFiniteAt_over π sq _ (fun _ hx ↦ h.quasiFiniteAt ho hx) hs

end FrobeniusAt

namespace Model
variable (Y : Model K) [IsProper Y.π]

theorem isFinite_baseEnd_of_specializes (v : Place K) {S : Scheme.{0}} (g : S ⟶ Base K)
    (hg : ∀ s : S, g s ⤳ (⟨v.asIdeal, inferInstance⟩ : Base K)) :
    IsFinite (Y.baseEnd g (primeId v)) := by
  refine (Y.frobenius v).isFinite_of_isPullback (Y.over _) (Y.isPullback_baseEnd g _) fun z ↦ ?_
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  exact hg _

/-- In particular, this works for any ring in which all elements outside the
prime become units, with no restriction on the residue field extension. -/
theorem isFinite_baseEnd_of_isUnit (v : Place K) {R : Type} [CommRing R]
    (i : 𝓞 K →+* R) (hi : ∀ x ∉ v.asIdeal, IsUnit (i x)) :
    IsFinite (Y.baseEnd (Spec.map (CommRingCat.ofHom i)) (primeId v)) :=
  Y.isFinite_baseEnd_of_specializes v _ (specializes_of_isUnit v i hi)

/-- Finiteness over the local base at the prime. -/
theorem isFinite_localEnd (v : Place K) :
    IsFinite (Y.baseEnd (Spec.map (CommRingCat.ofHom
      (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal)))) (primeId v)) :=
  Y.isFinite_baseEnd_of_isUnit v _ fun x hx ↦
    IsLocalization.map_units _ (⟨x, hx⟩ : v.asIdeal.primeCompl)

/-- Finiteness after any further ring extension of the local base, e.g. to
a complete discrete valuation ring at a prolongation of the prime. -/
theorem isFinite_baseEnd_over_local (v : Place K) {R : Type} [CommRing R]
    (j : Localization.AtPrime v.asIdeal →+* R) :
    IsFinite (Y.baseEnd (Spec.map (CommRingCat.ofHom
      (j.comp (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal))))) (primeId v)) :=
  Y.isFinite_baseEnd_of_isUnit v _ fun x hx ↦
    IsUnit.map j (IsLocalization.map_units _ (⟨x, hx⟩ : v.asIdeal.primeCompl))

theorem isFinite_genericEnd_primeId (v : Place K) : IsFinite (Y.genericEnd (primeId v)) :=
  Y.isFinite_baseEnd_of_specializes v (genericMap K K) (genericMap_specializes v)

/-- Every ideal operator is finite on the generic fiber of a proper model. -/
theorem isFinite_genericEnd (a : Id K) : IsFinite (Y.genericEnd a) := by
  induction a using Id.induction with
  | one => rw [Y.genericEnd_one]; infer_instance
  | step b v ih =>
    rw [Y.genericEnd_mul]
    have := Y.isFinite_genericEnd_primeId v
    infer_instance

#print axioms isFinite_localEnd
#print axioms isFinite_baseEnd_over_local
#print axioms isFinite_genericEnd

end Model
end TorsionFields.Geometry
