import Research.Geometry.Statement
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitPrimes

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField AlgebraicNumberTheory.Valuations
open scoped Classical NumberField

private def degreeOneEquiv {F E : Type} [Field F] [Field E] [Algebra F E]
    (hd : Module.finrank F E = 1) : F ≃+* E :=
  RingEquiv.ofBijective (algebraMap F E) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)

/-- At a completely split prime, the chosen algebraic localization has degree one. -/
private theorem embedding_of_split (D : Type) [Field D] [NumberField D] [IsGalois ℚ D]
    (v : Place ℚ) (hv : FinitePlaceSplitsCompletely (K := ℚ) (L := D) v) :
    Nonempty (D →ₐ[ℚ] v.adicCompletion ℚ) := by
  let u := NumberField.HeightOneSpectrum.adicAbv ℚ v
  let w := chosenFinitePlaceExtension (L := D) v
  let E := LocalizedCompletion u w
  let : Algebra u.Completion E := LocalClassFieldTheory.localizedCompletionBaseAlgebra u w
  have hd : Module.finrank u.Completion E = 1 :=
    (finitePlaceSplitsCompletely_iff_localDegree_eq_one (L := D) v).mp hv
  let e := degreeOneEquiv hd
  let i : D →+* E := AbsoluteValue.toAlgebraicLocalization u w.1 w.2
  exact ⟨((finitePlaceCompletionRingEquiv v).toRingHom.comp (e.symm.toRingHom.comp i)).toRatAlgHom⟩

/-- A finite Galois number field embeds in infinitely many rational completions. -/
theorem infinite_places_with_embedding (D : Type) [Field D] [NumberField D] [IsGalois ℚ D] :
    Set.Infinite {v : Place ℚ | Nonempty (D →ₐ[ℚ] v.adicCompletion ℚ)} := by
  intro h
  obtain ⟨q,hq,hs⟩ := AlgebraicNumberTheory.PrimeSelection.exists_completelySplitPrime_not_mem D
    (h.toFinset.image Rat.HeightOneSpectrum.natGenerator)
  apply hq
  rw [← RayClass.natGenerator_rationalPrime q]
  exact Finset.mem_image_of_mem _ (h.mem_toFinset.mpr (embedding_of_split D _ hs))

/-- Adjoining the cyclotomic splitting field before choosing the prime makes the same
place work for every tuple of exponents modulo `m`. -/
theorem infinite_places_with_cyclic_embedding (D : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ D] [Normal ℚ D] (m : ℕ) [NeZero m] :
    Set.Infinite {v : Place ℚ | Nonempty (D →ₐ[ℚ] v.adicCompletion ℚ) ∧
      ∃ c : Multiplicative (ZMod m) →* (v.adicCompletion ℚ)ˣ, Function.Injective c} := by
  let C := CyclotomicField m ℚ
  let : IsCyclotomicExtension {m} ℚ C := CyclotomicField.isCyclotomicExtension m ℚ
  let E := normalClosure ℚ C ℂ
  let : IsNormalClosure ℚ C E := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  let : Normal ℚ E := IsNormalClosure.normal (K := C)
  let M := D ⊔ E
  let : NumberField M := NumberField.of_module_finite ℚ M
  let : Normal ℚ M := normal_sup ℚ ℂ D E
  let : IsGalois ℚ M := IsGalois.mk
  let j : C →ₐ[ℚ] M := (inclusion (le_sup_right : E ≤ M)).comp
    ((normalClosure.algHomEquiv ℚ C ℂ).symm IsAlgClosed.lift)
  refine (infinite_places_with_embedding M).mono ?_
  rintro v ⟨i⟩
  refine ⟨⟨i.comp (inclusion le_sup_left)⟩, ?_⟩
  have hζ := (IsCyclotomicExtension.zeta_spec m ℚ C).map_of_injective (i.comp j).injective
  let e := AddEquiv.toMultiplicativeLeft (hζ.isUnit_unit (NeZero.ne m)).zmodEquivZPowers
  exact ⟨(Subgroup.zpowers _).subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

#print axioms infinite_places_with_cyclic_embedding
end TorsionFields.Geometry
