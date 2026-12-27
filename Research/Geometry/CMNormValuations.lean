import Research.Geometry.CMNormValuationsIdeal
import Research.Geometry.CMSeed

/-! The integral reflex norm of a degree-one prime in a common Galois field.
The reductions use precisely the place embeddings of `cmTypeOfHalfRow`. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex SplitValuations IntermediateField
open NumberField (InfinitePlace RingOfIntegers)
open scoped Classical NumberField nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {B : Row K} {e : Emb D} {σ : K →ₐ[ℚ] D} {W : Place D} {v : Place K}

section Lifts
variable [IsGalois ℚ D]

/-- Lift the complex embeddings of any subfield to the chosen common field. -/
def normLiftEmb (e : Emb D) (σ : K →ₐ[ℚ] D) (i : Emb K) : K →ₐ[ℚ] D :=
  (restrictAut e (MulAction.exists_smul_eq Aut (e.comp σ) i).choose).toAlgHom.comp σ

lemma normLiftEmb_spec (e : Emb D) (σ : K →ₐ[ℚ] D) (i : Emb K) :
    e.comp (normLiftEmb e σ i) = i := by
  let g := (MulAction.exists_smul_eq Aut (e.comp σ) i).choose
  refine Eq.trans (b := g • e.comp σ) ?_ (MulAction.exists_smul_eq Aut (e.comp σ) i).choose_spec
  exact AlgHom.ext fun x => restrictAut_apply e g (σ x)

/-- The reflex field already lies in the common field as soon as the
source does. No extra scalar tower for the reflex field is needed. -/
private def reflexInclusion (B : Row K) (e : Emb D) (σ : K →ₐ[ℚ] D) : (field B) →ₐ[ℚ] D :=
  let h : field B ≤ e.fieldRange := (field_le B).trans (normalClosure_le_iff.mpr (by
    rintro i _ ⟨x,rfl⟩
    exact ⟨normLiftEmb e σ i x, DFunLike.congr_fun (normLiftEmb_spec e σ i) x⟩))
  (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp
    ((field B).val.codRestrict e.range fun x => h x.property)

/-- Labels for all the embeddings of the reflex field, with values in `D`. -/
def normReflexEmb (B : Row K) (e : Emb D) (σ : K →ₐ[ℚ] D) : Emb (field B) → (field B) →ₐ[ℚ] D :=
  normLiftEmb e (reflexInclusion B e σ)

lemma normReflexEmb_spec (B : Row K) (e : Emb D) (σ : K →ₐ[ℚ] D) (i : Emb (field B)) :
    e.comp (normReflexEmb B e σ i) = i := normLiftEmb_spec _ _ _

end Lifts

variable [Algebra K ℂ] {l : Emb (field B) → (field B) →ₐ[ℚ] D}

/-- Reduction in the residue field of the chosen prime. -/
theorem typeIdeal_dvd_iff_Φ (hB : HalfRow B) (x : 𝓞 (field B)) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    typeIdeal B l W ∣ Ideal.span {x} ↔ ∀ w : InfinitePlace (field B),
      Ideal.Quotient.mk W.asIdeal
        (RingOfIntegers.mapRingHom (l (New.Φ w).toRatAlgHom).toRingHom x) = 0 := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  rw [typeIdeal_dvd_iff]
  conv_lhs => rw [← range_Φ_cmTypeOfHalfRow (typeRow_halfRow B hB), Set.forall_mem_range]
  simp only [Ideal.Quotient.eq_zero_iff_mem]

/-- A form for a geometric point of the special fiber. Both the embeddings
and the reduction map can be those already used by the Lie chart. -/
theorem typeIdeal_dvd_iff_reduction (hB : HalfRow B) (hl : ∀ i, e.comp (l i) = i)
    {k : Type} [Field k] (ρ : 𝓞 D →+* k) (hρ : RingHom.ker ρ = W.asIdeal)
    (φ : InfinitePlace (field B) → (field B) →+* D) (x : 𝓞 (field B)) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    (∀ w, e.toRingHom.comp (φ w) = New.Φ w) →
      (typeIdeal B l W ∣ Ideal.span {x} ↔
        ∀ w, ρ (RingOfIntegers.mapRingHom (φ w) x) = 0) := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro hφ
  rw [typeIdeal_dvd_iff_Φ hB]
  refine forall_congr' fun w => ?_
  have he : (l (New.Φ w).toRatAlgHom).toRingHom = φ w := RingHom.ext fun a =>
    e.injective ((DFunLike.congr_fun (hl (New.Φ w).toRatAlgHom) a).trans
      (DFunLike.congr_fun (hφ w) a).symm)
  rw [he, Ideal.Quotient.eq_zero_iff_mem, ← hρ, RingHom.mem_ker]

variable [IsGalois ℚ D]

/-- The prime ideal and its norm are independent of all unit components
of the input idèle. The common field need only be unramified at `W`. -/
theorem finiteNorm_of_prime_divisor (hB : HalfRow B)
    (hσ : e.comp σ = IsScalarTower.toAlgHom ℚ K ℂ) (hW : contract σ W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime)
    {t : FiniteIdeleGroup K} (ht : FiniteIdeleGroup.fractionalIdeal t = FractionalIdealGroup.prime v) :
    let J := typeIdeal B (normReflexEmb B e σ) W
    (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val =
        (J : FractionalIdeal (𝓞 (field B))⁰ (field B)) ∧
      Ideal.absNorm J = Ideal.absNorm v.asIdeal ^ (Module.finrank ℚ (field B) / 2) := by
  have hw : contract (normLiftEmb e σ (IsScalarTower.toAlgHom ℚ K ℂ)) W = v := by
    rw [(AlgHom.cancel_left e.injective).mp ((normLiftEmb_spec e σ _).trans hσ.symm), hW]
  exact ⟨finiteNorm_prime_ideal (normLiftEmb_spec e σ) (normReflexEmb_spec B e σ) hw hu hv ht,
    absNorm_typeIdeal hB (normLiftEmb_spec e σ) (normReflexEmb_spec B e σ) hw hu hv⟩

/-- The reflex norm of the standard uniformizer idèle has integral ideal
`J` of norm `p^([E:ℚ]/2)`, and `J ∣ (x)`
exactly when every selected complex embedding of `x` reduces to zero at `W`.
Here `p` is the prime absolute norm of `v`. -/
theorem finiteNorm_uniformizer (hB : HalfRow B)
    (hσ : e.comp σ = IsScalarTower.toAlgHom ℚ K ℂ) (hW : contract σ W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    let l := normReflexEmb B e σ
    let J := typeIdeal B l W
    (FiniteIdeleGroup.fractionalIdeal (finiteNorm B (IdeleGroup.finitePrimeIdele v).2)).val =
        (J : FractionalIdeal (𝓞 (field B))⁰ (field B)) ∧
      Ideal.absNorm J = Ideal.absNorm v.asIdeal ^ (Module.finrank ℚ (field B) / 2) ∧
      ∀ x : 𝓞 (field B), J ∣ Ideal.span {x} ↔ ∀ w : InfinitePlace (field B),
        Ideal.Quotient.mk W.asIdeal
          (RingOfIntegers.mapRingHom (l (New.Φ w).toRatAlgHom).toRingHom x) = 0 := by
  have h := finiteNorm_of_prime_divisor hB hσ hW hu hv (t := (IdeleGroup.finitePrimeIdele v).2)
    (IdeleGroup.fractionalIdeal_finitePrimeIdele v)
  exact ⟨h.1,h.2,fun x => typeIdeal_dvd_iff_Φ hB x⟩

#print axioms normReflexEmb_spec
#print axioms typeIdeal_dvd_iff_Φ
#print axioms typeIdeal_dvd_iff_reduction
#print axioms finiteNorm_of_prime_divisor
#print axioms finiteNorm_uniformizer
end TorsionFields.Geometry.CMModel
