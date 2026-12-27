import Universal.Forms

noncomputable section
open IntermediateField
namespace TorsionFields

/-! Automorphisms of the ambient complex field, with no continuity assumption. -/

/-- The basis construction of an isomorphism of algebraically closed fields,
keeping track of its action on the coefficient field. -/
private theorem exists_equiv_of_basis {R A B ι : Type} [Field R] [Field A] [Field B]
    [IsAlgClosed A] [IsAlgClosed B] [i : Algebra R A] [j : Algebra R B]
    {v : ι → A} {w : ι → B} (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) :
    ∃ t : A ≃+* B, ∀ a : R, t (algebraMap R A a) = algebraMap R B a := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv A B e.toRingEquiv, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range v)) A a,
    IsAlgClosure.equivOfEquiv_algebraMap,
    IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range w)) B a]
  exact congrArg (algebraMap (Algebra.adjoin R (Set.range w)) B) (e.commutes a)

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Two embeddings of an algebraic extension of `K` differ by an automorphism of `ℂ/K`.
A transcendence basis over `K` works unchanged for either embedding. -/
theorem exists_complex_aut_between {E : Type} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (i j : E →ₐ[K] ℂ) :
    ∃ σ : Gal(ℂ/K), ∀ a, σ (i a) = j a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have basis (f : E →ₐ[K] ℂ) : letI := f.toAlgebra; IsTranscendenceBasis E ((↑) : s → ℂ) := by
    let := f.toAlgebra
    have : IsScalarTower K E ℂ := .of_algebraMap_eq' f.comp_algebraMap.symm
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff K E).mp hs
  obtain ⟨t, ht⟩ := exists_equiv_of_basis (i := i.toAlgebra) (j := j.toAlgebra)
    (basis i) (basis j)
  change ∀ a, t (i a) = j a at ht
  refine ⟨{ t with commutes' := fun a => ?_ }, ht⟩
  exact (congrArg t (i.commutes a).symm).trans ((ht _).trans (j.commutes a))

/-- Lift an automorphism of an algebraic subextension, including the relative algebraic closure. -/
theorem exists_complex_lift {E : Type} [Field E] [Algebra K E] [Algebra E ℂ]
    [IsScalarTower K E ℂ] [Algebra.IsAlgebraic K E] (g : Gal(E/K)) :
    ∃ σ : Gal(ℂ/K), ∀ a : E, σ (algebraMap E ℂ a) = algebraMap E ℂ (g a) :=
  exists_complex_aut_between (IsScalarTower.toAlgHom K E ℂ)
    ((IsScalarTower.toAlgHom K E ℂ).comp g.toAlgHom)

theorem exists_algebraicClosure_lift (g : Gal(↥(algebraicClosure K ℂ)/K)) :
    ∃ σ : Gal(ℂ/K), ∀ a : algebraicClosure K ℂ, σ a = g a :=
  exists_complex_lift g

/-- Restriction to a normal subextension is surjective even though `ℂ/K` is not algebraic. -/
theorem complex_restrict_surjective (E : IntermediateField K ℂ) [Normal K E] :
    Function.Surjective (AlgEquiv.restrictNormalHom E : Gal(ℂ/K) → Gal(E/K)) := by
  intro g
  obtain ⟨σ, hσ⟩ := exists_complex_lift g
  exact ⟨σ, AlgEquiv.ext fun a => Subtype.ext ((AlgEquiv.restrictNormalHom_apply E σ a).trans
    (hσ a))⟩

/-- Change the designated embedding of a number field by a field automorphism of `ℂ`. -/
theorem exists_complex_aut_of_embedding [NumberField K] (v : K →+* ℂ) :
    ∃ t : RingAut ℂ, ∀ a, t (algebraMap K ℂ a) = v a := by
  obtain ⟨t, ht⟩ := exists_complex_aut_between (algebraMap K ℂ).toRatAlgHom v.toRatAlgHom
  exact ⟨t.toRingEquiv, ht⟩

/-- Test membership of an algebraic element by all complex automorphisms fixing `E`.
Only the element, not the whole ambient extension, needs to be algebraic. -/
theorem mem_iff_fixed_complex (E : IntermediateField K ℂ) {z : ℂ} (hz : IsAlgebraic K z) :
    z ∈ E ↔ ∀ σ : Gal(ℂ/K), (∀ a ∈ E, σ a = a) → σ z = z := by
  refine ⟨fun h _ hσ => hσ z h, fun h => ?_⟩
  let y : algebraicClosure E ℂ := ⟨z, mem_algebraicClosure_iff.mpr (hz.tower_top E)⟩
  have hy : y ∈ Set.range (algebraMap E (algebraicClosure E ℂ)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro g
    obtain ⟨σ, hσ⟩ := exists_algebraicClosure_lift g
    apply Subtype.ext
    exact (hσ y).symm.trans (h (σ.restrictScalars K) fun a ha => σ.commutes (⟨a, ha⟩ : E))
  obtain ⟨a, ha⟩ := hy
  have he : (a : ℂ) = z := congrArg Subtype.val ha
  exact he ▸ a.property

theorem mem_iff_fixingSubgroup_complex (E : IntermediateField K ℂ) {z : ℂ}
    (hz : IsAlgebraic K z) :
    z ∈ E ↔ ∀ σ ∈ E.fixingSubgroup, σ z = z := by
  simp only [mem_iff_fixed_complex E hz, IntermediateField.mem_fixingSubgroup_iff]

/-- Pointwise commutation on every element of an abelian subextension. -/
theorem commute_of_mem_abelian (E : IntermediateField K ℂ) [IsAbelianGalois K E]
    {z : ℂ} (hz : z ∈ E) (σ τ : Gal(ℂ/K)) : σ (τ z) = τ (σ z) := by
  let r : Gal(ℂ/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hr : r (σ * τ) = r (τ * σ) := by rw [map_mul, map_mul, mul_comm']
  exact (AlgEquiv.restrictNormalHom_apply E (σ * τ) ⟨z, hz⟩).symm.trans
    ((congrArg (fun g : Gal(E/K) => (g ⟨z, hz⟩ : ℂ)) hr).trans
      (AlgEquiv.restrictNormalHom_apply E (τ * σ) ⟨z, hz⟩))

/-- Commutation on an algebraic subfield forces normality: each conjugate is
fixed by its pointwise stabilizer, and all embeddings lift to `ℂ`. -/
theorem isAbelianGalois_of_complex_commute (E : IntermediateField K ℂ)
    [Algebra.IsAlgebraic K E]
    (h : ∀ z ∈ E, ∀ σ τ : Gal(ℂ/K), σ (τ z) = τ (σ z)) : IsAbelianGalois K E := by
  have he : normalClosure K E ℂ = E := by
    refine le_antisymm (normalClosure_le_iff.mpr ?_) E.le_normalClosure
    intro f
    obtain ⟨τ, hτ⟩ := exists_complex_aut_between E.val f
    rintro _ ⟨a, rfl⟩
    refine (mem_iff_fixed_complex E ((Algebra.IsAlgebraic.isAlgebraic a).algHom f)).mpr ?_
    intro σ hσ
    rw [← hτ a]
    exact (h a a.property σ τ).trans (congrArg τ (hσ a a.property))
  have : Normal K E := by
    have hn : IsNormalClosure K E (normalClosure K E ℂ) :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
    exact he ▸ hn.normal
  have : CharZero K := (algebraMap K ℂ).charZero
  have : IsGalois K E := ⟨⟩
  refine { is_comm.comm := fun g g' => ?_ }
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective E g
  obtain ⟨τ, rfl⟩ := complex_restrict_surjective E g'
  rw [← map_mul, ← map_mul]
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  exact h a a.property σ τ

/-- The generators alone suffice to test commutation. -/
theorem isAbelianGalois_adjoin_of_complex_commute {S : Set ℂ}
    (ha : ∀ z ∈ S, IsAlgebraic K z)
    (hc : ∀ z ∈ S, ∀ σ τ : Gal(ℂ/K), σ (τ z) = τ (σ z)) :
    IsAbelianGalois K (adjoin K S) := by
  have : Algebra.IsAlgebraic K (adjoin K S) := isAlgebraic_adjoin fun z hz => (ha z hz).isIntegral
  apply isAbelianGalois_of_complex_commute
  intro z hz σ τ
  let i := (adjoin K S).val
  have he : (σ * τ).toAlgHom.comp i = (τ * σ).toAlgHom.comp i :=
    adjoin_algHom_ext K fun x hx => hc x hx σ τ
  exact DFunLike.congr_fun he ⟨z, hz⟩

theorem finite_abelian_of_complex_commute {z : ℂ} (hz : IsAlgebraic K z)
    (hc : ∀ σ τ : Gal(ℂ/K), σ (τ z) = τ (σ z)) :
    FiniteDimensional K K⟮z⟯ ∧ IsAbelianGalois K K⟮z⟯ := by
  refine ⟨adjoin.finiteDimensional hz.isIntegral, isAbelianGalois_adjoin_of_complex_commute ?_ ?_⟩
  · rintro _ rfl; exact hz
  · rintro _ rfl; exact hc

end TorsionFields
