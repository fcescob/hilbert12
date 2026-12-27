import Research.Geometry.LocalAction

/-! From fixedness under all lifts of local units to an unramified field
of definition and arithmetic Frobenius at every prolongation. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open scoped Classical NumberField

section Descent
variable {F : Type} [Field F] [Algebra F ℂ] {x : ℂ}

/-- The coefficient field need not be a number field: in particular it can
be the whole maximal abelian extension. A transcendental fixed point would
be moved by negating a transcendence basis containing it. -/
theorem exists_of_fixed_complex (h : ∀ σ : Gal(ℂ/F), σ x = x) :
    ∃ a : F, algebraMap F ℂ a = x := by
  by_cases hx : IsAlgebraic F x
  · exact mem_bot.mp ((mem_iff_fixed_complex (⊥ : IntermediateField F ℂ) hx).mpr fun σ _ => h σ)
  have hs : AlgebraicIndepOn F id ({x} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (x := fun i : ({x} : Set ℂ) => (i : ℂ)) ⟨x, rfl⟩).mpr hx
  obtain ⟨B, hB, hv⟩ := exists_isTranscendenceBasis_superset hs
  let v : B → ℂ := Subtype.val
  let i : B := ⟨x, hB rfl⟩
  let neg : MvPolynomial B F →ₐ[F] MvPolynomial B F := MvPolynomial.aeval fun j => -MvPolynomial.X j
  have hn : neg.comp neg = AlgHom.id _ _ := MvPolynomial.algHom_ext fun j => by simp [neg]
  let e := AlgEquiv.ofAlgHom neg neg hn hn
  let f := hv.1.aevalEquiv
  let g := (f.symm.trans e).trans f
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let t := IsAlgClosure.equivOfEquiv ℂ ℂ g.toRingEquiv
  have ht (a : F) : t (algebraMap F ℂ a) = algebraMap F ℂ a := by
    rw [IsScalarTower.algebraMap_apply F (Algebra.adjoin F (Set.range v)) ℂ a]
    exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g.toRingEquiv _).trans
      (congrArg (algebraMap (Algebra.adjoin F (Set.range v)) ℂ) (g.commutes a))
  have he := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g.toRingEquiv (f (MvPolynomial.X i))
  change t (f (MvPolynomial.X i) : ℂ) = (f (e (f.symm (f (MvPolynomial.X i)))) : ℂ) at he
  rw [f.symm_apply_apply] at he
  have hm : t x = -x := by simpa [f, e, neg, i] using he
  exact ((Transcendental.ne_zero hx) (neg_eq_self.mp
    (hm.symm.trans (h { t with commutes' := ht })))).elim

/-- Fixedness under the full kernel of restriction detects membership even
before algebraicity of the complex value is known. -/
theorem mem_of_fixed_restrictNormal (E : IntermediateField F ℂ) [Normal F E]
    (h : ∀ σ : Gal(ℂ/F), σ.restrictNormal E = 1 → σ x = x) : x ∈ E := by
  have he (σ : Gal(ℂ/E)) : σ x = x := by
    refine h (σ.restrictScalars F) (AlgEquiv.ext fun y => Subtype.ext ?_)
    rw [AlgEquiv.restrictNormal_apply]
    exact σ.commutes y
  obtain ⟨y, hy⟩ := exists_of_fixed_complex he
  exact (show (y : ℂ) = x from hy) ▸ y.property

end Descent

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

section FiniteLayer
variable (H : IntermediateField K ℂ) [NumberField H] [IsAbelianGalois K H]

/-- Restricting a complex lift of arithmetic reciprocity gives the arithmetic
Artin map on the specified finite subfield of `ℂ`. -/
theorem restrictNormal_eq_arithmeticGlobalArtin {u : IdeleGroup K} {γ : Gal(ℂ/K)}
    (hγ : γ.restrictNormal (KAb K) = recK K u) :
    γ.restrictNormal H = arithmeticGlobalArtinMonoidHom K H u := by
  let j := inclusion (abelian_le_KAb H)
  let : Algebra H (KAb K) := j.toRingHom.toAlgebra
  let : IsScalarTower K H (KAb K) := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  rw [arithmeticGlobalArtinMonoidHom_apply,
    ← restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K H (KAb K), ← map_inv]
  change γ.restrictNormal H = AlgEquiv.restrictNormalHom H (recK K u)
  rw [← hγ]
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [AlgEquiv.restrictNormal_apply]
  have he := (γ.restrictNormal (KAb K)).restrictNormal_commutes H y
  exact (γ.restrictNormal_apply (KAb K) (j y)).symm.trans (congrArg Subtype.val he.symm)

/-- All integral units map to the identity exactly when every prime above
`v` is unramified. The local norm test includes the higher units. -/
theorem recK_fixes_local_units_iff_unramified (v : Place K) :
    (∀ u : (v.adicCompletion K)ˣ, u ∈ (v.adicCompletionIntegers K).units →
      Fixes (recK K (IdeleGroup.finitePlaceIdele v u)) H) ↔
    ∀ W : Place H, W.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  have he : (∀ u : (v.adicCompletion K)ˣ, u ∈ (v.adicCompletionIntegers K).units →
      Fixes (recK K (IdeleGroup.finitePlaceIdele v u)) H) ↔
      ChosenFinitePlaceIsUnramified (L := H) v := by
    rw [← ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified,
      ideleClassNormLocalHigherUnitExponent_eq_zero_iff]
    simp only [recK_fixes_iff_globalArtin_eq_one, globalArtinMonoidHom_finitePlaceIdele,
      chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm]
    exact ⟨fun h _ hu => h _ hu, fun h _ hu => h hu⟩
  rw [he]
  constructor
  · intro h W hw
    exact isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified v W
      (IsDedekindDomain.HeightOneSpectrum.ext hw.over.symm) h
  · intro h
    exact chosenFinitePlaceIsUnramified_of_isUnramifiedAt v
      (h _ (finitePlaceExtensionCentre_liesOver v (chosenFinitePlaceExtension (L := H) v)))

/-- An arithmetic prime idèle gives the residue-field power map at each
unramified prolongation, not merely at the chosen completion. -/
theorem frobAt_of_restrictNormal_finitePrimeIdele {v : Place K} {δ : Gal(ℂ/K)}
    (hδ : δ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePrimeIdele v))
    (W : Place H) (hw : W.asIdeal.LiesOver v.asIdeal)
    (hu : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal) : FrobAt v W (δ.restrictNormal H) := by
  rw [restrictNormal_eq_arithmeticGlobalArtin H hδ]
  change FrobAt v W (arithmeticFinitePlacePrimeArtin (L := H) v)
  rw [ClassFieldTheory.GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v W hw hu]
  have : Finite (𝓞 H ⧸ W.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient W.ne_bot
  refine ⟨hw, fun z => ?_⟩
  have he := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(H/K) W.asIdeal z
  rwa [← W.asIdeal.over_def v.asIdeal] at he

end FiniteLayer

/-- The simple field `K(x)` already suffices. The identity local unit first
forces `x` into the maximal abelian extension, and the remaining units
remove `v` from its ramification locus. -/
theorem exists_unramified_frob_of_local_units (v : Place K) {x : ℂ}
    (hx : ∀ (γ : Gal(ℂ/K)) (u : (v.adicCompletion K)ˣ), u ∈ (v.adicCompletionIntegers K).units →
      γ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePlaceIdele v u) → γ x = x)
    {δ : Gal(ℂ/K)} (hδ : δ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePrimeIdele v)) :
    ∃ (H : IntermediateField K ℂ) (_ : FiniteDimensional K H) (_ : IsAbelianGalois K H)
      (_ : NumberField H), x ∈ H ∧ ∀ W : Place H, W.asIdeal.LiesOver v.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal ∧ FrobAt v W (δ.restrictNormal H) := by
  have hxab : x ∈ KAb K := by
    refine mem_of_fixed_restrictNormal _ fun γ hγ => hx γ 1 (Subgroup.one_mem _) ?_
    rw [map_one, map_one, hγ]
  let H := K⟮x⟯
  obtain ⟨hf, ha⟩ := finite_abelian_of_complex_commute (abelian_algebraic (mem_KAb.mp hxab))
    (commute_of_mem_abelian _ hxab)
  let hN : NumberField H := NumberField.of_module_finite K H
  have hunram : ∀ W : Place H, W.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
    apply (recK_fixes_local_units_iff_unramified H v).mp
    intro u hu
    obtain ⟨γ, hγ⟩ := complex_restrict_surjective (KAb K) (recK K (IdeleGroup.finitePlaceIdele v u))
    have he : H ≤ FixedBy.intermediateField K ℂ γ := adjoin_simple_le_iff.mpr (hx γ u hu hγ)
    rw [← hγ]
    intro y hy
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact he hy
  refine ⟨H, hf, ha, hN, mem_adjoin_simple_self K x, fun W hw => ⟨hunram W hw, ?_⟩⟩
  exact frobAt_of_restrictNormal_finitePrimeIdele H hδ W hw (hunram W hw)

#print axioms exists_of_fixed_complex
#print axioms mem_of_fixed_restrictNormal
#print axioms restrictNormal_eq_arithmeticGlobalArtin
#print axioms recK_fixes_local_units_iff_unramified
#print axioms frobAt_of_restrictNormal_finitePrimeIdele
#print axioms exists_unramified_frob_of_local_units
end TorsionFields.Geometry
