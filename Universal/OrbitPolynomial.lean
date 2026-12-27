import Universal.Projection

noncomputable section
namespace TorsionFields
open IntermediateField Polynomial Module Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  [FiniteDimensional K L] [IsAbelianGalois K L] {z : ℂ}

lemma projected_translate (σ : Gal(ℂ/K)) (L : IntermediateField K ℂ) [Normal K L]
    (z : ℂ) (g : Gal(L/K)) :
    σ (projected L z g) = projected L z (σ.restrictNormal L * g) :=
  (AlgEquiv.restrictNormal_commutes σ L (g (tracePoint L z))).symm

omit [FiniteDimensional K L] in
lemma TraceConclusion.injective (h : TraceConclusion L z) : Function.Injective (projected L z) := by
  intro g g' he
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
  obtain ⟨τ,rfl⟩ := complex_restrict_surjective L g'
  have he' : σ (projected L z 1) = τ (projected L z 1) := by
    rw [projected_translate,projected_translate,mul_one,mul_one]
    exact he
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply]
  have ht : σ.toAlgHom.comp K⟮projected L z 1⟯.val = τ.toAlgHom.comp K⟮projected L z 1⟯.val :=
    adjoin_algHom_ext K (by rintro _ rfl; exact he')
  have ha : (a:ℂ) ∈ K⟮projected L z 1⟯ := (h.2.2 1).symm ▸ a.property
  exact DFunLike.congr_fun ht ⟨a,ha⟩

/-- The arithmetic output polynomial consists of the translates alone. Its
coefficients descend to K, and no extraneous power of the minimal polynomial occurs. -/
theorem TraceConclusion.orbit_polynomial (h : TraceConclusion L z) :
    ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ P.natDegree = finrank K L ∧
      P.map (algebraMap K ℂ) = ∏ g : Gal(L/K), (X - C (projected L z g)) := by
  let y := projected L z 1
  have hy : IsIntegral K y := (Algebra.IsIntegral.isIntegral (tracePoint L z)).map L.val
  have hd : (minpoly K y).natDegree = finrank K L := by
    rw [← adjoin.finrank hy,show K⟮y⟯ = L from h.2.2 1]
  refine ⟨minpoly K y,minpoly.monic hy,minpoly.irreducible hy,hd,?_⟩
  have hdvd : (∏ g : Gal(L/K), (X - C (projected L z g))) ∣ (minpoly K y).map (algebraMap K ℂ) := by
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C h.injective) fun g => ?_
    obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
    have he : σ y = projected L z (σ.restrictNormal L) := by
      rw [show y = projected L z 1 from rfl, projected_translate,mul_one]
    rw [dvd_iff_isRoot,IsRoot.def,eval_map]
    change aeval (projected L z (σ.restrictNormal L)) (minpoly K y) = 0
    rw [← he,Polynomial.aeval_algHom_apply σ, minpoly.aeval,map_zero]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) ((minpoly.monic hy).map _)
    hdvd ?_
  rw [natDegree_map,hd,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,card_univ,smul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,le_refl]

end TorsionFields
