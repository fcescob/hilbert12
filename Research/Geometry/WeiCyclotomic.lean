import Research.Geometry.WeiBase

noncomputable section
namespace TorsionFields.Geometry.Wei
open IntermediateField NumberField GlobalClassFieldTheory.Reciprocity
open scoped Classical ComplexConjugate IsMulCommutative

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

omit [Algebra K ℂ] in
private lemma real_conjugation {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (v : InfinitePlace K) (hv : v.IsReal) :
    ComplexEmbedding.IsConj (chosenInfinitePlaceAbove (L := L) v).embedding
      (globalArtinMonoidHom (L := L) (IdeleGroup.infinitePlaceIdele v (-1))) := by
  rw [globalArtinMonoidHom_infinitePlaceIdele]
  let w := chosenInfinitePlaceAbove (L := L) v
  by_cases hu : w.IsUnramified K
  · have hr : w.IsReal := (InfinitePlace.isUnramified_iff.mp hu).resolve_right (by
      rw [show w.comap (algebraMap K L) = v from chosenInfinitePlaceAbove_comap v]
      exact InfinitePlace.not_isComplex_iff_isReal.mpr hv)
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hu]
    exact ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)
  · exact chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified v hu

/-- The idèle with sign `-1` at just one real place reverses every root of unity. -/
private lemma real_sign_on_torsion (v : InfinitePlace K) (hv : v.IsReal)
    (x : KAb K) (hx : IsOfFinOrder x) :
    infiniteGlobalArtinMonoidHom K (KAb K) (IdeleGroup.infinitePlaceIdele v (-1)) x = x⁻¹ := by
  let E := K⟮x⟯
  let : FiniteDimensional K E := adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : NumberField E := NumberField.of_module_finite K E
  let y : E := ⟨x, mem_adjoin_simple_self K x⟩
  let a := IdeleGroup.infinitePlaceIdele v (-1)
  change infiniteGlobalArtinMonoidHom K (KAb K) a (y : KAb K) = (y⁻¹ : E).val
  rw [← AlgEquiv.restrictNormalHom_apply E _ y,
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower]
  apply congrArg Subtype.val
  let φ := (chosenInfinitePlaceAbove (L := E) v).embedding
  have he : conj (φ y) = φ (globalArtinMonoidHom (L := E) a y) :=
    DFunLike.congr_fun (real_conjugation (L := E) v hv) y
  obtain ⟨n,hn,hen⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hn' : ‖φ y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, show y ^ n = 1 from Subtype.ext hen, map_one]) hn.ne'
  apply φ.injective
  rw [map_inv₀, ← he, Complex.inv_def, Complex.normSq_eq_norm_sq, hn', one_pow, inv_one,
    Complex.ofReal_one, mul_one]

omit [Algebra K ℂ] in
private lemma globalArtin_eq_of_finite_eq [IsTotallyComplex K] {L : Type} [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] {t t' : IdeleGroup K}
    (h : t.2 = t'.2) : globalArtinMonoidHom (L := L) t = globalArtinMonoidHom (L := L) t' := by
  have ht (v : InfinitePlace K) : chosenInfinitePlaceArtinMonoidHom (L := L) v = 1 := by
    have hu : (chosenInfinitePlaceAbove (L := L) v).IsUnramified K :=
      InfinitePlace.isUnramified_iff.mpr (Or.inr (IsTotallyComplex.isComplex _))
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hu]
  simp only [globalArtinMonoidHom_apply, ht, MonoidHom.one_apply, IdeleGroup.finiteComponent_apply, h]

/-- Over a totally complex field the archimedean idèles act trivially on `KAb`. -/
theorem recK_eq_of_finite_eq [IsTotallyComplex K] {t t' : IdeleGroup K}
    (h : t.2 = t'.2) : recK K t = recK K t' := by
  apply congrArg (MulEquiv.inv (Gal(KAb K/K)))
  apply AlgEquiv.ext
  intro x
  let E := K⟮x⟯
  let : FiniteDimensional K E := adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : NumberField E := NumberField.of_module_finite K E
  let y : E := ⟨x, mem_adjoin_simple_self K x⟩
  change infiniteGlobalArtinMonoidHom K (KAb K) t (y : KAb K) =
    infiniteGlobalArtinMonoidHom K (KAb K) t' (y : KAb K)
  rw [← AlgEquiv.restrictNormalHom_apply E _ y, ← AlgEquiv.restrictNormalHom_apply E _ y,
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower,
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower, globalArtin_eq_of_finite_eq h]

private lemma fixes_full_iff (s : IdeleGroup K) : Fixes (recK K s) (fullCyclotomic K) ↔
    ∀ x : KAb K, IsOfFinOrder x → infiniteGlobalArtinMonoidHom K (KAb K) s x = x := by
  let σ := infiniteGlobalArtinMonoidHom K (KAb K) s
  change Fixes σ.symm (fullCyclotomic K) ↔ _
  constructor
  · intro h x hx
    have h' : IsOfFinOrder (x : ℂ) := by
      obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val he⟩
    exact ((σ.symm_apply_eq).mp (h x (subset_adjoin K _ h'))).symm
  · intro h
    rw [fixes_iff_le σ.symm (fullCyclotomic_le_KAb K)]
    apply adjoin_le_iff.mpr
    intro z hz
    let x : KAb K := ⟨z,torsion_mem_KAb hz⟩
    have hx : IsOfFinOrder x := by
      obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
    exact ⟨x, σ.symm_apply_eq.mpr (h x hx).symm, rfl⟩

variable {F : Type} [Field F] [NumberField F] [Algebra F ℂ] [IsTotallyReal F]

/-- A rational principal finite norm is precisely the condition that one can
choose the signs at infinity so as to fix the entire cyclotomic compositum. -/
theorem finitePrincipal_iff_exists_fixes (s : IdeleGroup F) :
    FinitePrincipal (IdeleGroup.norm ℚ F s) ↔
      ∃ z : IdeleGroup F, s.2 = z.2 ∧ Fixes (recK F z) (fullCyclotomic F) := by
  constructor
  · intro h
    rcases (finitePrincipal_norm_iff s).mp h with hs | hs
    · exact ⟨s, rfl, (fixes_full_iff s).mpr hs⟩
    let v := InfinitePlace.mk (algebraMap F ℂ)
    let a := IdeleGroup.infinitePlaceIdele v (-1)
    have ha : a.2 = 1 := by
      apply RestrictedProduct.ext
      intro w
      exact IdeleGroup.infinitePlaceIdele_finiteComponent v w (-1)
    refine ⟨s * a, by rw [Prod.snd_mul, ha, mul_one], (fixes_full_iff _).mpr ?_⟩
    intro x hx
    unfold a
    rw [map_mul, AlgEquiv.mul_apply, real_sign_on_torsion v (IsTotallyReal.isReal v) x hx,
      map_inv₀, hs x hx, inv_inv]
  · rintro ⟨z,hz,hfix⟩
    have he : (IdeleGroup.norm ℚ F s).2 = (IdeleGroup.norm ℚ F z).2 := by
      apply RestrictedProduct.ext
      intro v
      change IdeleGroup.finiteComponent v (IdeleGroup.norm ℚ F s) =
        IdeleGroup.finiteComponent v (IdeleGroup.norm ℚ F z)
      rw [IdeleGroup.finiteComponent_norm_eq_prod, IdeleGroup.finiteComponent_norm_eq_prod]
      simp only [IdeleGroup.finiteComponent_apply, hz]
    obtain ⟨q,hq⟩ := (finitePrincipal_norm_iff z).mpr (Or.inl ((fixes_full_iff z).mp hfix))
    exact ⟨q,he.trans hq⟩

#print axioms recK_eq_of_finite_eq
#print axioms finitePrincipal_iff_exists_fixes
end TorsionFields.Geometry.Wei
