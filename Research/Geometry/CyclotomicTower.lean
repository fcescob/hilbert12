import Research.Geometry.CyclotomicSign

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField GlobalClassFieldTheory.Reciprocity
open scoped Classical IsMulCommutative

attribute [local instance] cyclotomicRat cyclotomicRatAbelian

private lemma primitive_adjoin {F L : Type} [Field F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] {z : L} (hz : IsPrimitiveRoot z n) :
    IsCyclotomicExtension {n} F F⟮z⟯ := by
  have hi : IsIntegral F z := (hz.isIntegral (NeZero.pos n)).tower_top
  change IsCyclotomicExtension {n} F F⟮z⟯.toSubalgebra
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  exact hz.adjoin_isCyclotomicExtension F

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

omit [NumberField K] in
theorem torsion_mem_KAb {z : ℂ} (hz : IsOfFinOrder z) : z ∈ KAb K := by
  let : NeZero (orderOf z) := ⟨hz.orderOf_pos.ne'⟩
  let : IsCyclotomicExtension {orderOf z} K K⟮z⟯ := primitive_adjoin (IsPrimitiveRoot.orderOf z)
  let : FiniteDimensional K K⟮z⟯ := IsCyclotomicExtension.finiteDimensional {orderOf z} K _
  let : IsAbelianGalois K K⟮z⟯ := IsCyclotomicExtension.isAbelianGalois {orderOf z} K _
  exact abelian_le_KAb K⟮z⟯ (mem_adjoin_simple_self K z)

/-- Compare the two Artin maps in a square of finite fields inside the infinite
extension. No embedding of the whole infinite extension over ℚ is required. -/
private lemma artin_layer (E : IntermediateField K (KAb K)) [NumberField E]
    {L : Type} [Field L] [NumberField L] [IsAbelianGalois ℚ L] (i : L →ₐ[ℚ] E)
    (t : IdeleGroup K) (z : L) :
    infiniteGlobalArtinMonoidHom K (KAb K) t (i z) =
      (i (globalArtinMonoidHom (L := L) (IdeleGroup.norm ℚ K t) z) : KAb K) := by
  let : Algebra L E := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ L E := IsScalarTower.of_algHom i
  have hr := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K E (KAb K) t
  have hn := DFunLike.congr_fun
    (globalArtinMonoidHom_norm_restriction (K := ℚ) (L := L) (K' := K) (L' := E)) t
  simp only [MonoidHom.comp_apply] at hn
  rw [← AlgEquiv.restrictNormalHom_apply E _ (i z), hr, ← hn]
  exact congrArg E.val (AlgEquiv.restrictNormal_commutes
    (AlgEquiv.restrictScalars ℚ (globalArtinMonoidHom (L := E) t)) L z).symm

/-- The rational cyclotomic field at each level embeds in `KAb K`, compatibly
with the infinite Artin map and the idelic norm. -/
theorem cyclotomic_layer (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (n : ℕ) [NeZero n] : ∃ j : CyclotomicField n ℚ →ₐ[ℚ] KAb K,
      ∀ (t : IdeleGroup K) (z : CyclotomicField n ℚ),
        infiniteGlobalArtinMonoidHom K (KAb K) t (j z) =
          j (rationalCyclo n (IdeleGroup.norm ℚ K t) z) := by
  have hp := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  let x : KAb K := ⟨_, torsion_mem_KAb (hp.isOfFinOrder (NeZero.ne n))⟩
  have hx : IsPrimitiveRoot x n :=
    IsPrimitiveRoot.of_map_of_injective (f := (KAb K).val) hp (KAb K).val.injective
  let E := K⟮x⟯
  let : FiniteDimensional K E := adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let : NumberField E := NumberField.of_module_finite K E
  let y : E := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : IsPrimitiveRoot y n :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hx E.val.injective
  let : IsCyclotomicExtension {n} ℚ ℚ⟮y⟯ := primitive_adjoin hy
  let e := IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) ℚ⟮y⟯
  let i := ℚ⟮y⟯.val.comp e.toAlgHom
  exact ⟨(E.val.restrictScalars ℚ).comp i, artin_layer E i⟩

private lemma layer_covers {n : ℕ} [NeZero n] (j : CyclotomicField n ℚ →ₐ[ℚ] KAb K)
    {x : KAb K} (hx : x ^ n = 1) : ∃ z, z ^ n = 1 ∧ j z = x := by
  have hz := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  obtain ⟨k, _, hk⟩ := (hz.map_of_injective j.injective).eq_pow_of_pow_eq_one hx
  refine ⟨_, ?_, (map_pow j _ k).trans hk⟩
  rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]

/-- The global sign from the rational norm is exactly the common sign of the
Artin action on the torsion subgroup of the maximal abelian extension. -/
theorem finitePrincipal_norm_iff (t : IdeleGroup K) :
    FinitePrincipal (IdeleGroup.norm ℚ K t) ↔
      (∀ x : KAb K, IsOfFinOrder x → infiniteGlobalArtinMonoidHom K (KAb K) t x = x) ∨
      (∀ x : KAb K, IsOfFinOrder x → infiniteGlobalArtinMonoidHom K (KAb K) t x = x⁻¹) := by
  rw [finitePrincipal_iff_root_action]
  apply or_congr
  · constructor
    · intro h x hx
      obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      let : NeZero n := ⟨hn.ne'⟩
      obtain ⟨j,hj⟩ := cyclotomic_layer K n
      obtain ⟨z,hz,rfl⟩ := layer_covers j hxn
      rw [hj, h n z hz]
    · intro h n _ z hz
      obtain ⟨j,hj⟩ := cyclotomic_layer K n
      refine j.injective ((hj t z).symm.trans ?_)
      exact h (j z) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, by rw [← map_pow,hz,map_one]⟩)
  · constructor
    · intro h x hx
      obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      let : NeZero n := ⟨hn.ne'⟩
      obtain ⟨j,hj⟩ := cyclotomic_layer K n
      obtain ⟨z,hz,rfl⟩ := layer_covers j hxn
      rw [hj, h n z hz, map_inv₀]
    · intro h n _ z hz
      obtain ⟨j,hj⟩ := cyclotomic_layer K n
      refine j.injective ((hj t z).symm.trans ?_)
      rw [map_inv₀]
      exact h (j z) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, by rw [← map_pow,hz,map_one]⟩)

#print axioms cyclotomic_layer
#print axioms finitePrincipal_norm_iff
end TorsionFields.Geometry
