import Research.Geometry.CMReflex

/-! Descent of the row monomial over an arbitrary rational algebra. Applying it
with the full rational adèle ring gives a homomorphism of ordinary idèle groups. -/
noncomputable section
namespace TorsionFields.Geometry.CMReflex
open IntermediateField NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise TensorProduct

variable {K : Type} [Field K] [NumberField K]
variable (A : Type) [CommRing A] [Algebra ℚ A]

section Tensor
variable {L M N : Type} [Field L] [Field M] [Field N] [Algebra ℚ L] [Algebra ℚ M] [Algebra ℚ N]

/-- Extension of a coefficient embedding with the first factor unchanged. -/
def mapTensor (f : L →ₐ[ℚ] M) : A ⊗[ℚ] L →ₐ[ℚ] A ⊗[ℚ] M :=
  Algebra.TensorProduct.map (AlgHom.id ℚ A) f

theorem mapTensor_injective (f : L →ₐ[ℚ] M) : Function.Injective (mapTensor A f) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id (M := A)) f.toLinearMap
    Function.injective_id f.injective

lemma mapTensor_comp (f : M →ₐ[ℚ] N) (g : L →ₐ[ℚ] M) (x : A ⊗[ℚ] L) :
    mapTensor A f (mapTensor A g x) = mapTensor A (f.comp g) x :=
  DFunLike.congr_fun (Algebra.TensorProduct.map_comp (AlgHom.id ℚ A) (AlgHom.id ℚ A) f g).symm x

/-- An orbit sum in the second tensor factor is defined over the fixed field.
Only the finite group, not the rational algebra, needs to be finite. -/
private lemma sum_lifts (E : IntermediateField ℚ ℂ) (H : Subgroup Gal(E/ℚ)) [Fintype H]
    (x : A ⊗[ℚ] E) :
    ∃ y : A ⊗[ℚ] lift (fixedField H), mapTensor A (lift (fixedField H)).val y =
      ∑ h : H, mapTensor A (E.val.comp h.val.toAlgHom) x := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    obtain ⟨y,hy⟩ := hx
    obtain ⟨w,hw⟩ := hz
    exact ⟨y + w, by simp only [map_add, hy, hw, Finset.sum_add_distrib]⟩
  | tmul a e =>
    let t := ∑ h : H, h.val e
    have ht : t ∈ fixedField H := by
      refine (mem_fixedField_iff _ _).mpr fun g hg => ?_
      unfold t
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g,hg⟩ : H)) _ _ fun _ => rfl
    refine ⟨a ⊗ₜ[ℚ] (⟨t,(mem_lift t).mpr ht⟩ : lift (fixedField H)), ?_⟩
    change a ⊗ₜ[ℚ] E.val (∑ h : H, h.val e) = _
    rw [map_sum, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl

/-- Averaging proves descent without choosing a basis for the adèle ring. -/
private lemma descend (E : IntermediateField ℚ ℂ) (H : Subgroup Gal(E/ℚ)) [Fintype H]
    (x : A ⊗[ℚ] E) (z : A ⊗[ℚ] ℂ)
    (hfix : ∀ h : H, mapTensor A (E.val.comp h.val.toAlgHom) x = z) :
    ∃ y : A ⊗[ℚ] lift (fixedField H), mapTensor A (lift (fixedField H)).val y = z := by
  obtain ⟨y,hy⟩ := sum_lifts A E H x
  simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ] at hy
  have hn : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact ⟨(Fintype.card H : ℚ)⁻¹ • y, by rw [map_smul, hy, inv_smul_smul₀ hn]⟩

variable (B : Row K)

/-- The selected product, before descent from any splitting algebra. -/
def rowProduct (j : Emb K → K →ₐ[ℚ] L) : A ⊗[ℚ] K →* A ⊗[ℚ] L where
  toFun x := ∏ τ : Emb K, if τ ∈ B then mapTensor A (j τ) x else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    split <;> simp

private lemma rowProduct_map (j : Emb K → K →ₐ[ℚ] L) (i : L →ₐ[ℚ] ℂ) (g : Aut)
    (hi : ∀ τ, i.comp (j τ) = g • τ) (x : A ⊗[ℚ] K) :
    mapTensor A i (rowProduct A B j x) = rowProduct A (g • B) id x := by
  simp only [rowProduct, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun τ => ?_
  simp only [MulAction.toPerm_apply, Set.smul_mem_smul_set_iff, apply_ite (mapTensor A i),
    map_one, mapTensor_comp, hi, id_eq]

private lemma exists_tensorNorm (x : A ⊗[ℚ] K) :
    ∃ y : A ⊗[ℚ] field B, mapTensor A (field B).val y = rowProduct A B id x := by
  let E := normalClosure ℚ K ℂ
  let : Normal ℚ E := CMReflex.normal
  let j := (normalClosure.algHomEquiv ℚ K ℂ).symm
  let := Fintype.ofFinite (stabilizer B)
  apply descend A E (stabilizer B) (rowProduct A B j x)
  rintro ⟨_,g,hg,rfl⟩
  have he (τ : Emb K) : (E.val.comp (AlgEquiv.restrictNormalHom E g).toAlgHom).comp (j τ) =
      g • τ := by
    apply AlgHom.ext
    intro a
    exact (AlgEquiv.restrictNormalHom_apply E g (j τ a)).trans
      (congrArg g (DFunLike.congr_fun ((normalClosure.algHomEquiv ℚ K ℂ).apply_symm_apply τ) a))
  exact (rowProduct_map A B j _ g he x).trans
    (congrArg (fun T => rowProduct A T id x) (MulAction.mem_stabilizer_iff.mp hg))

/-- The reflex norm on rational algebras. Its definition only uses the row,
so the source number field need not be CM. -/
def tensorNorm : A ⊗[ℚ] K →* A ⊗[ℚ] field B where
  toFun x := (exists_tensorNorm A B x).choose
  map_one' := mapTensor_injective A (field B).val
    ((exists_tensorNorm A B 1).choose_spec.trans (by rw [map_one, map_one]))
  map_mul' x y := mapTensor_injective A (field B).val (by
    rw [(exists_tensorNorm A B _).choose_spec, map_mul, map_mul,
      (exists_tensorNorm A B x).choose_spec, (exists_tensorNorm A B y).choose_spec])

theorem tensorNorm_val (x : A ⊗[ℚ] K) :
    mapTensor A (field B).val (tensorNorm A B x) = rowProduct A B id x :=
  (exists_tensorNorm A B x).choose_spec

theorem tensorNorm_at (i : Emb (field B)) (x : A ⊗[ℚ] K) :
    mapTensor A i (tensorNorm A B x) = rowProduct A (embEquiv B i).val id x := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq Aut (field B).val i
  rw [embEquiv_smul_val]
  change mapTensor A (g.toAlgHom.comp (field B).val) _ = _
  rw [← mapTensor_comp, tensorNorm_val]
  exact rowProduct_map A B id g.toAlgHom g (fun _ => rfl) x

end Tensor

variable (B : Row K)

/-- The actual idèle-valued norm, not merely a tuple of formal characters at
finite places. The tensor construction handles the restricted product condition. -/
def ideleNorm : IdeleGroup K →* IdeleGroup (field B) :=
  (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := field B)).toMonoidHom.comp
    ((Units.map (tensorNorm (AdeleRing (𝓞 ℚ) ℚ) B)).comp
      (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K)).symm.toMonoidHom)

private lemma finite_mapTensor {L : Type} [Field L] [NumberField L] (v : Place ℚ) (i : Emb L)
    (x : RelativeAdeleRing ℚ L) :
    mapTensor (v.adicCompletion ℚ) i (relativeAdeleFiniteComponent v x) =
      relativeAdeleFiniteComponent v (mapTensor (AdeleRing (𝓞 ℚ) ℚ) i x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [mapTensor, mapTensor, relativeAdeleFiniteComponent_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, relativeAdeleFiniteComponent_tmul]
    rfl

/-- The distinguished coordinate is exactly the original weight norm. -/
theorem ideleNorm_val (v : Place ℚ) (t : IdeleGroup K) :
    atEmbedding v (field B).val (component (field B) v (ideleNorm B t)) =
      weightNorm (indicator B) v t := by
  apply Units.ext
  simp only [component, ideleNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character, Units.coe_prod]
  let x := (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K)).symm t
  change mapTensor (v.adicCompletion ℚ) (field B).val
    (relativeAdeleFiniteComponent v (tensorNorm (AdeleRing (𝓞 ℚ) ℚ) B x.val)) = _
  rw [finite_mapTensor, tensorNorm_val]
  simp only [rowProduct, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ B
  · simp only [h, ite_true, indicator, zpow_one]
    exact (finite_mapTensor v τ x.val).symm
  · simp [indicator,h]

/-- Every other coordinate is the corresponding translate, with no choice
of a lift of the embedding in the statement. -/
theorem ideleNorm_at (i : Emb (field B)) (v : Place ℚ) (t : IdeleGroup K) :
    atEmbedding v i (component (field B) v (ideleNorm B t)) =
      weightNorm (indicator (embEquiv B i).val) v t := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq Aut (field B).val i
  rw [embEquiv_smul_val, ← tensorAut_atEmbedding, ideleNorm_val, tensorAut_weightNorm_indicator]

/-- In the usual type formula, the exponent at an embedding `g|K` for
coordinate `i` is one just when `g⁻¹ i` belongs to the inverse type. -/
theorem mem_coordinate_iff [Algebra K ℂ] (i : Emb (field B)) (g : Aut) :
    g • IsScalarTower.toAlgHom ℚ K ℂ ∈ (embEquiv B i).val ↔ g⁻¹ • i ∈ typeRow B := by
  simp only [typeRow, Set.mem_ofPred_eq, embEquiv_smul, Set.mem_inv_smul_set_iff]

#print axioms tensorNorm_at
#print axioms ideleNorm_val
#print axioms ideleNorm_at
#print axioms mem_coordinate_iff
end TorsionFields.Geometry.CMReflex
