import Research.Geometry.CMReflexNorm
import Research.Geometry.DiagonalKernelDescent

/-! Passage to finite idèles and intersection with the complex diagonal. -/
noncomputable section
namespace TorsionFields.Geometry.CMReflex
open NumberField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct

variable {K : Type} [Field K] [NumberField K]

/-- The rational-place blocks viewed under just one embedding already
determine the entire finite idèle. -/
lemma finite_eq_of_at (i : Emb K) {x y : IdeleGroup K}
    (h : ∀ v, atEmbedding v i (component K v x) = atEmbedding v i (component K v y)) :
    x.2 = y.2 := by
  have he (v : Place ℚ) : component K v x = component K v y :=
    Units.ext (mapTensor_injective (v.adicCompletion ℚ) i (congrArg Units.val (h v)))
  apply RestrictedProduct.ext
  intro w
  let v := finitePlaceBelow (K := ℚ) w
  let u : DiagonalKernel.Above K v := ⟨w,rfl⟩
  apply Units.ext
  exact (component_block v x u).symm.trans (by rw [he, component_block])

private lemma at_principal (i : Emb K) (a : Kˣ) (v : Place ℚ) :
    atEmbedding v i (component K v (IdeleGroup.principalIdele K a)) =
      diag v (Units.map i.toMonoidHom a) := by
  rw [← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ), component,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    RelativeIdeleGroup.finiteComponent_principalIdele]
  apply Units.ext
  exact Algebra.TensorProduct.map_tmul (AlgHom.id ℚ (v.adicCompletion ℚ)) i 1 a.val

/-- A common complex diagonal witness for a finite idèle is already in its
number field. This works even if the witness was supplied in a larger field. -/
theorem at_eq_diag_iff (i : Emb K) (x : IdeleGroup K) (b : ℂˣ) :
    (∀ v, atEmbedding v i (component K v x) = diag v b) ↔
      ∃ a : Kˣ, Units.map i.toMonoidHom a = b ∧ x.2 = (IdeleGroup.principalIdele K a).2 := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := i.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr i.injective)
    let v := RayClass.rationalPrime ⟨2,Nat.prime_two⟩
    let idv := LinearMap.id (R := ℚ) (M := v.adicCompletion ℚ)
    have he := congrArg Units.val (h v)
    change TensorProduct.map idv i.toLinearMap (component K v x).val =
      (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] b.val at he
    have ht := congrArg (TensorProduct.map idv f) he
    rw [TensorProduct.map_map, hf, TensorProduct.map_tmul] at ht
    have hx : (component K v x).val = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] f b.val := by
      simpa only [idv, LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_apply] using ht
    rw [hx, TensorProduct.map_tmul] at he
    have hb : i (f b.val) = b.val := Algebra.TensorProduct.includeRight_injective
      (R := ℚ) (A := v.adicCompletion ℚ) (B := ℂ) (algebraMap ℚ (v.adicCompletion ℚ)).injective he
    have hn : f b.val ≠ 0 := fun h₀ => b.ne_zero (hb.symm.trans (by rw [h₀,map_zero]))
    let a := Units.mk0 _ hn
    have ha : Units.map i.toMonoidHom a = b := Units.ext hb
    exact ⟨a,ha,finite_eq_of_at i fun w => by rw [h, at_principal, ha]⟩
  · rintro ⟨a,rfl,ha⟩ v
    rw [component_eq_of_finite_eq v (t := IdeleGroup.principalIdele K a) ha, at_principal]

variable (B : Row K)

/-- The homomorphism on finite idèles alone. -/
def finiteNorm : FiniteIdeleGroup K →* FiniteIdeleGroup (field B) where
  toFun t := (ideleNorm B (1,t)).2
  map_one' := congrArg Prod.snd (map_one (ideleNorm B))
  map_mul' t s := by
    rw [show ((1, t * s) : IdeleGroup K) = (1,t) * (1,s) by simp, map_mul]
    rfl

/-- The archimedean part of an input plays no role in the finite norm. -/
theorem ideleNorm_finite (t : IdeleGroup K) : (ideleNorm B t).2 = finiteNorm B t.2 := by
  change (ideleNorm B t).2 = (ideleNorm B (1,t.2)).2
  apply finite_eq_of_at (field B).val
  intro v
  rw [ideleNorm_val, ideleNorm_val]
  have he : component K v t = component K v (1,t.2) := component_eq_of_finite_eq v rfl
  simp only [weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, he]

/-- For the reflex norm, the existential complex diagonal test is exactly
membership in the ordinary principal finite idèles of the reflex field. -/
theorem mem_diagonal_iff (t : IdeleGroup K) :
    t ∈ diagonal (indicator B) ↔ ∃ a : (field B)ˣ,
      finiteNorm B t.2 = (IdeleGroup.principalIdele (field B) a).2 := by
  change (∃ b, ∀ v, weightNorm (indicator B) v t = diag v b) ↔ _
  simp only [← ideleNorm_val, at_eq_diag_iff, ideleNorm_finite]
  exact ⟨fun ⟨_,a,_,h⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨_,a,rfl,h⟩⟩

#print axioms at_eq_diag_iff
#print axioms ideleNorm_finite
#print axioms mem_diagonal_iff
end TorsionFields.Geometry.CMReflex
