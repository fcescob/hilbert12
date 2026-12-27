import Research.Geometry.SplitComponentsPlaces
import Research.Geometry.SplitComponentsTensor
import Research.IntegralSeparation

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct

variable {K : Type} [Field K] [NumberField K]

/-- Insert a unit in the tensor block at one rational prime, using the relative
restricted product before passing to the ordinary idèle group of `K`. -/
theorem exists_single_component (v : Place ℚ) (x : (Local v K)ˣ) :
    ∃ t : IdeleGroup K, component K v t = x ∧ ∀ w : Place ℚ, w ≠ v → component K w t = 1 := by
  let d := relativeIdeleToLocalData (1 : RelativeIdeleGroup ℚ K)
  let a : RelativeLocalIdeleData (K := ℚ) (L := K) := {
    infinite := d.infinite
    finite := Function.update d.finite v x
    eventually_integral := fun i => by
      filter_upwards [Filter.eventually_cofinite_ne v, d.eventually_integral i] with w hw hi
      rw [Function.update_of_ne hw]
      exact hi
    eventually_inverse_integral := fun i => by
      filter_upwards [Filter.eventually_cofinite_ne v, d.eventually_inverse_integral i] with w hw hi
      rw [Function.update_of_ne hw]
      exact hi }
  let t := relativeIdeleBaseChangeMulEquiv (relativeIdeleOfLocalData a)
  have ht (w : Place ℚ) : component K w t = Function.update d.finite v x w := by
    rw [component, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    unfold t
    rw [MulEquiv.symm_apply_apply, relativeIdeleOfLocalData_finiteComponent]
  refine ⟨t, (ht v).trans (Function.update_self _ _ _), fun w hw => ?_⟩
  rw [ht, Function.update_of_ne hw]
  exact map_one (RelativeIdeleGroup.finiteComponent (K := ℚ) (L := K) w)

namespace SplitComponents
variable {A : Type} [Field A] [Algebra ℚ A]
    {D : IntermediateField ℚ ℂ} [FiniteDimensional ℚ D] [Normal ℚ D]

/-- The coordinates of the split normal extension are exhausted by complex
translates of a single embedding in the completion. -/
private theorem eq_one_iff_all_coordinates (j : D →ₐ[ℚ] A) (y : (A ⊗[ℚ] D)ˣ) :
    y = 1 ↔ ∀ g : Aut, evalUnit (j.comp (g⁻¹.restrictNormal D).toAlgHom) y = 1 := by
  constructor
  · rintro rfl g
    exact map_one _
  intro h
  let : IsGalois ℚ D := IsGalois.mk
  let f (σ : Gal(D/ℚ)) := j.comp σ.toAlgHom
  have hf : Function.Injective f := by
    intro σ τ he
    exact AlgEquiv.ext fun z => j.injective (DFunLike.congr_fun he z)
  have hc : Fintype.card Gal(D/ℚ) = Module.finrank ℚ D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  apply (evalUnit_bijective f hf hc).injective
  funext σ
  obtain ⟨g,hg⟩ := exists_complex_aut_between D.val (D.val.comp σ.toAlgHom)
  have he : g.restrictNormal D = σ := by
    apply AlgEquiv.ext
    intro z
    apply Subtype.ext
    rw [AlgEquiv.restrictNormal_apply]
    exact hg z
  simpa only [inv_inv, he, map_one, f] using h g⁻¹

variable {G : Type} [CommGroup G]

/-- Over the normal closure the different local coordinates of a monomial are
exactly the cyclic characters of all the translated weights. -/
private theorem tensor_character_iff (j : D →ₐ[ℚ] A) (c : G →* Aˣ) (hc : Function.Injective c)
    (s : Emb K → K →ₐ[ℚ] D) (hs : ∀ τ, D.val.comp (s τ) = τ)
    (a : Emb K → G) (x : (A ⊗[ℚ] K)ˣ) (hx : ∀ τ, evalUnit (j.comp (s τ)) x = c (a τ))
    (n : Emb K → ℤ) :
    character (fun τ => pushUnit A τ x) n = 1 ↔
      ∀ g : Aut, character a (fun τ => n (g • τ)) = 1 := by
  let z (τ : Emb K) := pushUnit A (s τ) x
  have hpush : (fun τ : Emb K => pushUnit A τ x) = pushUnit A D.val ∘ z := by
    funext τ
    rw [Function.comp_apply, show z τ = pushUnit A (s τ) x from rfl, pushUnit_comp, hs]
  rw [hpush, character_map, map_eq_one_iff _ (pushUnit_injective _), eq_one_iff_all_coordinates j]
  refine forall_congr' fun g => ?_
  have hcomp (τ : Emb K) : (g⁻¹.restrictNormal D).toAlgHom.comp (s (g • τ)) = s τ := by
    apply AlgHom.ext
    intro t
    apply D.val.injective
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    change (↑((g⁻¹.restrictNormal D) (s (g • τ) t)) : ℂ) = D.val (s τ t)
    rw [AlgEquiv.restrictNormal_apply]
    change g⁻¹ ((D.val.comp (s (g • τ))) t) = (D.val.comp (s τ)) t
    rw [hs, hs, emb_smul_apply]
    exact g.symm_apply_apply _
  rw [← character_map, ← map_eq_one_iff c hc, ← character_map]
  apply iff_of_eq
  apply congrArg (· = 1)
  symm
  refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun τ => ?_
  simp only [Function.comp_apply, MulAction.toPerm_apply, z, evalUnit_pushUnit,
    AlgHom.comp_assoc, hcomp, hx]

end SplitComponents

open SplitComponents in
/-- Infinitely many rational places realize every tuple of cyclic exponents by a
single-place idèle. Vanishing in the *whole* local tensor block tests all Galois
translates simultaneously, not just the coordinate of the chosen embedding. -/
theorem infinite_split_components (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 < m) :
    Set.Infinite {v : Place ℚ | ∀ a : Emb K → Multiplicative (ZMod m),
      ∃ t : IdeleGroup K, (∀ w : Place ℚ, w ≠ v → component K w t = 1) ∧
        ∀ n : Emb K → ℤ, weightNorm n v t = 1 ↔
          ∀ g : Aut, character a (fun τ => n (g • τ)) = 1} := by
  let : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  let D := normalClosure ℚ K ℂ
  let : IsNormalClosure ℚ K D := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  let : Normal ℚ D := IsNormalClosure.normal (K := K)
  let s := (normalClosure.algHomEquiv ℚ K ℂ).symm
  have hs (τ : Emb K) : D.val.comp (s τ) = τ := s.symm_apply_apply τ
  refine (infinite_places_with_cyclic_embedding D m).mono ?_
  rintro v ⟨⟨j⟩, c, hc⟩ a
  let f (τ : Emb K) := j.comp (s τ)
  have hf : Function.Injective f := by
    intro σ τ he
    exact s.injective (AlgHom.ext fun z => j.injective (DFunLike.congr_fun he z))
  obtain ⟨x,hx⟩ := (evalUnit_bijective f hf (AlgHom.card ℚ K ℂ)).surjective (c ∘ a)
  obtain ⟨t,ht,ht'⟩ := exists_single_component v x
  refine ⟨t, ht', fun n => ?_⟩
  change character (fun τ => atEmbedding v τ (component K v t)) n = 1 ↔ _
  rw [ht]
  exact tensor_character_iff j c hc s hs a x (congrFun hx) n

#print axioms infinite_split_components
end TorsionFields.Geometry
