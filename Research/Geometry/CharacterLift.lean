import Research.Geometry.CharacterLiftLocal
import Research.Geometry.PrincipalWeights
import Research.Geometry.RankKernel

/-! Rigidity on a signed ray, indexed by the embeddings of the base field. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {p : ℕ} [Fact p.Prime] {m : Modulus K}
  (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D) (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)})

/-- The diagonal map of the signed ray to the product of principal units above `p`. -/
def rayTuple : principalRayUnits m →* (Emb K → U p) :=
  let lift (α : principalRayUnits m) (τ : Emb K) :=
    exists_ray_principalUnit (ι.comp (j τ).toRingHom) hm (mem_principalRayUnits.mp α.property)
  MonoidHom.mk' (fun α τ => (lift α τ).choose) fun α β => by
    funext τ
    apply Subtype.ext
    apply Units.ext
    apply PadicInt.ext
    change (((lift (α * β) τ).choose.val.val : ℤ_[p]) : ℚ_[p]) =
      (((lift α τ).choose.val.val * (lift β τ).choose.val.val : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_mul, ← (lift (α * β) τ).choose_spec, ← (lift α τ).choose_spec,
      ← (lift β τ).choose_spec, principalRayUnits_mul_val, map_mul]

theorem rayTuple_apply (α : principalRayUnits m) (τ : Emb K) :
    ι (j τ α.val.val) = ((rayTuple ι j hm α τ).val.val : ℚ_[p]) :=
  (exists_ray_principalUnit (ι.comp (j τ).toRingHom) hm
    (mem_principalRayUnits.mp α.property)).choose_spec

private def rayConjugate (m : Modulus K) (σ : K →ₐ[ℚ] D) : principalRayUnits m →* Dˣ :=
  (Units.map σ.toMonoidHom).comp (principalRayUnits m).subtype

variable [IsGalois ℚ D]

private theorem independent_rayConjugates (m : Modulus K) {k : ℕ}
    (s : Fin k → K →ₐ[ℚ] D) (hs : Function.Injective s) (r : ℕ) :
    ∃ x : Fin r → principalRayUnits m,
      Independent (fun i l => (rayConjugate m (s l) (x i) : D)) := by
  obtain ⟨α, hα, h⟩ := exists_independent_conjugates s hs r m
  exact ⟨fun i => ⟨α i, hα i⟩, h⟩

/-- A continuous additive character with values in `D` on the signed ray
vanishes on the *whole* product, even at deeper ray levels. -/
theorem ray_add_character_eq_one (hp : 2 < p) (hj : Function.Injective j)
    (χ : (Emb K → U p) →* Multiplicative ℚ_[p]) (hχ : Continuous χ)
    (hval : ∀ α : principalRayUnits m, ∃ u : D, ι u = (χ (rayTuple ι j hm α)).toAdd) :
    χ = 1 := by
  let e := Fintype.equivFin (Emb K)
  let E := MulEquiv.arrowCongr e (MulEquiv.refl (U p))
  have hc : Continuous E.symm := continuous_pi fun τ => continuous_apply (e τ)
  have ht := add_character_eq_one hp ι _
    (independent_rayConjugates m (j ∘ e.symm) (hj.comp e.symm.injective))
    (E.toMonoidHom.comp (rayTuple ι j hm)) (fun α l => rayTuple_apply ι j hm α (e.symm l))
    (χ.comp E.symm.toMonoidHom) (hχ.comp hc) (fun α => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.symm_apply_apply] using hval α)
  apply MonoidHom.ext
  intro x
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.symm_apply_apply,
    MonoidHom.one_apply] using DFunLike.congr_fun ht (E x)

/-- Additively bundled form of the same vanishing theorem. -/
theorem ray_add_character_eq_zero (hp : 2 < p) (hj : Function.Injective j)
    (χ : Additive (Emb K → U p) →+ ℚ_[p]) (hχ : Continuous χ)
    (hval : ∀ α : principalRayUnits m, ∃ u : D, ι u = χ (Additive.ofMul (rayTuple ι j hm α))) :
    χ = 0 := by
  let ψ : (Emb K → U p) →* Multiplicative ℚ_[p] :=
    MonoidHom.mk' (fun z => Multiplicative.ofAdd (χ (Additive.ofMul z))) fun x y =>
      congrArg Multiplicative.ofAdd (map_add χ (Additive.ofMul x) (Additive.ofMul y))
  have hψ : Continuous ψ := continuous_ofAdd.comp (hχ.comp continuous_ofMul)
  have he := ray_add_character_eq_one ι j hm hp hj ψ hψ hval
  exact AddMonoidHom.ext fun x => congrArg Multiplicative.toAdd (DFunLike.congr_fun he x.toMul)

/-- A single denominator and integral row work for all generators in the ray. -/
theorem ray_character_monomial (hp : 2 < p) (hj : Function.Injective j)
    (χ : (Emb K → U p) →* U p) (hχ : Continuous χ)
    (hval : ∀ α : principalRayUnits m, ∃ u : D,
      ι u = ((χ (rayTuple ι j hm α)).val.val : ℚ_[p])) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ ∀ α : principalRayUnits m,
      ((χ (rayTuple ι j hm α)).val.val : ℚ_[p]) ^ b = ι (principalWeight j n α.val).val := by
  let e := Fintype.equivFin (Emb K)
  let E := MulEquiv.arrowCongr e (MulEquiv.refl (U p))
  have hc : Continuous E.symm := continuous_pi fun τ => continuous_apply (e τ)
  obtain ⟨b, a, hb, h⟩ := character_monomial hp ι _
    (independent_rayConjugates m (j ∘ e.symm) (hj.comp e.symm.injective))
    (E.toMonoidHom.comp (rayTuple ι j hm)) (fun α l => rayTuple_apply ι j hm α (e.symm l))
    (χ.comp E.symm.toMonoidHom) (hχ.comp hc) (fun α => by
      obtain ⟨u, hu⟩ := hval α
      have hu0 : u ≠ 0 := (map_ne_zero_iff ι ι.injective).mp (hu.symm ▸
        PadicInt.coe_ne_zero.mpr (χ (rayTuple ι j hm α)).val.ne_zero)
      refine ⟨Units.mk0 u hu0, ?_⟩
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.symm_apply_apply,
        Units.val_mk0] using hu)
  refine ⟨b, a ∘ e, hb, fun α => ?_⟩
  have hα := h α
  rw [← e.prod_comp] at hα
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.symm_apply_apply,
    Function.comp_apply, e.symm_apply_apply, principalWeight_val] using! hα

/-- Field-unit characters need no separate integrality or residue hypothesis. -/
theorem ray_qp_character_monomial (hp : 2 < p) (hj : Function.Injective j)
    (χ : (Emb K → U p) →* ℚ_[p]ˣ) (hχ : Continuous χ)
    (hval : ∀ α : principalRayUnits m, ∃ u : D, ι u = (χ (rayTuple ι j hm α)).val) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ ∀ α : principalRayUnits m,
      (χ (rayTuple ι j hm α)).val ^ b = ι (principalWeight j n α.val).val := by
  obtain ⟨ψ, hψ, he⟩ := lift_qp_character hp χ hχ
  obtain ⟨b, n, hb, h⟩ := ray_character_monomial ι j hm hp hj ψ hψ (fun α => by
    rw [he]
    exact hval α)
  exact ⟨b, n, hb, fun α => by rw [← he]; exact h α⟩

/-- Compatibility on powered ratios of ideals in the ray kernel supplies the
algebraicity test itself. Clearing the level gives a weight law on all returns
away from the modulus, not just on the principal ray. -/
theorem weightLaw_of_ray_character (hp : 2 < p) (hj : Function.Injective j)
    (θ : IdealCharacter K D) {r : ℕ} (hr : 0 < r)
    (χ : (Emb K → U p) →* ℚ_[p]ˣ) (hχ : Continuous χ)
    (hcompat : ∀ a c : PrimeTo m, idealClass m a = 1 → idealClass m c = 1 →
      ∀ α : principalRayUnits m, PrincipalRatio (awayId a) (awayId c) α.val →
      ι (θ.value (awayId a ^ r) / θ.value (awayId c ^ r)).val = (χ (rayTuple ι j hm α)).val) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ (θ.restrictAway m).WeightLaw j b n := by
  obtain ⟨b, n, hb, h⟩ := ray_qp_character_monomial ι j hm hp hj χ hχ fun α => by
    obtain ⟨a, c, hac, ha, hc⟩ := exists_principalRatio_of_ray (mem_principalRayUnits.mp α.property)
    exact ⟨_, hcompat a c ha hc α hac⟩
  have hl (a c : PrimeTo m) (ha : awayId a ∈ θ.domain) (hc : awayId c ∈ θ.domain)
      (ha' : idealClass m a = 1) (hc' : idealClass m c = 1) (α : Kˣ)
      (hac : PrincipalRatio (awayId a) (awayId c) α) (hα : RayCongruentOne m (α : K)) :
      (θ.value (awayId a) / θ.value (awayId c)) ^ (r * b) = principalWeight j n α := by
    apply Units.ext
    apply ι.injective
    rw [pow_mul, div_pow, ← θ.pow ha, ← θ.pow hc, Units.val_pow_eq_pow_val, map_pow,
      hcompat a c ha' hc' ⟨α, hα⟩ hac]
    exact h ⟨α, hα⟩
  obtain ⟨N, hN, hw⟩ := IdealCharacter.weightLaw_restrictAway_of_kernel m hl
  exact ⟨_, _, Nat.mul_pos (Nat.mul_pos hr hb) hN, hw⟩

#print axioms rayTuple_apply
#print axioms ray_add_character_eq_one
#print axioms ray_add_character_eq_zero
#print axioms ray_character_monomial
#print axioms ray_qp_character_monomial
#print axioms weightLaw_of_ray_character
end TorsionFields.Geometry.RankTest
