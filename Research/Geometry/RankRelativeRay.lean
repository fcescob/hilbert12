import Research.Geometry.RankRelativeMonomial
import Research.Geometry.RankRelativeContinuity
import Research.Geometry.UniversalRows

/-! Characters on the principal ray, with no splitting requirement on their
field of values. Only the normal closure of the base must split. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter ConductorPower Multiplicative
open scoped Classical Topology

variable {K D E F : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  [IsGalois ℚ D] [Field E] [NumberField E] [NormedField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
  {m : Modulus K} (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p) (hj : Function.Injective j)

private lemma comap_reindex_le {I J A : Type} [CommGroup A]
    (e : I ≃ J) (d : A →* (I → U p)) :
    let r := MulEquiv.arrowCongr e (MulEquiv.refl (U p))
    comap (r.toMonoidHom.comp d) (𝓝 1) ≤ comap d (𝓝 1) := by
  intro r
  let l := comap (r.toMonoidHom.comp d) (𝓝 1)
  have ht : Tendsto (r.toMonoidHom.comp d) l (𝓝 1) := tendsto_comap
  have hc : Continuous r.symm := continuous_pi fun i => continuous_apply (e i)
  apply map_le_iff_le_comap.mp
  simpa only [Function.comp_def,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,map_one] using! (hc.tendsto 1).comp ht

include ι hm hp hj in
omit [IsUltrametricDist F] in
theorem additive_relative_of_raySmall (ρ : E →+* F) (f : principalRayUnits m →* Multiplicative E)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ρ (f x).toAdd‖ < ε)) : f = 1 := by
  let e := Fintype.equivFin (Emb K)
  let r := MulEquiv.arrowCongr e (MulEquiv.refl (U p))
  have : Nonempty (Emb K) := ⟨IsAlgClosed.lift⟩
  apply additive_relative_eq_one hp Fintype.card_pos ι _
    (independent_rayConjugates m (j ∘ e.symm) (hj.comp e.symm.injective))
    (r.toMonoidHom.comp (rayTuple ι j hm)) (fun α l => rayTuple_apply ι j hm α (e.symm l)) ρ
  let g := ρ.toAddMonoidHom.toMultiplicative.comp f
  have ht := tendsto_relative_add_of_raySmall ι j hm hj g h
  exact ht.mono_left (comap_reindex_le e (rayTuple ι j hm))

omit [NumberField D] [NumberField E] [IsGalois ℚ D] in
private lemma independent_map {r k : ℕ} (e : D →+* E) {x : Fin r → Fin k → D}
    (h : Independent x) : Independent (fun i j => e (x i j)) := by
  refine ⟨fun i j => (map_ne_zero_iff e e.injective).mpr (h.ne_zero i j),fun a ha => ?_⟩
  apply h.eq_zero
  apply e.injective
  simpa only [map_prod,map_zpow₀,map_one] using ha

include hm hp hj in
omit [CharZero F] in
private theorem ray_monomial_over (ρ : E →+* F) (e : D →+* E)
    (he : ∀ x, ρ (e x) = algebraMap ℚ_[p] F (ι x)) (φ : principalRayUnits m →* Eˣ)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ρ (φ x).val - 1‖ < ε))
    (hb : ∀ x, ‖ρ (φ x).val - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ ∀ x : principalRayUnits m,
      ρ (φ x).val ^ b = algebraMap ℚ_[p] F (ι (principalWeight j n x.val).val) := by
  let u := Fintype.equivFin (Emb K)
  let r := MulEquiv.arrowCongr u (MulEquiv.refl (U p))
  let τ := fun i => rayConjugate m (j (u.symm i))
  let s := fun i => (Units.map e.toMonoidHom).comp (τ i)
  have ht := independent_rayConjugates m (j ∘ u.symm) (hj.comp u.symm.injective)
  obtain ⟨x,hx⟩ := ht 1
  let μ := (Units.map ρ.toMonoidHom).comp φ
  have hc := tendsto_relative_of_raySmall ι j hm hj μ h fun x =>
    (hb x).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have : Nonempty (Emb K) := ⟨IsAlgClosed.lift⟩
  obtain ⟨b,a,hb',ha⟩ := relative_monomial hp Fintype.card_pos ι ρ τ s ht
    ⟨x,independent_map e hx⟩ (r.toMonoidHom.comp (rayTuple ι j hm))
    (fun α l => rayTuple_apply ι j hm α (u.symm l))
    (fun α l => (he _).trans (congrArg (algebraMap ℚ_[p] F) (rayTuple_apply ι j hm α (u.symm l))))
    φ (hc.mono_left (comap_reindex_le u (rayTuple ι j hm))) hb
  refine ⟨b,a ∘ u,hb',fun z => ?_⟩
  have h' := ha z
  rw [← u.prod_comp] at h'
  rw [← map_pow,← Units.val_pow_eq_pow_val,h',Units.coe_prod,principalWeight_val]
  simp only [map_prod,Units.val_zpow_eq_zpow_val,map_zpow₀,Function.comp_apply]
  exact Finset.prod_congr rfl fun i _ => by
    change ρ (e (j (u.symm (u i)) z.val.val)) ^ _ = _
    rw [u.symm_apply_apply,he]

include hm hp hj in
/-- The coefficient field and the split field are joined inside the local
algebraic closure, rather than assuming a common completely split place. -/
theorem relative_ray_monomial (ρ : E →+* F) (φ : principalRayUnits m →* Eˣ)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ρ (φ x).val - 1‖ < ε))
    (hb : ∀ x, ‖ρ (φ x).val - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ ∀ x : principalRayUnits m,
      ρ (φ x).val ^ b = algebraMap ℚ_[p] F (ι (principalWeight j n x.val).val) := by
  let q := ((algebraMap ℚ_[p] F).comp ι).toRatAlgHom
  let t := ρ.toRatAlgHom
  let L : IntermediateField ℚ F := q.fieldRange ⊔ t.fieldRange
  have : FiniteDimensional ℚ q.fieldRange := q.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ t.fieldRange := t.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  have : NumberField L := NumberField.of_module_finite ℚ L
  let e : D →ₐ[ℚ] L := q.codRestrict L.toSubalgebra fun x =>
    (show q.fieldRange ≤ L from le_sup_left) ⟨x,rfl⟩
  let i : E →ₐ[ℚ] L := t.codRestrict L.toSubalgebra fun x =>
    (show t.fieldRange ≤ L from le_sup_right) ⟨x,rfl⟩
  exact ray_monomial_over ι j hm hp hj L.val.toRingHom e.toRingHom (fun _ => rfl)
    ((Units.map i.toMonoidHom).comp φ) h hb

#print axioms additive_relative_of_raySmall
#print axioms relative_ray_monomial
end TorsionFields.Geometry.RankTest
