import Research.Geometry.DiagonalKernelDescent

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM Filter
open scoped Classical TensorProduct NumberField Pointwise Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {B : Row K}

namespace DiagonalKernel

private lemma half_pair (hB : HalfRow B) (g : Aut) :
    indicator (g • B) + indicator ((cc * g) • B) = indicator (Set.univ : Row K) := by
  have hc : cc⁻¹ = cc := inv_eq_of_mul_eq_one_left cc_mul
  funext τ
  have hp := (hB g⁻¹).pair (g⁻¹ • τ)
  simpa only [Pi.add_apply, indicator, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_univ, ite_true,
    mul_inv_rev, hc, MulAut.conj_apply, inv_inv, mul_smul, smul_inv_smul] using hp

private lemma pair_eq (hB : B = Set.univ ∨ HalfRow B) (g : Aut) :
    indicator (g • B) + indicator ((cc * g) • B) = indicator B + indicator (cc • B) := by
  rcases hB with rfl | hB
  · simp only [Set.smul_set_univ]
  · rw [half_pair hB]
    simpa only [one_smul,mul_one] using (half_pair hB 1).symm

/-- The two conjugate factors multiply to the same value after every automorphism.
This uses all the conjugates of complex conjugation, not just the original pair. -/
lemma witness_norm_conjugate (hB : B = Set.univ ∨ HalfRow B) {u : IdeleGroup K} {b : ℂˣ}
    (hb : ∀ v, weightNorm (indicator B) v u = diag v b) (g : Aut) : ‖g b.val‖ = ‖b.val‖ := by
  let v := RayClass.rationalPrime ⟨2,Nat.prime_two⟩
  have he (σ : Aut) : weightNorm (indicator (σ • B)) v u =
      diag v (Units.map σ.toAlgHom.toMonoidHom b) := by
    rw [← tensorAut_weightNorm_indicator, hb, tensorAut_diag]
  have hp : Units.map g.toAlgHom.toMonoidHom b * Units.map (cc * g).toAlgHom.toMonoidHom b =
      b * Units.map cc.toAlgHom.toMonoidHom b := by
    apply diag_injective v
    rw [map_mul, map_mul, ← he, ← he, ← he cc, ← hb, ← weightNorm_add,
      ← weightNorm_add, pair_eq hB]
  have hn := congrArg (fun z : ℂˣ => ‖z.val‖) hp
  change ‖g b.val * starRingEnd ℂ (g b.val)‖ = ‖b.val * starRingEnd ℂ b.val‖ at hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, ← sq, ← sq] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp hn

lemma integral_witness (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    (hB : B = Set.univ ∨ HalfRow B) {u : IdeleGroup K} (hu : u ∈ IdeleGroup.integralAtFinitePlaces)
    {a : Eˣ} (ha : ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a.val) :
    IsIntegral ℤ a.val ∧ ∀ φ : E →+* ℂ, ‖φ a.val‖ = 1 := by
  have hconj (φ : Emb E) : ‖φ a.val‖ = ‖i a.val‖ := by
    obtain ⟨g,hg⟩ := exists_complex_aut_between i φ
    rw [← hg]
    exact witness_norm_conjugate hB (localRow_to_weightNorm i j hj ha) g
  obtain ⟨ε,hε⟩ := localRow_integral_unit j B hu ha
  have hint : IsIntegral ℤ a.val := by
    rw [← hε]
    exact ε.val.isIntegral_coe
  have habs : |Algebra.norm ℚ a.val| = 1 := by
    rw [← hε]
    exact NumberField.Units.norm E ε
  have hnorm : ‖algebraMap ℚ ℂ (Algebra.norm ℚ a.val)‖ = 1 := by
    change ‖(↑(Algebra.norm ℚ a.val) : ℂ)‖ = 1
    rw [Complex.norm_ratCast, ← Rat.cast_abs, habs, Rat.cast_one]
  rw [Algebra.norm_eq_prod_embeddings, norm_prod] at hnorm
  simp only [hconj, Finset.prod_const, Finset.card_univ] at hnorm
  have : Nonempty (Emb E) := ⟨i⟩
  have hi := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_pos (α := Emb E)).ne').mp hnorm
  exact ⟨hint, fun φ => (hconj φ.toRatAlgHom).trans hi⟩

private lemma witnesses_finite (E : Type) [Field E] [NumberField E] :
    {a : Eˣ | IsIntegral ℤ a.val ∧ ∀ φ : E →+* ℂ, ‖φ a.val‖ = 1}.Finite := by
  apply ((NumberField.Embeddings.finite_of_norm_le E ℂ 1).preimage Units.val_injective.injOn).subset
  exact fun a h => ⟨h.1,fun φ => (h.2 φ).le⟩

private lemma closed_of_integral_test (D : Subgroup (IdeleGroup K))
    (C : Set (IdeleGroup K)) (hc : IsClosed C) (hcd : C ⊆ D)
    (hdc : ∀ u ∈ D, u ∈ IdeleGroup.integralAtFinitePlaces → u ∈ C) :
    IsClosed (D : Set (IdeleGroup K)) := by
  rw [isClosed_iff_frequently]
  intro x hx
  have hu : ∀ᶠ y in 𝓝 x, y / x ∈ IdeleGroup.integralAtFinitePlaces := by
    have ho := RayClass.isOpen_ideleCongruenceSubgroup (RayClass.Modulus.narrowOfFinite
      (0 : RayClass.FiniteModulus K))
    exact (((continuous_id.div_const x).tendsto x).eventually
      (ho.eventually_mem (by simp only [id_eq,div_self',SetLike.mem_coe,Subgroup.one_mem]))).mono
      fun _ h => RayClass.narrowIdeleCongruenceSubgroup_zero_le_integral h
  obtain ⟨d,hd,hx'⟩ := (hx.and_eventually hu).exists
  have he : ∃ᶠ y in 𝓝 x, y / d ∈ C := by
    refine (hx.and_eventually hu).mono fun y hy => hdc _ (D.div_mem hy.1 hd) ?_
    rw [← div_div_div_cancel_right y d x]
    exact IdeleGroup.integralAtFinitePlaces.div_mem hy.2 hx'
  have h : x / d ∈ D := hcd (hc.mem_of_frequently_of_tendsto he ((continuous_id.div_const d).tendsto x))
  exact (div_mul_cancel x d) ▸ D.mul_mem h hd

lemma closed_with_splitting_field (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    (hB : B = Set.univ ∨ HalfRow B) : IsClosed (diagonal (indicator B) : Set (IdeleGroup K)) := by
  let s := {a : Eˣ | IsIntegral ℤ a.val ∧ ∀ φ : E →+* ℂ, ‖φ a.val‖ = 1}
  let C := fun a : Eˣ => {u | ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a.val}
  apply closed_of_integral_test _ (⋃ a ∈ s, C a)
  · exact (witnesses_finite E).isClosed_biUnion (fun a _ => isClosed_localRow_eq j B a.val)
  · intro u h
    obtain ⟨a,_,ha⟩ := Set.mem_iUnion₂.mp h
    exact ⟨_, localRow_to_weightNorm i j hj ha⟩
  · rintro u ⟨b,hb⟩ hu
    obtain ⟨a,_,ha⟩ := exists_localRow_eq i j hj hb
    exact Set.mem_iUnion₂.mpr ⟨a,integral_witness i j hj hB hu ha,ha⟩

lemma finite_with_splitting_field (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    (hB : B = Set.univ ∨ HalfRow B) :
    {b : ℂˣ | ∃ u ∈ IdeleGroup.integralAtFinitePlaces,
      ∀ v, weightNorm (indicator B) v u = diag v b}.Finite := by
  apply ((witnesses_finite E).image (Units.map i.toMonoidHom)).subset
  rintro b ⟨u,hu,hb⟩
  obtain ⟨a,rfl,ha⟩ := exists_localRow_eq i j hj hb
  exact ⟨a,integral_witness i j hj hB hu ha,rfl⟩

end DiagonalKernel

/-- On finite unit ideles the diagonal condition permits only finitely many global scalars. -/
theorem finite_diagonal_integral_values (hB : B = Set.univ ∨ HalfRow B) :
    {b : ℂˣ | ∃ u ∈ IdeleGroup.integralAtFinitePlaces,
      ∀ v, weightNorm (indicator B) v u = diag v b}.Finite := by
  let E := normalClosure ℚ K ℂ
  let : NumberField E := NumberField.of_module_finite ℚ E
  let e := normalClosure.algHomEquiv ℚ K ℂ
  exact DiagonalKernel.finite_with_splitting_field E.val e.symm (fun τ => e.apply_symm_apply τ) hB

/-- The tensor test is closed on the full idèle group, not only after taking a power. -/
theorem isClosed_diagonal (hB : B = Set.univ ∨ HalfRow B) :
    IsClosed (diagonal (indicator B) : Set (IdeleGroup K)) := by
  let E := normalClosure ℚ K ℂ
  let : NumberField E := NumberField.of_module_finite ℚ E
  let e := normalClosure.algHomEquiv ℚ K ℂ
  exact DiagonalKernel.closed_with_splitting_field E.val e.symm (fun τ => e.apply_symm_apply τ) hB

end TorsionFields.Geometry
