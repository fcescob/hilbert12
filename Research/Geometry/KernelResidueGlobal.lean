import Research.Geometry.KernelResidueTuple
import Research.Geometry.KernelResidueLift
import Research.Geometry.KernelResidueDeep

/-! Lift an entire rational block through the exact global character kernel,
up to a power of its own residue characteristic. -/
noncomputable section
namespace TorsionFields.Geometry.KernelResidue
open NumberField IsDedekindDomain Filter ConductorPower Hilbert12 NyllBridge
open scoped Classical Valued

variable {K : Type} [Field K] [NumberField K] {v : Place ℚ} {u : IdeleGroup K}

private lemma descend_dvd (i : Emb K) {m : ℕ} (hm : m ≠ 0) {b : 𝓞 K}
    (h : (m : 𝓞 (D K)) ∣ jInt K i b - 1) : (m : 𝓞 K) ∣ b - 1 := by
  obtain ⟨x,hx⟩ := h
  let := (j K i).toRingHom.toAlgebra
  have hy : algebraMap K (D K) (((b : K)-1) / m) = (x : D K) := by
    rw [map_div₀,map_natCast,div_eq_iff (Nat.cast_ne_zero.mpr hm),map_sub,map_one,mul_comm]
    have he := congrArg (algebraMap (𝓞 (D K)) (D K)) hx
    rw [map_sub,map_one,map_mul,map_natCast] at he
    exact he
  have hi : IsIntegral ℤ (((b : K)-1) / m) :=
    isIntegral_algebraMap_iff.mp (by rw [hy]; exact x.isIntegral_coe)
  refine ⟨⟨_,hi⟩,RingOfIntegers.ext ?_⟩
  simp only [RingOfIntegers.coe_eq_algebraMap,map_sub,map_one]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)).symm

private lemma close_correction {w : Place K} {x b c : 𝓞 K} {α : Kˣ}
    (hx : ‖(u.2 w).val - algebraMap (𝓞 K) (w.adicCompletion K) x‖ < 1)
    (hb : b ∉ w.asIdeal) (hbc : b - x*c ∈ w.asIdeal) (hα : α.val = (c : K) / b) :
    ‖((IdeleGroup.principalIdele K α * u).2 w).val - 1‖ < 1 := by
  let r := algebraMap (𝓞 K) (w.adicCompletion K)
  have hb' : Valued.v (r b) = 1 := (w.valuedAdicCompletion_eq_valuation (K := K) b).trans
    (w.valuation_eq_one_iff_notMem.mpr hb)
  have hc' : Valued.v (r c) ≤ 1 := (w.valuedAdicCompletion_eq_valuation (K := K) c).trans_le
    ((w.valuation_of_algebraMap c).trans_le (w.intValuation_le_one _))
  have hb0 : r b ≠ 0 := by intro h; rw [h,map_zero] at hb'; exact zero_ne_one hb'
  have hsub : Valued.v (r (b - x*c)) < 1 := (w.valuedAdicCompletion_eq_valuation (K := K) _).trans_lt
    ((w.valuation_lt_one_iff_mem (K := K) _).mpr hbc)
  rw [map_sub,map_mul] at hsub
  change ‖algebraMap K (w.adicCompletion K) α.val * (u.2 w).val - 1‖ < 1
  rw [hα,map_div₀]
  change ‖r c / r b * (u.2 w).val - 1‖ < 1
  rw [div_mul_eq_mul_div,div_sub_one hb0,Valued.toNormedField.norm_lt_one_iff,
    map_div₀,hb',div_one]
  rw [show r c * (u.2 w).val - r b =
    r c * ((u.2 w).val - r x) + -(r b - r x * r c) by ring]
  apply Valued.v.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hc').trans_lt (Valued.toNormedField.norm_lt_one_iff.mp hx)
  · rwa [← Valued.toNormedField.norm_lt_one_iff,norm_neg,Valued.toNormedField.norm_lt_one_iff]

/-- The residue exponent is local; it is not the fixed denominator of the
rational projector. The two exponents will be coprime on almost all blocks. -/
theorem eventually_prime_correction (K : Type) [Field K] [NumberField K] :
    ∀ᶠ v : Place ℚ in cofinite, ∀ u ∈ blockKernel (allRows K) v, ∀ r : Modulus K,
      ∃ (N : ℕ) (α : Kˣ), IdeleGroup.principalIdele K α * u ^ (residueChar v ^ N) ∈
        RayClass.idelePrimeToModulusSubgroup (ideleModulus r) ∧
        ∀ n ∈ rowLattice (allRows K), principalWeight id n α = 1 := by
  filter_upwards [eventually_exists_lift K] with v hv u hu r
  let W := finitePlaceExtensionCentre v (chosenFinitePlaceExtension (L := D K) v)
  have hW : finitePlaceBelow (K := ℚ) W = v := finitePlaceBelow_finitePlaceExtensionCentre _ _
  obtain ⟨m,hm,hmv,hd⟩ := exists_deep_correction hu r
  obtain ⟨x,hx,z,hz,hB⟩ := exists_residue_tuple hW hu
  obtain ⟨α,b,c,hb,hc,ha,hpos,hker,hmod,haux⟩ := hv W hW x z (fun i => (hz i).symm) hB m hm hmv
  have he : (α⁻¹).val = (c : K) / b := by rw [Units.val_inv_eq_inv_val,ha,inv_div]
  have hpos' (τ : K →+* ℝ) : 0 < τ (α⁻¹ : Kˣ).val := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact inv_pos.mpr (hpos τ)
  let i : Emb K := IsAlgClosed.lift
  have hh (w : Place K) (hw : finitePlaceBelow (K := ℚ) w = v) :
      ‖((IdeleGroup.principalIdele K α⁻¹ * u).2 w).val - 1‖ < 1 := by
    apply close_correction (hx w hw) _ _ he
    · obtain ⟨k,rfl⟩ := SplitValuations.contract_surjective (j K).injective hW hw
      intro h
      have hm : Ideal.Quotient.mk W.asIdeal (jInt K k b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [(hmod k).2] at hm
      exact (mul_ne_zero (z k).ne_zero (hmod k).1) hm
    · apply (sub_mem_above_iff hW b (x*c)).mpr _ w hw
      intro k
      rw [map_mul,map_mul,← hz]
      exact (hmod k).2
  obtain ⟨N,hN⟩ := hd α⁻¹ c b hc hb he hpos' (descend_dvd i hm (haux i).2)
    (descend_dvd i hm (haux i).1) hh
  refine ⟨N,_,hN,fun n hn => ?_⟩
  rw [map_pow,map_inv,show principalWeight id n α = 1 from hker _ hn,inv_one,one_pow]

#print axioms eventually_prime_correction
end TorsionFields.Geometry.KernelResidue
