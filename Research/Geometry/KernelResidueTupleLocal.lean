import Research.Geometry.SplitValuationsPlaces
import Research.Geometry.CMResidues

noncomputable section
namespace TorsionFields.Geometry.KernelResidue

open DiagonalKernel SplitValuations IsDedekindDomain HeightOneSpectrum NumberField
open TorsionFields.Rigidity.CM
open scoped Classical TensorProduct Valued

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {v : Place ℚ} {u : IdeleGroup K}

private lemma value_integer (w : Place K) (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (w.adicCompletion K) a) = w.intValuation a :=
  (w.valuedAdicCompletion_eq_valuation (K := K) a).trans (w.valuation_of_algebraMap a)

/-- A single integral representative for all completions above one rational prime.
The CRT modulus is the norm of the base prime, so this does not require unramifiedness. -/
theorem exists_representative (v : Place ℚ) (hu : u ∈ IdeleGroup.integralAtFinitePlaces) :
    ∃ x : 𝓞 K, ∀ w : Place K, finitePlaceBelow (K := ℚ) w = v →
      ‖(u.2 w).val - algebraMap (𝓞 K) (w.adicCompletion K) x‖ < 1 := by
  have hint : CMModel.Integral u.2 := .of_mem_integralSubgroup hu
  have hn := (Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩).ne'
  obtain ⟨x, hx⟩ := hint.exists_representative hn
  refine ⟨x, fun w hw ↦ Valued.toNormedField.norm_lt_one_iff.mpr ((hx w).trans_lt ?_)⟩
  have hm : (v.asIdeal.absNorm : 𝓞 ℚ) ∈ (finitePlaceBelow (K := ℚ) w).asIdeal :=
    hw.symm ▸ v.asIdeal.absNorm_mem
  change algebraMap (𝓞 ℚ) (𝓞 K) (v.asIdeal.absNorm : 𝓞 ℚ) ∈ w.asIdeal at hm
  rw [map_natCast] at hm
  simpa only [map_natCast] using (value_integer w _).trans_lt
    ((w.intValuation_lt_one_iff_mem _).mpr hm)

/-- Products of integral approximants remain congruent to the products they approximate. -/
private lemma prod_close {ι : Type} {W : Place E} (s : Finset ι)
    (f : ι → W.adicCompletion E) (g : ι → 𝓞 E)
    (h : ∀ i, Valued.v (f i - algebraMap (𝓞 E) (W.adicCompletion E) (g i)) < 1) :
    Valued.v ((∏ i ∈ s, f i) - algebraMap (𝓞 E) (W.adicCompletion E) (∏ i ∈ s, g i)) < 1 := by
  let r := algebraMap (𝓞 E) (W.adicCompletion E)
  have hle (i : ι) : Valued.v (f i) ≤ 1 := by
    have hi := (value_integer W (g i)).trans_le (W.intValuation_le_one _)
    simpa only [sub_add_cancel] using Valued.v.map_add_le (h i).le hi
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul]
    let x := ∏ j ∈ t, f j
    let y := r (∏ j ∈ t, g j)
    change Valued.v (f i * x - r (g i) * y) < 1
    have hy : Valued.v y ≤ 1 := (value_integer W _).trans_le (W.intValuation_le_one _)
    rw [show f i * x - r (g i) * y = f i * (x - y) + (f i - r (g i)) * y by ring]
    apply Valued.v.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hle i)).trans_lt ih
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hy).trans_lt (h i)

/-- Projection of the tensor component via one embedding is close to the image of
an integral representative. Use topological nilpotence to compare the two differently
normalized absolute values. -/
private lemma projection_close (σ : K →ₐ[ℚ] E) (W : Above E v) {x : 𝓞 K}
    (hx : ∀ w : Place K, finitePlaceBelow (K := ℚ) w = v →
      ‖(u.2 w).val - algebraMap (𝓞 K) (w.adicCompletion K) x‖ < 1) :
    Valued.v (projection v W (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) σ
        (component K v u).val) - algebraMap (𝓞 E) (W.val.adicCompletion E)
        (RingOfIntegers.mapRingHom σ.toRingHom x)) < 1 := by
  let : Algebra K E := σ.toRingHom.toAlgebra
  let w : Above K v := ⟨contract σ W.val, (below_contract _ _).trans W.property⟩
  let f := finitePlaceAdicCompletionMap K E w.val ⟨W.val, rfl⟩
  have hf : Continuous f := finitePlaceAdicCompletionMap_continuous K E w.val ⟨W.val, rfl⟩
  have he : f (u.2 w.val).val = projection v W
      (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) σ (component K v u).val) := by
    rw [← component_block v u w]
    change f (projection v w (component K v u).val) = _
    induction (component K v u).val using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul a b =>
      rw [projection_tmul, map_mul, Algebra.TensorProduct.map_tmul, projection_tmul,
        AlgHom.id_apply, finitePlaceAdicCompletionMap_comp ℚ E v w.val W.val w.property rfl W.property]
      exact congrArg (_ * ·) (finitePlaceAdicCompletionMap_coe K E w.val ⟨W.val,rfl⟩ b)
  have hi : f (algebraMap (𝓞 K) (w.val.adicCompletion K) x) =
      algebraMap (𝓞 E) (W.val.adicCompletion E) (RingOfIntegers.mapRingHom σ.toRingHom x) :=
    finitePlaceAdicCompletionMap_coe K E w.val ⟨W.val, rfl⟩ (x : K)
  rw [← he, ← hi, ← map_sub, ← Valued.toNormedField.norm_lt_one_iff,
    ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa only [Function.comp_def, map_pow, map_zero] using
    (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hx w.val w.property))

/-- Read a row relation on a unit idèle in the residue field of a common splitting
field, with no restriction on the decomposition or inertia groups. -/
theorem prod_residue_eq_one (e : Emb E) (ι : Emb K → K →ₐ[ℚ] E)
    (hι : ∀ i, e.comp (ι i) = i) {W : Place E} (hW : finitePlaceBelow (K := ℚ) W = v)
    {B : Row K} (hu : ∀ q : Place ℚ, weightNorm (indicator B) q u = 1) {x : 𝓞 K}
    (hx : ∀ w : Place K, finitePlaceBelow (K := ℚ) w = v →
      ‖(u.2 w).val - algebraMap (𝓞 K) (w.adicCompletion K) x‖ < 1) :
    ∏ i ∈ Finset.univ.filter (· ∈ B), Ideal.Quotient.mk W.asIdeal
      (RingOfIntegers.mapRingHom (ι i).toRingHom x) = 1 := by
  obtain ⟨a, ha, he⟩ := exists_localRow_eq e ι hι (B := B) (u := u) (b := 1)
    (fun q ↦ (hu q).trans (map_one _).symm)
  have ha' : a = 1 := Units.map_injective (f := e.toMonoidHom) e.injective
    (ha.trans (map_one _).symm)
  subst a
  let V : Above E v := ⟨W, hW⟩
  let f (i : Emb K) := projection v V (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ))
    (ι i) (component K v u).val)
  let g (i : Emb K) := RingOfIntegers.mapRingHom (ι i).toRingHom x
  let s := Finset.univ.filter (· ∈ B)
  have hprod : ∏ i ∈ s, f i = 1 := by
    have hp := congrArg (projection v V) (he v)
    simpa only [s, f, localRow, MonoidHom.coe_mk, OneHom.coe_mk, map_prod,
      apply_ite (projection v V), map_one, projection_tmul_one, Units.val_one, Finset.prod_filter] using hp
  have hc := prod_close (W := W) s f g (fun i ↦ projection_close (ι i) V hx)
  rw [hprod, Valuation.map_sub_swap, ← map_one (algebraMap (𝓞 E) (W.adicCompletion E)),
    ← map_sub, value_integer, intValuation_lt_one_iff_mem] at hc
  change ∏ i ∈ s, Ideal.Quotient.mk W.asIdeal (g i) = 1
  rw [← map_prod, ← map_one (Ideal.Quotient.mk W.asIdeal), Ideal.Quotient.eq]
  exact hc

#print axioms exists_representative
#print axioms prod_residue_eq_one

end TorsionFields.Geometry.KernelResidue
