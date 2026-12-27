import Universal.ShortSupport
import SignedRay.Joint

noncomputable section
namespace TorsionFields.Budget
open Module NumberField IsDedekindDomain SignedRay SignedRay.Effective SignedRay.Support
open scoped Classical

private theorem short_large_factor {F : Type} [Field F] [NumberField F] {b D : ℕ}
    (hd : finrank ℚ F ≤ b) (hδ : delta F ≤ D) :
    ∃ B : ℕ, 0 < B ∧ B ≤ D ^ (Nat.clog 2 D + b) ∧
      ∀ W : ℕ, W ≠ 0 → B ∣ W → Large (places F W) := by
  obtain ⟨C, I, _, ht, hi, hb⟩ := short_support hd hδ
  refine ⟨∏ c ∈ C, Ideal.absNorm (I c).val,
    Finset.prod_pos (fun c _ => Ideal.absNorm_pos_of_nonZeroDivisors _), hb, ?_⟩
  intro W hw hB
  refine large_of_generators _ _ ht (fun c hc => ?_)
  rw [← hi c]
  exact supported_ideal (I c) hw ((Finset.dvd_prod_of_mem _ hc).trans hB)

variable (K : Type) {F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [FiniteDimensional K F] {m r : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} K F] {ζ : F}

/-- The degree and discriminant cutoffs for the auxiliary cyclotomic field. -/
theorem ray_cyclotomic_bounds (hζ : IsPrimitiveRoot ζ m) (hr : 2 ≤ r) (hm : m ≤ r) :
    finrank ℚ F ≤ finrank ℚ K * r ∧ delta F ≤ deltaBound K r := by
  have ha := (cyclotomic_rank K hζ).trans hm
  refine ⟨?_, (cyclotomic_delta K hζ).trans ?_⟩
  · rw [← finrank_mul_finrank ℚ K F]
    exact Nat.mul_le_mul_left _ ha
  · rw [← finrank_mul_finrank ℚ K F]
    exact cyclotomic_discr_arith hr finrank_pos (NeZero.pos m) hm finrank_pos ha (delta_pos K)

variable {K} [IsGalois K F]

/-- A single rational support covers the modulus, the small orders, the auxiliary
field and every fixed field of a cyclic subgroup. -/
theorem ray_support (f : Hilbert12.Modulus K) (hζ : IsPrimitiveRoot ζ m)
    (hr : 2 ≤ r) (hm : m ≤ r) :
    ∃ W : ℕ, 0 < W ∧ W ≤ supportBound K r f.finite.absNorm ∧ r.factorial ∣ W ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ f.finite → (W : 𝓞 K) ∈ v.asIdeal) ∧
      Large (places F W) ∧ FixedSupports K (places F W) := by
  obtain ⟨hd, hδ⟩ := ray_cyclotomic_bounds K hζ hr hm
  obtain ⟨a, ha, ha', hlarge⟩ := short_large_factor hd hδ
  let E (g : Gal(F/K)) := IntermediateField.fixedField (Subgroup.zpowers g)
  have h (g : Gal(F/K)) := short_large_factor
    ((degree_mono (E g) F).trans hd) ((delta_mono (E g) F).trans hδ)
  choose b hb hb' hfixed using h
  let D := deltaBound K r
  let t := Nat.clog 2 D + finrank ℚ K * r
  have hD : 0 < D := (delta_pos F).trans_le hδ
  have hc : Fintype.card Gal(F/K) ≤ r := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact (cyclotomic_rank K hζ).trans hm
  have hp : ∏ g, b g ≤ (D ^ t) ^ r := by
    refine (Finset.prod_le_prod (fun g _ => hb' g)).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (pow_pos hD _) hc
  have hprod : a * ∏ g, b g ≤ D ^ (2*r^2*t) := by
    refine (Nat.mul_le_mul ha' hp).trans ?_
    change D ^ t * (D ^ t) ^ r ≤ _
    rw [← pow_succ', ← pow_mul, Nat.mul_comm t]
    have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) r
    exact Nat.pow_le_pow_right hD (Nat.mul_le_mul_right t (by omega))
  have hf : 0 < f.finite.absNorm := Nat.pos_of_ne_zero (fun he =>
    f.finite_ne_bot (Ideal.absNorm_eq_zero_iff.mp he))
  let W := f.finite.absNorm * r.factorial * (a * ∏ g, b g)
  have hw : 0 < W := Nat.mul_pos (Nat.mul_pos hf (Nat.factorial_pos r))
    (Nat.mul_pos ha (Finset.prod_pos (fun g _ => hb g)))
  have hB : a * ∏ g, b g ∣ W := dvd_mul_left _ _
  refine ⟨W, hw, Nat.mul_le_mul_left _ hprod, (dvd_mul_left _ _).trans (dvd_mul_right _ _),
    ?_, hlarge W hw.ne' (dvd_of_mul_right_dvd hB), ?_⟩
  · intro v hv
    have hv' := (Ideal.dvd_iff_le.mp hv) (Ideal.absNorm_mem f.finite)
    unfold W
    rw [Nat.cast_mul, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ hv')
  · intro g
    refine ⟨places (E g) W, hfixed g W hw.ne' ?_, above_places (E g) F hw.ne'⟩
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)).trans (dvd_of_mul_left_dvd hB)

end TorsionFields.Budget
