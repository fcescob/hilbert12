import Research.SplitRadicands
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.PrimesCongruentOne
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitPrimes

/-! Totally real Galois fields of prescribed degree and independent negative square classes. -/

namespace TorsionFields.Geometry
open NumberField IntermediateField Module IsDedekindDomain Rigidity.CM
open scoped Classical Pointwise IsMulCommutative

/-- The maximal real subfield of a prime cyclotomic field has a cyclic Galois group.
Taking its subgroup of `g`-th powers gives the desired index. -/
theorem exists_totallyReal_galois {g : ℕ} (hg : 0 < g) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F)
      (_ : IsGalois ℚ F), finrank ℚ F = g := by
  obtain ⟨p, hp, hp2, hmod⟩ := Nat.exists_prime_gt_modEq_one 2 (k := 2 * g) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  let E := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ E := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {p} ℚ E
  have : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {p}) ⟨p, rfl, hp2⟩
  let M := maximalRealSubfield E
  have : IsAbelianGalois ℚ M := IsAbelianGalois.tower_bot ℚ M E
  have : IsCyclic Gal(E/ℚ) := by
    let e := (IsCyclotomicExtension.Rat.galEquivZMod p E).symm
    exact isCyclic_of_surjective e e.surjective
  have : IsCyclic Gal(M/ℚ) := isCyclic_of_surjective
    (AlgEquiv.restrictNormalHom M (K₁ := E) (F := ℚ)) (AlgEquiv.restrictNormalHom_surjective E)
  have hdeg : 2 * finrank ℚ M = p - 1 := by
    rw [mul_comm, ← Algebra.IsQuadraticExtension.finrank_eq_two M E, finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank p E, Nat.totient_prime hp]
  have hdiv : g ∣ Nat.card Gal(M/ℚ) := by
    rw [IsGalois.card_aut_eq_finrank]
    apply Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
    rw [hdeg]
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
  let H := (powMonoidHom g : Gal(M/ℚ) →* Gal(M/ℚ)).range
  refine ⟨fixedField H, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  exact (IsCyclic.index_powMonoidHom_range _ _).trans (Nat.gcd_eq_right hdiv)

variable {F : Type} [Field F] [NumberField F]

private theorem exists_free_prime (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ W : HeightOneSpectrum (𝓞 F), ∀ σ : Gal(F/ℚ), σ • W.asIdeal = W.asIdeal → σ = 1 := by
  obtain ⟨q, _, hs⟩ := AlgebraicNumberTheory.PrimeSelection.exists_completelySplitPrime_not_mem F ∅
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q
  let w := chosenFinitePlaceExtension (L := F) v
  let W := finitePlaceExtensionCentre v w
  let := finitePlaceMulAction ℚ F
  have hstab : MulAction.stabilizer Gal(F/ℚ) W = ⊥ :=
    (finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot v w).mp hs
  refine ⟨W, fun σ hσ => ?_⟩
  have hmem : σ ∈ MulAction.stabilizer Gal(F/ℚ) W := by
    change finitePlaceEquiv ℚ F σ W = W
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal]
    exact hσ
  rwa [hstab, Subgroup.mem_bot] at hmem

/-- Avoiding all the other primes and the square of this one is a single
application of prime avoidance: only one of the forbidden ideals is not prime. -/
private theorem exists_single_order (W : HeightOneSpectrum (𝓞 F))
    (hfree : ∀ σ : Gal(F/ℚ), σ • W.asIdeal = W.asIdeal → σ = 1) :
    ∃ x : 𝓞 F, x ∈ W.asIdeal ∧ x ∉ W.asIdeal ^ 2 ∧
      ∀ σ : Gal(F/ℚ), σ ≠ 1 → σ • x ∉ W.asIdeal := by
  let J := fun σ : Gal(F/ℚ) => if σ = 1 then W.asIdeal ^ 2 else σ⁻¹ • W.asIdeal
  have hp (σ : Gal(F/ℚ)) (_ : σ ∈ Set.univ) (hne : σ ≠ 1) (_ : σ ≠ 1) : (J σ).IsPrime := by
    rw [show J σ = σ⁻¹ • W.asIdeal from ite_eq_right hne]
    infer_instance
  have hh : ¬ (W.asIdeal : Set (𝓞 F)) ⊆ ⋃ σ ∈ Set.univ, (J σ : Set (𝓞 F)) := by
    rw [Ideal.subset_union_prime_finite Set.finite_univ 1 1 hp]
    rintro ⟨σ, hσ, hle⟩
    by_cases h : σ = 1
    · have hlt : W.asIdeal ^ 2 < W.asIdeal := by simpa using Ideal.pow_succ_lt_pow W.ne_bot 1
      exact hlt.not_ge (by simpa [J, h] using hle)
    · have he := W.isMaximal.eq_of_le (hp σ hσ h h).ne_top hle
      rw [show J σ = σ⁻¹ • W.asIdeal from ite_eq_right h] at he
      exact h (inv_eq_one.mp (hfree _ he.symm))
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hh
  have hnot (σ : Gal(F/ℚ)) : x ∉ J σ := fun h =>
    hout (Set.mem_iUnion₂.mpr ⟨σ, Set.mem_univ _, h⟩)
  refine ⟨x, hx, by simpa [J] using hnot 1, fun σ hσ => ?_⟩
  simpa only [J, ite_eq_right hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] using hnot σ

omit [NumberField F] in
private theorem square_mem_sq (W : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F}
    (hx : x ∈ W.asIdeal) (hs : IsSquare (x : F)) : x ∈ W.asIdeal ^ 2 := by
  obtain ⟨y, hy⟩ := hs.exists_sq _
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide) (hy ▸ x.prop)
  let z : 𝓞 F := ⟨y, hi⟩
  have he : x = z ^ 2 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hy)
  rw [he] at hx ⊢
  exact Ideal.pow_mem_pow (W.isPrime.mem_of_pow_mem 2 hx) 2

/-- Moving a selected factor back to the identity conjugate gives a product
in the prime but not in its square. -/
private theorem independent_of_single_order (W : HeightOneSpectrum (𝓞 F)) {a : 𝓞 F}
    (ha : a ∈ W.asIdeal) (ha2 : a ∉ W.asIdeal ^ 2)
    (hoff : ∀ σ : Gal(F/ℚ), σ ≠ 1 → σ • a ∉ W.asIdeal) :
    IndependentRadicands (fun σ : Gal(F/ℚ) => σ (a : F)) := by
  rintro s ⟨σ, hσ⟩ hs
  let b := fun τ : Gal(F/ℚ) => (σ⁻¹ * τ) • a
  have hsq : IsSquare (↑(∏ τ ∈ s, b τ) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_prod]
    have h := hs.map σ⁻¹
    rw [map_prod] at h
    exact h
  have hb : b σ = a := by simp [b]
  rw [← Finset.mul_prod_erase s b hσ, hb] at hsq
  have hmem := square_mem_sq W (W.asIdeal.mul_mem_right _ ha) hsq
  obtain ⟨τ, hτ, ht⟩ := Ideal.IsPrime.prod_mem_iff.mp
    (Ideal.mem_prime_of_mul_mem_pow W.ne_bot (i := 1) ha2 hmem)
  exact hoff _ (fun h => (Finset.mem_erase.mp hτ).1 (inv_mul_eq_one.mp h).symm) ht

/-- In a Galois number field, the negative conjugates of some totally positive
integer represent independent square classes. -/
theorem exists_totallyPositive_independentRadicands (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] : ∃ a : F, (∀ τ : F →+* ℝ, 0 < τ a) ∧
      IndependentRadicands (fun σ : Gal(F/ℚ) => σ (-a)) := by
  obtain ⟨W, hfree⟩ := exists_free_prime F
  obtain ⟨x, hx, hx2, hoff⟩ := exists_single_order W hfree
  let n := Ideal.absNorm W.asIdeal
  have hn : 0 < n := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp W.ne_bot)
  -- This correction is zero modulo the square of every prime in the orbit.
  let c := (x ^ 2 + 1) * (n : 𝓞 F) ^ 2
  have hc : c ∈ W.asIdeal ^ 2 :=
    (W.asIdeal ^ 2).mul_mem_left _ (Ideal.pow_mem_pow W.asIdeal.absNorm_mem 2)
  refine ⟨↑(x + c), fun τ => ?_, independent_of_single_order W (a := -(x + c)) ?_ ?_ ?_⟩
  · simp only [c, map_add, map_mul, map_one, map_natCast, map_pow]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    let y := τ (algebraMap (𝓞 F) F x)
    have h : 0 ≤ (y ^ 2 + 1) * ((n : ℝ) ^ 2 - 1) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith [sq_nonneg (2 * y + 1)]
  · exact W.asIdeal.neg_mem_iff.mpr (W.asIdeal.add_mem hx (Ideal.pow_le_self (by decide : 2 ≠ 0) hc))
  · rwa [Ideal.neg_mem_iff, Ideal.add_mem_iff_left _ hc]
  · intro σ hσ
    have hcσ : σ • c ∈ W.asIdeal := by
      have he : σ • (n : 𝓞 F) = (n : 𝓞 F) :=
        map_natCast (MulSemiringAction.toRingHom Gal(F/ℚ) (𝓞 F) σ) n
      unfold c
      rw [smul_mul', smul_pow', he]
      exact W.asIdeal.mul_mem_left _ (W.isPrime.pow_mem_iff_mem 2 (by decide) |>.mpr
        W.asIdeal.absNorm_mem)
    rw [smul_neg, smul_add, Ideal.neg_mem_iff, Ideal.add_mem_iff_left _ hcσ]
    exact hoff σ hσ

/-- Totally real seeds for CM fields with independent sign changes, in every degree. -/
theorem exists_realSeed {g : ℕ} (hg : 0 < g) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : IsGalois ℚ F),
      finrank ℚ F = g ∧ ∃ a : F, (∀ τ : F →+* ℝ, 0 < τ a) ∧
        IndependentRadicands (fun σ : Gal(F/ℚ) => σ (-a)) := by
  obtain ⟨F, _, _, _, _, hdeg⟩ := exists_totallyReal_galois hg
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    exists_totallyPositive_independentRadicands F⟩

#print axioms exists_realSeed

end TorsionFields.Geometry
