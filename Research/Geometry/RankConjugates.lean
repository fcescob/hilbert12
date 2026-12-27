import Research.Geometry.RankData
import DivisionPoints.RayGroup.Density
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitPrimes

/-! Independent conjugates of elements in a signed principal ray. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open NumberField IsDedekindDomain Hilbert12 Hilbert12.NyllBridge DivisionPoints.RayGroup
open scoped Classical Pointwise nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {k r : ℕ}

/-- The order of the signed ray class group works at every prime outside the level.
Only the support of the resulting principal ideal will be needed. -/
private theorem ray_element (m : Modulus K) (P : HeightOneSpectrum (𝓞 K))
    (hp : P ∉ (finiteExponents m).support) :
    ∃ a : 𝓞 K, RayCongruentOne m (a : K) ∧
      ∀ Q : Ideal (𝓞 K), Q.IsPrime → (a ∈ Q ↔ P.asIdeal = Q) := by
  have hcop : P.asIdeal ⊔ m.finite = ⊤ := by
    by_contra h
    have he := P.isMaximal.eq_of_le h le_sup_left
    exact hp ((mem_finiteExponents_support m P).mpr
      (Ideal.dvd_iff_le.mpr (he.symm ▸ le_sup_right)))
  let I : PrimeTo m := ⟨P.asIdeal, P.ne_bot, hcop⟩
  let N := Nat.card (Hilbert12.RayClass m)
  have he : idealClass m (I ^ N) = idealClass m 1 := by
    rw [map_pow, map_one]
    exact pow_card_eq_one'
  obtain ⟨α, hα, hI⟩ := (idealClass_eq_iff _ _).mp he
  have hpow : (I ^ N : PrimeTo m).val = I.val ^ N := map_pow (PrimeTo m).subtype I N
  rw [OneMemClass.coe_one, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top, mul_one, hpow] at hI
  have hm : α ∈ ((I.val ^ N : Ideal (𝓞 K)) : Fractional K) := by
    rw [hI]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
  have ha : Ideal.span {a} = P.asIdeal ^ N := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    exact (FractionalIdeal.coeIdeal_span_singleton a).trans hI.symm
  refine ⟨a, hα, fun Q hQ => ?_⟩
  rw [← Ideal.span_singleton_le_iff_mem, ha, Ideal.IsPrime.pow_le_iff (Nat.card_pos.ne' : N ≠ 0)]
  exact ⟨P.isMaximal.eq_of_le hQ.ne_top, fun h => h.le⟩

/-- Choose disjoint free orbits of primes above distinct split rational primes. -/
private theorem split_orbits (D : Type) [Field D] [NumberField D] [IsGalois ℚ D]
    (r : ℕ) (bad : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ W : Fin r → HeightOneSpectrum (𝓞 D),
      (∀ i, finitePlaceBelow (K := ℚ) (W i) ∉ bad) ∧
      ∀ i t (σ : Gal(D/ℚ)), σ • (W i).asIdeal = (W t).asIdeal → i = t ∧ σ = 1 := by
  let S := {v : HeightOneSpectrum (𝓞 ℚ) | FinitePlaceSplitsCompletely (L := D) v}
  have hs : S.Infinite := by
    intro h
    let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
    obtain ⟨q, hq, hv⟩ := AlgebraicNumberTheory.PrimeSelection.exists_completelySplitPrime_not_mem D
      (h.toFinset.image (fun v => (e v).val))
    exact hq (Finset.mem_image.mpr ⟨e.symm q, h.mem_toFinset.mpr hv,
      congrArg Subtype.val (e.apply_symm_apply q)⟩)
  let u := Set.Infinite.natEmbedding _ (hs.sdiff bad.finite_toSet)
  let v (i : Fin r) := (u i.val).val
  let w (i : Fin r) := chosenFinitePlaceExtension (L := D) (v i)
  let W (i : Fin r) := finitePlaceExtensionCentre (v i) (w i)
  have hv (i) : finitePlaceBelow (K := ℚ) (W i) = v i :=
    finitePlaceBelow_finitePlaceExtensionCentre _ _
  refine ⟨W, fun i => by rw [hv]; exact (u i.val).property.2, fun i t σ hσ => ?_⟩
  have he : i = t := by
    apply Fin.ext
    apply u.injective
    apply Subtype.ext
    change v i = v t
    rw [← hv, ← hv]
    apply HeightOneSpectrum.ext
    rw [finitePlaceBelow_asIdeal, finitePlaceBelow_asIdeal, ← hσ, Ideal.under_smul]
  subst t
  let := finitePlaceMulAction ℚ D
  have hstab : MulAction.stabilizer Gal(D/ℚ) (W i) = ⊥ :=
    (finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot (v i) (w i)).mp (u i.val).property.1
  have hmem : σ ∈ MulAction.stabilizer Gal(D/ℚ) (W i) := by
    change finitePlaceEquiv ℚ D σ (W i) = W i
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal]
    exact hσ
  exact ⟨rfl, Subgroup.mem_bot.mp (hstab ▸ hmem)⟩

/-- A relation is detected one entry at a time by the translated valuations. -/
private theorem independent_of_valuations (x : Fin r → Fin k → D)
    (hx : ∀ i l, x i l ≠ 0) (W : Fin r → HeightOneSpectrum (𝓞 D))
    (σ : Fin k → Gal(D/ℚ))
    (hv : ∀ i l t b, (W i).valuation D ((σ l)⁻¹ (x t b)) ≠ 1 ↔ t = i ∧ b = l) :
    Independent x := by
  refine ⟨hx, fun a ha => ?_⟩
  funext i l
  have h := congrArg (fun y => (W i).valuation D ((σ l)⁻¹ y)) ha
  simp only [map_prod, map_zpow₀, map_one] at h
  have hoff (t b) (ht : ¬ (t = i ∧ b = l)) :
      (W i).valuation D ((σ l)⁻¹ (x t b)) ^ a t b = 1 := by
    rw [not_ne_iff.mp (mt (hv i l t b).mp ht), one_zpow]
  rw [Fintype.prod_eq_single i (fun t ht => Finset.prod_eq_one fun b _ =>
    hoff t b (fun e => ht e.1)), Fintype.prod_eq_single l (fun b hb =>
      hoff i b (fun e => hb e.2))] at h
  exact (zpow_eq_one_iff_right₀ zero_le ((hv i l i l).mpr ⟨rfl, rfl⟩)).mp h

variable [IsGalois ℚ D]

/-- Two lifts cut out the same prime of `K` exactly when they agree on `K`:
the Galois group over `K` acts transitively on the primes above it, and the
absolute decomposition group is trivial. -/
private theorem separate_conjugates [Algebra K D] (j : Fin k → K →ₐ[ℚ] D)
    (hj : Function.Injective j) (σ : Fin k → Gal(D/ℚ))
    (hσ : ∀ l x, σ l (algebraMap K D x) = j l x)
    (W : Fin r → HeightOneSpectrum (𝓞 D))
    (hW : ∀ i t (g : Gal(D/ℚ)), g • (W i).asIdeal = (W t).asIdeal → i = t ∧ g = 1)
    (a : Fin r → 𝓞 K) (ha : ∀ t (Q : Ideal (𝓞 K)), Q.IsPrime →
      (a t ∈ Q ↔ (W t).asIdeal.under (𝓞 K) = Q)) (i : Fin r) (l : Fin k) (t : Fin r) (b : Fin k) :
    (W i).valuation D ((σ l)⁻¹ (j b (a t : K))) ≠ 1 ↔ t = i ∧ b = l := by
  let g := (σ l)⁻¹ * σ b
  let Q := (g⁻¹ • (W i).asIdeal).under (𝓞 K)
  have he : (W i).valuation D ((σ l)⁻¹ (j b (a t : K))) = 1 ↔ a t ∉ Q := by
    rw [← hσ b]
    change (W i).valuation D (algebraMap (𝓞 D) D (g • algebraMap (𝓞 K) (𝓞 D) (a t))) = 1 ↔ _
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    simp only [Q, Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rw [Ne, he, not_not, ha t Q (by unfold Q; infer_instance)]
  constructor
  · intro h
    let : IsGalois K D := IsGalois.tower_top_of_isGalois ℚ K D
    obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 D) Gal(D/K)
      (W t).asIdeal (g⁻¹ • (W i).asIdeal) h
    have hm : (g * ρ.restrictScalars ℚ) • (W t).asIdeal = (W i).asIdeal := by
      rw [mul_smul]
      change g • (ρ • (W t).asIdeal) = _
      rw [← hρ, smul_inv_smul]
    obtain ⟨ht, hg⟩ := hW t i _ hm
    refine ⟨ht, hj (AlgHom.ext fun x => ?_)⟩
    rw [← hσ b, ← hσ l]
    apply (σ l).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change g (algebraMap K D x) = _
    rw [mul_eq_one_iff_eq_inv.mp hg]
    exact (ρ⁻¹).commutes x
  · rintro ⟨rfl, rfl⟩
    simp only [Q, g, inv_mul_cancel, inv_one, one_smul]

/-- At every signed ray level there are arbitrarily many elements whose
images under all the listed embeddings are jointly multiplicatively independent. -/
theorem exists_independent_conjugates (j : Fin k → K →ₐ[ℚ] D) (hj : Function.Injective j)
    (r : ℕ) (m : Hilbert12.Modulus K) :
    ∃ α : Fin r → Kˣ, (∀ i, Hilbert12.RayCongruentOne m (α i).val) ∧
      Independent (fun i l => j l (α i).val) := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl h =>
    refine ⟨fun _ => 1, fun _ => rayCongruentOne_one m, fun _ l => isEmptyElim l, ?_⟩
    exact fun _ _ => Subsingleton.elim _ _
  | inr h =>
    let : Algebra K D := (j h.some).toRingHom.toAlgebra
    let σ (l : Fin k) : Gal(D/ℚ) := AlgEquiv.ofBijective ((j l).liftNormal D)
      (AlgHom.normal_bijective ℚ D D _)
    have hσ (l x) : σ l (algebraMap K D x) = j l x := (j l).liftNormal_commutes D x
    obtain ⟨W, hbad, hW⟩ := split_orbits D r
      ((finiteExponents m).support.image (finitePlaceBelow (K := ℚ)))
    have hp (i) : finitePlaceBelow (K := K) (W i) ∉ (finiteExponents m).support := by
      intro hi
      exact hbad i (Finset.mem_image.mpr ⟨_, hi, finitePlaceBelow_finitePlaceBelow _⟩)
    choose a hr ha using fun i => ray_element m _ (hp i)
    let α (i) := Units.mk0 (a i : K) (rayCongruentOne_ne_zero (hr i))
    refine ⟨α, hr, independent_of_valuations _ (fun i l =>
      (map_ne_zero_iff (j l) (j l).injective).mpr (α i).ne_zero) W σ ?_⟩
    exact separate_conjugates j hj σ hσ W hW a ha

#print axioms exists_independent_conjugates
end TorsionFields.Geometry.RankTest
