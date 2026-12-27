import Research.Geometry.CMNormValuationsLocal

/-! Decomposition groups count the embeddings inducing a given prime.
Only the observing prime is required to be unramified. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open SplitValuations HilbertRamification.Dedekind IsDedekindDomain
open scoped Classical NumberField Pointwise

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  [IsGalois ℚ D] {W : Place D}

/-- The decomposition group acts transitively on each contraction fiber. -/
private theorem exists_decomposition_lift (σ τ : K →ₐ[ℚ] D) (h : contract σ W = contract τ W) :
    ∃ g : decompositionGroup W.asIdeal Gal(D/ℚ), g.val.toAlgHom.comp σ = τ := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let : IsGalois K D := IsGalois.tower_top_of_isGalois ℚ K D
  let g : Gal(D/ℚ) := AlgEquiv.ofBijective (τ.liftNormal D) (AlgHom.normal_bijective ℚ D D _)
  have hτ : τ = g.toAlgHom.comp σ := AlgHom.ext fun x => (τ.liftNormal_commutes D x).symm
  rw [hτ, contract_comp] at h
  have he : W.asIdeal.under (𝓞 K) = (g⁻¹ • W.asIdeal).under (𝓞 K) := by
    change W.asIdeal.under (𝓞 K) =
      (W.asIdeal.map (NumberField.RingOfIntegers.mapAlgEquiv g⁻¹).toRingEquiv).under (𝓞 K)
    rw [← finitePlaceEquiv_asIdeal]
    exact congrArg HeightOneSpectrum.asIdeal h
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 D) Gal(D/K)
    W.asIdeal (g⁻¹ • W.asIdeal) he
  have hmem : g * ρ.restrictScalars ℚ ∈ decompositionGroup W.asIdeal Gal(D/ℚ) := by
    change (g * ρ.restrictScalars ℚ) • W.asIdeal = W.asIdeal
    rw [mul_smul]
    change g • (ρ • W.asIdeal) = W.asIdeal
    rw [← hρ, smul_inv_smul]
  refine ⟨⟨_,hmem⟩, ?_⟩
  rw [hτ]
  exact AlgHom.ext fun x => congrArg g (ρ.commutes x)

/-- The fixed extension `σ` identifies the ambiguity of each lift with
its relative decomposition group. -/
private theorem card_contract_mul (σ : K →ₐ[ℚ] D) (W : Place D) :
    letI : Algebra K D := σ.toRingHom.toAlgebra
    Nat.card {τ : K →ₐ[ℚ] D // contract τ W = contract σ W} *
        Nat.card (decompositionGroup W.asIdeal Gal(D/K)) =
      Nat.card (decompositionGroup W.asIdeal Gal(D/ℚ)) := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let F := {τ : K →ₐ[ℚ] D // contract τ W = contract σ W}
  let H := decompositionGroup W.asIdeal Gal(D/K)
  let G := decompositionGroup W.asIdeal Gal(D/ℚ)
  let r : H → G := fun h => ⟨h.val.restrictScalars ℚ,h.property⟩
  have hr : Function.Injective r := fun _ _ he =>
    Subtype.ext (AlgEquiv.restrictScalars_injective ℚ (congrArg Subtype.val he))
  choose lift hl using fun x : F => exists_decomposition_lift σ x.val x.property.symm
  let f : F × H → G := fun z => lift z.1 * r z.2
  have hf (x : F) (h : H) : (f (x,h)).val.toAlgHom.comp σ = x.val := by
    rw [← hl x]
    exact AlgHom.ext fun a => congrArg (lift x).val (h.val.commutes a)
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨x,h⟩ ⟨y,k⟩ he
      have hxy : x = y := Subtype.ext ((hf x h).symm.trans
        ((congrArg (fun g : G => g.val.toAlgHom.comp σ) he).trans (hf y k)))
      subst y
      exact Prod.ext rfl (hr (mul_left_cancel (a := lift x) he))
    · intro g
      have hg : finitePlaceEquiv ℚ D g.val⁻¹ W = W := by
        apply HeightOneSpectrum.ext
        rw [finitePlaceEquiv_asIdeal]
        exact (g⁻¹ : G).property
      let x : F := ⟨g.val.toAlgHom.comp σ, by rw [contract_comp, hg]⟩
      let z := (lift x)⁻¹ * g
      have hz (a : K) : z.val (algebraMap K D a) = algebraMap K D a := by
        change (lift x).val.symm (x.val a) = σ a
        rw [← hl x]
        exact (lift x).val.symm_apply_apply _
      let h : H := ⟨AlgEquiv.ofRingEquiv (f := z.val.toRingEquiv) hz, z.property⟩
      refine ⟨(x,h), ?_⟩
      change lift x * ((lift x)⁻¹ * g) = g
      exact mul_inv_cancel_left _ _
  exact (Nat.card_prod F H).symm.trans (Nat.card_congr (Equiv.ofBijective f hb))

/-- For an unramified prime, each contraction appears with multiplicity
its residue degree, even when the primes have different degrees. -/
theorem card_contract_fiber (σ : K →ₐ[ℚ] D) (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    Nat.card {τ : K →ₐ[ℚ] D // contract τ W = contract σ W} =
      (contract σ W).asIdeal.inertiaDeg (𝓞 ℚ) := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let : IsGalois K D := IsGalois.tower_top_of_isGalois ℚ K D
  let q := finitePlaceBelow (K := ℚ) W
  let w := contract σ W
  have : W.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  have : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hw : W.asIdeal.ramificationIdx (𝓞 K) = 1 := overIndex_eq_one σ hu
  have h := card_contract_mul σ W
  rw [dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg q.asIdeal q.ne_bot
        W.asIdeal Gal(D/ℚ),
      dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg w.asIdeal w.ne_bot
        W.asIdeal Gal(D/K), hu, hw, one_mul, one_mul,
      Ideal.inertiaDeg_tower (R := 𝓞 ℚ) w.asIdeal W.asIdeal] at h
  exact Nat.eq_of_mul_eq_mul_right (Ideal.inertiaDeg_pos _ _) h

/-- The same count for arbitrary injective complex labels. -/
theorem card_contract_labels {j : Emb K → K →ₐ[ℚ] D} (hj : Function.Injective j)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (i : Emb K) :
    (Finset.univ.filter fun τ => contract (j τ) W = contract (j i) W).card =
      (contract (j i) W).asIdeal.inertiaDeg (𝓞 ℚ) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← card_contract_fiber _ hu]
  exact Nat.card_congr ((Equiv.ofBijective j (emb_bijective hj)).subtypeEquiv fun _ => Iff.rfl)

omit [IsGalois ℚ D] in
theorem absNorm_eq_below_pow (w : Place K) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (finitePlaceBelow (K := ℚ) w).asIdeal ^
      w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  let q := finitePlaceBelow (K := ℚ) w
  have : w.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg q.asIdeal w.asIdeal).symm

omit [IsGalois ℚ D] in
theorem prime_absNorm_below {v : Place K} (hv : (Ideal.absNorm v.asIdeal).Prime) :
    Ideal.absNorm (finitePlaceBelow (K := ℚ) v).asIdeal = Ideal.absNorm v.asIdeal ∧
      v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := hv.pow_eq_iff.mp (absNorm_eq_below_pow v).symm

/-- A degree-one prime in the source singles out exactly one embedding. -/
theorem contract_unique_of_prime_norm {σ τ : K →ₐ[ℚ] D} (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hv : (Ideal.absNorm (contract σ W).asIdeal).Prime) (h : contract τ W = contract σ W) : τ = σ := by
  have hs := (Nat.card_eq_one_iff_unique.mp
    ((card_contract_fiber σ hu).trans (prime_absNorm_below hv).2)).1
  exact congrArg Subtype.val (hs.elim ⟨τ,h⟩ ⟨σ,rfl⟩)

#print axioms card_contract_fiber
#print axioms card_contract_labels
#print axioms contract_unique_of_prime_norm
end TorsionFields.Geometry.CMModel
