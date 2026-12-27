import Research.Geometry.SplitValuations

/-! At a completely split prime, the embedding into `ℚ_[p]` can be chosen
at a prescribed prime of the coefficient field. Its normalization on `p`
and its center determine the valuation, including on fractions. -/
noncomputable section
namespace TorsionFields.Geometry.SplitPlaceTransport
open NumberField IsDedekindDomain SplitValuations
open AlgebraicNumberTheory.Valuations AlgebraicNumberTheory.PrimeSelection

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]

section Center
variable {p : ℕ} [Fact p.Prime] (ι : D →+* ℚ_[p])

/-- The restriction to integers, before making any splitting assumption. -/
def integerMap : 𝓞 D →+* ℤ_[p] :=
  (ι.comp (algebraMap (𝓞 D) D)).codRestrict (PadicInt.subring p) fun a => by
    have hi : IsIntegral ℤ_[p] (ι (a : D)) := (a.isIntegral_coe.map ι.toIntAlgHom).tower_top
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    change ‖ι (a : D)‖ ≤ 1
    rw [← hz]
    exact z.property

omit [NumberField D] in
@[simp] theorem coe_integerMap (a : 𝓞 D) : (integerMap ι a : ℚ_[p]) = ι (a : D) := rfl

theorem integerMap_comp (j : K →ₐ[ℚ] D) : integerMap (ι.comp j.toRingHom) =
    (integerMap ι).comp (RingOfIntegers.mapRingHom j.toRingHom) := rfl

/-- The prime defined by reduction of the embedding modulo `p`. -/
def center : Place D where
  asIdeal := RingHom.ker (PadicInt.toZMod.comp (integerMap ι))
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    have hp : (p : 𝓞 D) ∈ RingHom.ker (PadicInt.toZMod.comp (integerMap ι)) := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    intro h
    rw [h, Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp

theorem comap_integerMap : (IsLocalRing.maximalIdeal ℤ_[p]).comap (integerMap ι) =
    (center ι).asIdeal := by
  rw [← PadicInt.ker_toZMod, RingHom.comap_ker]
  rfl

/-- Reduction is onto the prime field because the source contains the integers. -/
theorem absNorm_center : Ideal.absNorm (center ι).asIdeal = p := by
  let r := PadicInt.toZMod.comp (integerMap ι)
  let e := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective r)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))

theorem center_comp (j : K →ₐ[ℚ] D) : center (ι.comp j.toRingHom) = contract j (center ι) := by
  apply HeightOneSpectrum.ext
  ext a
  rfl

theorem center_conjugate (g : Gal(D/ℚ)) : center (ι.comp g.symm.toAlgHom.toRingHom) =
    finitePlaceEquiv ℚ D g (center ι) := by
  apply HeightOneSpectrum.ext
  rw [finitePlaceEquiv_asIdeal, ← Ideal.comap_symm]
  ext a
  rfl

/-- An element integral at the center has a presentation with denominator
outside the center. Only that denominator needs to be a `p`-adic unit. -/
private theorem valuation_nonneg {x : D} (hx : (center ι).valuation D x ≤ 1) :
    0 ≤ Padic.valuation (ι x) := by
  obtain ⟨a, d, hd⟩ := (center ι).exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (integerMap ι d.val) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← Ideal.mem_comap, comap_integerMap]
    exact d.property
  have hn : ‖ι (algebraMap (𝓞 D) D d.val)‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [← Padic.norm_le_one_iff_val_nonneg, ← mul_one ‖ι x‖, ← hn, ← norm_mul, ← map_mul, hd, hn]
  exact (integerMap ι a).property

/-- Divide by the signed power of the uniformizer. The resulting local
unit and its inverse are both integral, so its additive valuation is zero. -/
private theorem ord_of_uniformizer
    (hp : (center ι).valuation D (p : D) = WithZero.exp (-1 : ℤ)) (x : Dˣ) :
    ord (center ι) x = Padic.valuation (ι x.val) := by
  let y := x.val * (p : D) ^ (-ord (center ι) x)
  have hy : (center ι).valuation D y = 1 := by
    dsimp only [y]
    rw [map_mul, map_zpow₀, valuation_eq, hp, ← WithZero.exp_zsmul, zsmul_eq_mul,
      Int.cast_id, mul_neg_one, neg_neg, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have hi := valuation_nonneg ι (x := y⁻¹) (by rw [map_inv₀, hy, inv_one])
  rw [map_inv₀, Padic.valuation_inv, neg_nonneg] at hi
  have he := le_antisymm hi (valuation_nonneg ι hy.le)
  dsimp only [y] at he
  rw [map_mul, map_zpow₀, map_natCast, Padic.valuation_mul
    ((map_ne_zero_iff ι ι.injective).mpr x.ne_zero) (zpow_ne_zero _ (NeZero.ne _)),
    Padic.valuation_zpow, Padic.valuation_p, mul_one, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he.symm

end Center

variable {p : Nat.Primes} {W : Place D}

theorem below_center (ι : D →+* ℚ_[p]) :
    finitePlaceBelow (K := ℚ) (center ι) = RayClass.rationalPrime p := by
  apply HeightOneSpectrum.ext
  symm
  apply (RayClass.rationalPrime p).isMaximal.eq_of_le (HeightOneSpectrum.isPrime _).ne_top
  rw [rationalPrimePlace_asIdeal, Ideal.span_singleton_le_iff_mem]
  change algebraMap (𝓞 ℚ) (𝓞 D) (p.val : 𝓞 ℚ) ∈ RingHom.ker (PadicInt.toZMod.comp (integerMap ι))
  rw [RingHom.mem_ker, map_natCast, map_natCast, ZMod.natCast_self]

variable [IsGalois ℚ D]
  (hs : FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p))
  (hW : finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p)

include hs in
/-- Nyll's local degree is one, identifying the localized extension with
the base completion. Mathlib identifies that rational completion with `ℚ_[p]`. -/
private theorem nonempty_hom : Nonempty (D →+* ℚ_[p]) := by
  let v := RayClass.rationalPrime p
  let u := NumberField.HeightOneSpectrum.adicAbv ℚ v
  let w := chosenFinitePlaceExtension (L := D) v
  let E := LocalizedCompletion u w
  let : Algebra u.Completion E := LocalClassFieldTheory.localizedCompletionBaseAlgebra u w
  have hd : Module.finrank u.Completion E = 1 :=
    (finitePlaceSplitsCompletely_iff_localDegree_eq_one (L := D) v).mp hs
  let : Module.Free u.Completion E := Module.Free.of_divisionRing _ _
  let e := RingEquiv.ofBijective (algebraMap u.Completion E)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  let i : D →+* E := AbsoluteValue.toAlgebraicLocalization u w.1 w.2
  let j := (finitePlaceCompletionRingEquiv v).toRingHom.comp (e.symm.toRingHom.comp i)
  exact ⟨(Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgHom.toRingHom.comp j⟩

include hs hW in
/-- Move the embedding to the prescribed prime using transitivity over `ℚ`. -/
theorem exists_embedding : ∃ ι : D →+* ℚ_[p], center ι = W ∧
    ∀ x : Dˣ, ord W x = Padic.valuation (ι x.val) := by
  obtain ⟨ρ⟩ := nonempty_hom hs
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 ℚ) (𝓞 D) Gal(D/ℚ)
    (center ρ).asIdeal W.asIdeal (congrArg HeightOneSpectrum.asIdeal ((below_center ρ).trans hW.symm))
  let ι := ρ.comp g.symm.toAlgHom.toRingHom
  have hc : center ι = W := by
    unfold ι
    rw [center_conjugate]
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal]
    exact hg.symm
  refine ⟨ι, hc, ?_⟩
  rw [← hc]
  apply ord_of_uniformizer
  rw [hc]
  exact (ord_eq_iff _ _ 1).mp (ord_prime hs hW)

/-- The embedding at `W`, uniquely determined by its center. -/
def embedding : D →+* ℚ_[p] := (exists_embedding hs hW).choose

@[simp] theorem center_embedding : center (embedding hs hW) = W :=
  (exists_embedding hs hW).choose_spec.1

theorem ord_eq_valuation (x : Dˣ) : ord W x = Padic.valuation (embedding hs hW x.val) :=
  (exists_embedding hs hW).choose_spec.2 x

theorem comap_embedding : (IsLocalRing.maximalIdeal ℤ_[p]).comap (integerMap (embedding hs hW)) =
    W.asIdeal := by rw [comap_integerMap, center_embedding]

include hs hW in
theorem absNorm : Ideal.absNorm W.asIdeal = p.val := by
  simpa only [center_embedding] using absNorm_center (embedding hs hW)

theorem comap_contract (j : K →ₐ[ℚ] D) :
    (IsLocalRing.maximalIdeal ℤ_[p]).comap (integerMap ((embedding hs hW).comp j.toRingHom)) =
      (contract j W).asIdeal := by
  rw [comap_integerMap, center_comp, center_embedding]

include hs hW in
theorem absNorm_contract (j : K →ₐ[ℚ] D) : Ideal.absNorm (contract j W).asIdeal = p.val := by
  simpa only [center_comp, center_embedding] using absNorm_center ((embedding hs hW).comp j.toRingHom)

theorem ord_contract_eq_valuation (j : K →ₐ[ℚ] D) (x : Kˣ) :
    ord (contract j W) x = Padic.valuation (embedding hs hW (j x.val)) := by
  rw [← ord_contract hs hW, ord_eq_valuation hs hW]
  rfl

/-- Normality makes any second embedding a translate of the first. The
trivial decomposition group makes the translate with the same center unique. -/
theorem embedding_unique (ι : D →+* ℚ_[p]) (hc : center ι = W) : ι = embedding hs hW := by
  let : Algebra D ℚ_[p] := (embedding hs hW).toAlgebra
  let σ := ι.toRatAlgHom.restrictNormal D
  have he : ι = (embedding hs hW).comp σ.toRingHom :=
    RingHom.ext fun x => (ι.toRatAlgHom.restrictNormal_commutes D x).symm
  rw [he, center_comp, center_embedding] at hc
  have hσ : σ = AlgHom.id ℚ D := contract_injective hs hW hc
  rw [he, hσ]
  rfl

/-- The choices at all conjugate primes are compatible, not just individually
normalized. Precomposition by `g⁻¹` moves the center by `g`. -/
theorem embedding_conjugate (g : Gal(D/ℚ)) :
    embedding hs ((finitePlaceBelow_finitePlaceEquiv g W).trans hW) =
      (embedding hs hW).comp g.symm.toAlgHom.toRingHom := by
  symm
  apply embedding_unique
  rw [center_conjugate, center_embedding]

/-- Conjugating both the place and the label leaves the entire map on `K` unchanged. -/
theorem embedding_conjugate_comp (g : Gal(D/ℚ)) (j : K →ₐ[ℚ] D) :
    (embedding hs ((finitePlaceBelow_finitePlaceEquiv g W).trans hW)).comp
      (g.toAlgHom.comp j).toRingHom = (embedding hs hW).comp j.toRingHom := by
  rw [embedding_conjugate]
  apply RingHom.ext
  intro x
  change embedding hs hW (g.symm (g (j x))) = _
  rw [g.symm_apply_apply]
  rfl

/-- One embedding at `W` realizes all conjugate places simultaneously.
Here the label `j` stays fixed, so its contracted prime may vary with `g`. -/
theorem conjugates (g : Gal(D/ℚ)) (j : K →ₐ[ℚ] D) :
    let V := finitePlaceEquiv ℚ D g W
    let ι := (embedding hs hW).comp g.symm.toAlgHom.toRingHom
    (∀ x : Dˣ, ord V x = Padic.valuation (ι x.val)) ∧
    (IsLocalRing.maximalIdeal ℤ_[p]).comap (integerMap ι) = V.asIdeal ∧
    (∀ x : Kˣ, ord (contract j V) x = Padic.valuation (ι (j x.val))) ∧
    (IsLocalRing.maximalIdeal ℤ_[p]).comap (integerMap (ι.comp j.toRingHom)) =
      (contract j V).asIdeal ∧
    Ideal.absNorm (contract j V).asIdeal = p.val := by
  have hV := (finitePlaceBelow_finitePlaceEquiv g W).trans hW
  dsimp only
  rw [← embedding_conjugate]
  exact ⟨ord_eq_valuation hs hV, comap_embedding hs hV, ord_contract_eq_valuation hs hV j,
    comap_contract hs hV j, absNorm_contract hs hV j⟩

/-- Integrality of a possibly fractional coefficient is detected by its order. -/
theorem exists_integer_iff (x : Dˣ) :
    (∃ z : ℤ_[p], (z : ℚ_[p]) = embedding hs hW x.val) ↔ 0 ≤ ord W x := by
  rw [ord_eq_valuation hs hW, ← Padic.norm_le_one_iff_val_nonneg]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

variable {x : Dˣ} {z : ℤ_[p]} (hz : (z : ℚ_[p]) = embedding hs hW x.val)

include hz in
/-- The chosen integral representative can come from any construction,
not necessarily from a global algebraic integer. -/
theorem pow_dvd_iff (n : ℕ) : (p.val : ℤ_[p]) ^ n ∣ z ↔ (n : ℤ) ≤ ord W x := by
  have hne : z ≠ 0 := by
    apply mt PadicInt.coe_eq_zero.mpr
    rw [hz]
    exact (map_ne_zero_iff _ (embedding hs hW).injective).mpr x.ne_zero
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne,
    ord_eq_valuation hs hW, ← hz, PadicInt.valuation_coe, Int.ofNat_le]

include hz in
theorem dvd_iff : (p.val : ℤ_[p]) ∣ z ↔ 0 < ord W x := by
  rw [Int.lt_iff_add_one_le, zero_add]
  simpa only [pow_one, Nat.cast_one] using pow_dvd_iff hs hW hz 1

include hz in
theorem sq_dvd_iff : (p.val : ℤ_[p]) ^ 2 ∣ z ↔ 2 ≤ ord W x := by
  simpa only [Nat.cast_ofNat] using pow_dvd_iff hs hW hz 2

include hz in
theorem isUnit_iff : IsUnit z ↔ ord W x = 0 := by
  have h := (exists_integer_iff hs hW x).mp ⟨z, hz⟩
  rw [← IsLocalRing.notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, dvd_iff hs hW hz, not_lt, le_antisymm_iff, and_iff_left h]

/-- On global integers the entire ideal filtration pulls back, including at zero. -/
theorem pow_dvd_integerMap_iff (a : 𝓞 D) (n : ℕ) :
    (p.val : ℤ_[p]) ^ n ∣ integerMap (embedding hs hW) a ↔ a ∈ W.asIdeal ^ n := by
  by_cases ha : a = 0
  · simp [ha]
  let u := Units.mk0 (a : D) (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  rw [pow_dvd_iff hs hW (x := u) (coe_integerMap _ a),
    ← HeightOneSpectrum.intValuation_le_pow_iff_mem,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := D)]
  change _ ↔ W.valuation D u.val ≤ _
  rw [valuation_eq, WithZero.exp_le_exp, neg_le_neg_iff]

theorem pow_dvd_integerMap_contract_iff (j : K →ₐ[ℚ] D) (a : 𝓞 K) (n : ℕ) :
    (p.val : ℤ_[p]) ^ n ∣ integerMap ((embedding hs hW).comp j.toRingHom) a ↔
      a ∈ (contract j W).asIdeal ^ n := by
  rw [integerMap_comp, RingHom.comp_apply, pow_dvd_integerMap_iff,
    ← HeightOneSpectrum.intValuation_le_pow_iff_mem, intValuation_contract hs hW,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]

#print axioms exists_embedding
#print axioms comap_embedding
#print axioms absNorm_contract
#print axioms ord_contract_eq_valuation
#print axioms embedding_conjugate_comp
#print axioms conjugates
#print axioms pow_dvd_iff
#print axioms isUnit_iff
#print axioms pow_dvd_integerMap_contract_iff
end TorsionFields.Geometry.SplitPlaceTransport
