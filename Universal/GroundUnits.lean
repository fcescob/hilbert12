import Universal.Ground

noncomputable section
namespace TorsionFields.Ground
open NumberField IsDedekindDomain
open scoped Classical WithZero

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {k : ℕ} {x : K}

private lemma localB_integral (p : Block k) {L : Type} [Field L] (v : Valuation L ℤᵐ⁰)
    {a b z : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (hz : v z ≤ 1) :
    v (p.localB a b z) ≤ 1 := by
  let u := p.localB (⟨a, ha⟩ : v.valuationSubring) ⟨b, hb⟩ ⟨z, hz⟩
  have h : v (algebraMap v.valuationSubring L u) ≤ 1 := u.property
  unfold u at h
  rw [p.map_localB] at h
  exact h

/-- Outside the ground exclusions of §7.3 all radicands are local units at every
prime above the ground prime. Only the denominator-cleared point is globally integral. -/
theorem goodPrime (A : Budget.Data x) (p : Block k) (e : 𝓞 K) (hex : Exclusion A p e)
    {E : IntermediateField K ℂ} [NumberField E] (hE : Holds x p E)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : HeightOneSpectrum (𝓞 E))
    [𝔓.asIdeal.LiesOver 𝔭.asIdeal]
    (h2 : (2 : 𝓞 K) ∉ 𝔭.asIdeal) (hD : (A.D : 𝓞 K) ∉ 𝔭.asIdeal)
    (hm : (p.m : 𝓞 K) ∉ 𝔭.asIdeal) (he : e ∉ 𝔭.asIdeal) :
    LocalFrobenius.GoodPrime p x 𝔭 𝔓 := by
  have h8 : (8 : 𝓞 K) ∉ 𝔭.asIdeal := by
    rw [show (8 : 𝓞 K) = 2 ^ 3 by norm_num]
    exact 𝔭.asIdeal.primeCompl.pow_mem h2 3
  have hvD := (𝔭.valuation_eq_one_iff_notMem (K := K)).mpr hD
  rw [map_natCast] at hvD
  have hx : 𝔭.valuation K x ≤ 1 := by
    have ht : 𝔭.valuation K ((A.D : K) * x) ≤ 1 :=
      𝔭.valuation_le_one (K := K) (⟨_, A.integral⟩ : 𝓞 K)
    rwa [map_mul, hvD, one_mul] at ht
  refine ⟨hx, h8, hm, hE.1, hE.2, ?_⟩
  have hxE : 𝔓.valuation E (algebraMap K E x) ≤ 1 := by
    rw [← HeightOneSpectrum.valuation_liesOver E 𝔭 𝔓]
    exact pow_le_one₀ zero_le hx
  have hv8 := (𝔭.valuation_eq_one_iff_notMem (K := K)).mpr h8
  rw [map_ofNat] at hv8
  have h8E : 𝔓.valuation E 8 = 1 := by
    simpa only [map_ofNat, hv8, one_pow] using
      (HeightOneSpectrum.valuation_liesOver E 𝔭 𝔓 (8 : K)).symm
  have hDE : 𝔓.valuation E A.D = 1 := by
    simpa only [map_natCast, hvD, one_pow] using
      (HeightOneSpectrum.valuation_liesOver E 𝔭 𝔓 (A.D : K)).symm
  let ζ : E := ⟨principal p.m, hE.1⟩
  have hζ : 𝔓.valuation E ζ ≤ 1 := by
    have hpow : ζ ^ p.m = 1 :=
      Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact (principal_primitive p.m).pow_eq_one)
    apply (pow_le_one_iff_of_nonneg zero_le (NeZero.ne p.m)).mp
    rw [← map_pow, hpow, map_one]
  let b (v : (ZMod p.m)ˣ) := p.localB (algebraMap K E x) 8⁻¹ (ζ ^ v.val.val)
  have hb (v : (ZMod p.m)ˣ) : 𝔓.valuation E (b v) ≤ 1 := by
    apply localB_integral p _ hxE
    · rw [map_inv₀, h8E, inv_one]
    · rw [map_pow]
      exact pow_le_one₀ zero_le hζ
  have hprod : algebraMap K E (e : K) = ∏ v, (8 * (A.D : E)) ^ k * b v := by
    apply E.val.injective
    rw [map_prod]
    refine hex.2.trans (Finset.prod_congr rfl fun v _ => ?_)
    unfold b
    rw [map_mul, map_pow, map_mul, map_ofNat, map_natCast, p.map_localB, map_inv₀,
      map_ofNat, map_pow, p.localB_complex]
    rfl
  have heE : 𝔓.valuation E (algebraMap K E (e : K)) = 1 := by
    rw [← HeightOneSpectrum.valuation_liesOver E 𝔭 𝔓, RingOfIntegers.coe_eq_algebraMap,
      (𝔭.valuation_eq_one_iff_notMem (K := K)).mpr he, one_pow]
  rw [hprod, map_prod] at heE
  have hbprod : (∏ v, 𝔓.valuation E (b v)) = 1 := by
    simpa only [map_mul, map_pow, h8E, hDE, mul_one, one_pow, one_mul] using heE
  intro v
  exact (Finset.prod_eq_one_iff_of_le_one (f := fun w => 𝔓.valuation E (b w))
    (fun w _ => hb w)).mp hbprod v (Finset.mem_univ v)

end TorsionFields.Ground
