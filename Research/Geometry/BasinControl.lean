import Research.Geometry.NormalRows
import Research.Geometry.NormalBasin

/-! Simultaneous arithmetic control of the full basin of a normalized terminal point. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter CoprimeLifting

variable {K : Type} [Field K] [NumberField K]

/-- Avoiding the primes dividing `N` excludes only finitely many rational blocks. -/
private lemma eventually_coprime_placesAbove (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 0 < N) : ∀ᶠ ℓ : Place ℚ in cofinite, ∀ v ∈ placesAbove K ℓ,
      N.Coprime (norm v) := by
  let I := Ideal.span {(N : 𝓞 K)}
  have hI : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero fun h ↦
    (Nat.cast_ne_zero.mpr hN.ne' : (N : 𝓞 K) ≠ 0)
      (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))
  have hf := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
    (Ideal.absNorm I)
  filter_upwards [(hf.image (finitePlaceBelow (K := ℚ))).eventually_cofinite_notMem] with ℓ hℓ v hv
  obtain ⟨p, n, -, hpv, hp, hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [show norm v = p ^ n from hn]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle : I ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr
    (v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) hpv)
  exact hℓ ⟨v, Nat.le_of_dvd hI (Ideal.absNorm_dvd_absNorm_of_le hle), mem_placesAbove.mp hv⟩

variable [Algebra K ℂ] (Y : Model K) [IsProper Y.π] {x : Y.genericFiber} {m : ℕ}
  (fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x) (hm : 0 < m)
  {b z : Y.NormalPoint x} (hb : PoweredTerminal (Y.normalAction fix) b)
include hm hb

/-- One fixed ancestor has simultaneous returns upstairs at almost every
rational block. The finite exceptional set depends only on the map to `b`. -/
theorem eventually_normalReturns_of_terminal {g : Id K} (hg : Y.normalAct fix g z = b) :
    ∀ᶠ ℓ : Place ℚ in cofinite, Y.NormalReturns fix (placesAbove K ℓ) z := by
  filter_upwards [eventually_coprime_placesAbove K (Y.poweredMap_degree_pos fix g)] with ℓ hℓ
  refine Y.normalReturns_preimage fix ?_ (Y.normalReturns_of_terminal fix _ hb) hg
  intro v hv
  obtain ⟨r, d, hr, hdeg, -⟩ := Y.poweredMap_prime fix hm v
  simp only [Y.poweredMap_pow, degree_pow] at hdeg
  exact ((hℓ v hv).pow_right d).of_dvd_right (hdeg ▸ dvd_pow_self _ hr.ne')

variable [IsReduced Y.X] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]
  (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
  (hd : Y.DensePrimeTrees fix b)
include hsurj he hd

/-- Vary the anchor for individual blocks, but keep a single anchor for the
cofinite exponent-one assertion, independently of the point in the basin. -/
theorem controlled_normal_basin_of_rows {S T : Set (Row K)} (hTS : T ⊆ S)
    (ht : Y.NormalRowAnchors fix b U T) :
    Y.Controlled S {P | ∃ (q : Y.NormalPoint x) (h : Id K),
      Y.normalPush q = P ∧ Y.normalAct fix h q = b} := by
  constructor
  · intro ℓ
    obtain ⟨z, g, hg, hz, hr, hrows, -⟩ := ht (placesAbove K ℓ)
    obtain ⟨N, hN, hdiff⟩ := hrows.exists_diffId_pow hTS
    refine ⟨N, hN, ?_⟩
    rintro _ ⟨q, h, rfl, hh⟩ _ u hu M
    exact Y.eventually_act_of_normal_basin fix hm hsurj he hd hg hh hz hr hu M N
      (hdiff ℓ (Y.normalPush_returnsAbove fix hm hr) u hu M)
  · obtain ⟨z, g, hg, hz, -, hrows, -⟩ := ht ∅
    filter_upwards [Y.eventually_normalReturns_of_terminal fix hm hb hg,
      hrows.eventually_diffId hTS] with ℓ hr hdiff
    rintro _ ⟨q, h, rfl, hh⟩ _ u hu M
    exact Y.eventually_act_of_normal_basin fix hm hsurj he hd hg hh hz hr hu M 1
      (by simpa only [pow_one] using hdiff u hu M)

/-- Every ancestor of a powered terminal point with dense prime trees passes
the block tests for the rows admitted by the original model. -/
theorem controlled_normal_basin
    (hU : ∃ z : Y.NormalPoint x, Y.tangentPoint (Y.normalPush z) ∈ U) {d : ℕ} (hdim : Y.dim ≤ ↑d) :
    Y.Controlled (Y.admitted d) {P | ∃ (q : Y.NormalPoint x) (h : Id K),
      Y.normalPush q = P ∧ Y.normalAct fix h q = b} := by
  obtain ⟨T, hT, ht⟩ := Y.exists_normal_rows hsurj he fix hm hb hd hU hdim
  exact Y.controlled_normal_basin_of_rows fix hm hb hsurj he hd hT ht

#print axioms eventually_normalReturns_of_terminal
#print axioms controlled_normal_basin_of_rows
#print axioms controlled_normal_basin
end TorsionFields.Geometry.Model
