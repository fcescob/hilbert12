import Universal.Compression
import Universal.PeriodFields
import Universal.RadicalInertia
import Universal.Sieve
import Universal.ReadTuple

noncomputable section
namespace TorsionFields.Ground
open Hilbert12 NumberField DivisionFrobenius.Effective
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K} {k M : ℕ}

/-- Only the phase coordinate of the period action is needed as a character. -/
private lemma shift_factors (hx : ‖algebraMap K ℂ x‖ < 1) (p : Block k) {m : Modulus K}
    (hp : periodField x p ≤ ray m) :
    ∃ χ : RayClass m →* rootsOfUnity p.m ℂ, ∀ σ, χ (Ray.classOf m σ) = shift x hx p σ := by
  have := period_abelian x hx p
  have hk : (Ray.classOf m).ker ≤ (shift x hx p).ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    have h := Ray.label_classOf hp σ
    rw [hσ, map_one] at h
    have hf := (AlgEquiv.restrictNormal_eq_one_iff _ _).mp h.symm
    exact rootsOfUnity.coe_injective ((fixed_period_iff x hx p σ).mp hf).2
  exact ⟨MonoidHom.liftOfSurjective (Ray.classOf m) (Ray.classOf_surjective m)
    ⟨shift x hx p, hk⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩

/-- The signed sieve kills every phase, without an exponent bound on the
cyclotomic part of the period fields. -/
theorem phase_eq_one_of_classOf_eq_one {A : Budget.Data x} {a : Fin k → Block k}
    {e : Fin k → 𝓞 K} [NeZero M] {b : Modulus K} (hx : ‖algebraMap K ℂ x‖ < 1)
    (he : ∀ i, Exclusion A (a i) (e i)) (hd : ∀ i, (a i).m ∣ M)
    (hreal : b.realPlaces = Finset.univ) (hfinite : b.finite = sieve A M e)
    {σ : Gal(ℂ/K)} (hσ : Ray.classOf b σ = 1) :
    ∀ i, (a i).phase (algebraMap K ℂ x) σ.toRingEquiv = 1 := by
  intro i
  have := period_abelian x hx (a i)
  have hE : IsFiniteAbelian K (periodField x (a i)) :=
    ⟨period_finite x hx (a i), inferInstance, fun _ _ => mul_comm' _ _⟩
  obtain ⟨m, hm⟩ := ((cft K).existsUnique_signedConductor _ hE).exists
  have hc : Ray.Compresses m b M := by
    refine ⟨fun v => hreal.symm ▸ Finset.mem_univ v, ?_, ?_⟩
    · intro v hv
      rw [hfinite]
      by_contra h
      obtain ⟨h2, hD, hM, hu⟩ := not_mem_bad.mp (not_le_sieve.mp h)
      have := radical_finite x hx (a i)
      have := radical_galois x hx (a i)
      exact DivisionPoints.Ray.not_finite_le_of_ramificationIdx_eq_one (cft K) _ hE hm
        v.asIdeal v.isPrime v.ne_bot (unramified_period hx A (a i) _ (he i) v h2 hD
          (order_not_mem (hd i) hM) (hu i)) hv
    · intro v hv
      rw [hfinite] at hv
      have hbad : bad A M e ∈ v.asIdeal := by_contra fun h => not_le_sieve.mpr h hv
      apply Ray.depth
      rw [hfinite]
      exact le_sieve_pow A M e hbad ((pow_dvd_span_iff_le_natExp v (NeZero.ne M) _).mpr le_rfl)
  obtain ⟨χ, hχ⟩ := shift_factors hx (a i) (DivisionPoints.Ray.le_rayField_of_isConductor hm)
  have hpow (g : RayClass m) : χ g ^ M = 1 :=
    Subtype.ext (rootsOfUnity_le_of_dvd (hd i) (χ g).prop)
  obtain ⟨ψ, hψ⟩ := hc.factors (NeZero.pos M) χ hpow
  specialize hψ σ
  rw [hσ, map_one, hχ] at hψ
  exact congrArg (fun z => z.val.val) hψ.symm

end TorsionFields.Ground
