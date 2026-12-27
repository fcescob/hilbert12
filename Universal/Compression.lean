import Universal.Artin
import DivisionFrobenius.Effective.Conductor72

/-! Pull back to a common modulus, then discard higher units using Hensel at 1.
The order bound applies to the character, not the whole cyclotomic coordinate. -/
noncomputable section
namespace TorsionFields.Ray
open Hilbert12 Hilbert12.NyllBridge NumberField IsDedekindDomain DivisionFrobenius.Effective
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {m b : Modulus K} {d : ℕ}

lemma depth {v : HeightOneSpectrum (𝓞 K)} {n : ℕ} (h : v.asIdeal ^ n ∣ b.finite) :
    n ≤ finiteExponents b v := by
  have he := Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr b.finite_ne_bot)
    v.associates_irreducible (Associates.mk_le_mk_iff_dvd.mpr h)
  rw [Associates.mk_pow,Associates.count_pow v.associates_irreducible.ne_zero
    v.associates_irreducible,Associates.count_self v.associates_irreducible,mul_one] at he
  rwa [finiteExponents_apply]

lemma not_mem_depth {v : HeightOneSpectrum (𝓞 K)} (hd : d ≠ 0)
    (hv : (d:𝓞 K) ∉ v.asIdeal) : natExp v d = 0 := by
  suffices ¬ 1 ≤ natExp v d by omega
  rwa [← pow_dvd_span_iff_le_natExp v hd, pow_one,Ideal.dvd_span_singleton]

/-- Sufficient local conditions for descending any character of exponent d. -/
structure Compresses (m b : Modulus K) (d : ℕ) : Prop where
  real : ∀ v, v ∈ b.realPlaces
  support : ∀ v : HeightOneSpectrum (𝓞 K), m.finite ≤ v.asIdeal → b.finite ≤ v.asIdeal
  deep : ∀ v : HeightOneSpectrum (𝓞 K), b.finite ≤ v.asIdeal →
    2 * natExp v d < finiteExponents b v

variable [Algebra K ℂ] {G : Type} [Group G]

theorem Compresses.factors (h : Compresses m b d) (hd : 0 < d)
    (χ : RayClass m →* G) (hχ : ∀ g, χ g ^ d = 1) :
    ∃ χ' : RayClass b →* G, ∀ σ : Gal(ℂ/K), χ' (classOf b σ) = χ (classOf m σ) := by
  let j := m.lcmSigned b
  have hm : m.Divides j := m.divides_lcmSigned_left b
  have hb : b.Divides j := m.divides_lcmSigned_right b
  have loc (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ j.finite) :
      finiteExponents b v = finiteExponents j v ∨ 2 * natExp v d < finiteExponents b v := by
    have hl : m.finite ⊓ b.finite ≤ v.asIdeal := Ideal.le_of_dvd hv
    exact Or.inr (h.deep v (((v.isPrime.mul_le).mp (Ideal.mul_le_inf.trans hl)).elim
      (h.support v) id))
  obtain ⟨ψ,hψ⟩ := exists_factor_rayClassMap_of_lt hb hd h.real loc
    (χ.comp (rayClassMap hm)) (fun _ => hχ _)
  refine ⟨ψ,fun σ => ?_⟩
  rw [← classOf_map hb σ,← classOf_map hm σ]
  exact DFunLike.congr_fun hψ (classOf j σ)

/-- Pointwise equality of the restricted actions is equivalent to containment. -/
theorem le_of_classOf {E : IntermediateField K ℂ} [FiniteDimensional K E]
    (hf : ∀ σ : Gal(ℂ/K), classOf b σ = 1 → ∀ z ∈ E, σ z = z) : E ≤ ray b := by
  intro z hz
  have ha := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : E)).algHom E.val
  refine (mem_iff_fixed_complex (ray b) ha).mpr fun σ hs => hf σ ?_ _ hz
  apply ((cft K).artinEquiv b).injective
  rw [map_one,artin_classOf]
  exact (AlgEquiv.restrictNormal_eq_one_iff _ _).mpr hs

theorem Compresses.contains {E : IntermediateField K ℂ} [FiniteDimensional K E]
    [Normal K E] (h : Compresses m b d) (hd : 0 < d) (he : E ≤ ray m)
    (hexp : ∀ g : Gal(E/K), g^d = 1) : E ≤ ray b := by
  obtain ⟨ψ,hψ⟩ := h.factors hd (label he) (fun _ => hexp _)
  apply le_of_classOf
  intro σ hs
  specialize hψ σ
  rw [hs,map_one,label_classOf] at hψ
  exact (AlgEquiv.restrictNormal_eq_one_iff _ _).mp hψ.symm

end TorsionFields.Ray
