import Research.Geometry.Statement
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm

/-! Recovering the Frobenius divisor from a lower ideal bound and upper
bounds at the complex embeddings. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField IsDedekindDomain
open scoped Classical

variable {E : Type} [Field E] [NumberField E]
  {p g h : ℕ} {J : Ideal (𝓞 E)} {α b d : 𝓞 E}

/-- A fixed archimedean box contains finitely many algebraic integers. -/
theorem finite_bounded_integers (E : Type) [Field E] [NumberField E] (C : ℝ) :
    {x : 𝓞 E | ∀ τ : Emb E, ‖τ (x : E)‖ ≤ C}.Finite := by
  refine ((Embeddings.finite_of_norm_le E ℂ C).preimage
    (RingOfIntegers.coe_injective (K := E)).injOn).subset ?_
  exact fun x hx => ⟨x.isIntegral_coe, fun φ => hx φ.toRatAlgHom⟩

/-- Units modulo the integers away from `p` have trivial valuation at
every prime away from `p`. This does not require `p` to be unramified. -/
theorem intValuation_eq_one_of_unit_away
    (hu : ∀ n : ℕ, n ≠ 0 → n.Coprime p → IsUnit (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 E)}) d))
    (w : Place E) (hw : (p : 𝓞 E) ∉ w.asIdeal) : w.intValuation d = 1 := by
  obtain ⟨q,_,_,hq,hprime,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have hc : q.Coprime p := hprime.coprime_iff_not_dvd.mpr (by
    rintro ⟨k,rfl⟩
    exact hw (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hq))
  have he := (hu q hprime.ne_zero hc).map
    (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hq))
  rw [Ideal.Quotient.factor_mk] at he
  exact HeightOneSpectrum.intValuation_eq_one_iff.mpr
    (fun hd => he.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hd))

lemma absNorm_span_eq_prod_embeddings (d : 𝓞 E) :
    (Ideal.absNorm (Ideal.span {d}) : ℝ) = ∏ τ : Emb E, ‖τ (d : E)‖ := by
  rw [Ideal.absNorm_span_singleton, ← norm_prod, ← Algebra.norm_eq_prod_embeddings,
    ← Algebra.coe_norm_int, Nat.cast_natAbs, Int.cast_abs]
  change _ = ‖((Algebra.norm ℤ d : ℚ) : ℂ)‖
  rw [Complex.norm_ratCast, Rat.cast_intCast]

/-- The archimedean estimates bound the ideal norm, with no restriction
on the decomposition of `p`. -/
theorem absNorm_span_le_of_frob_bound (hdeg : Module.finrank ℚ E = 2 * g)
    (harch : ∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h) :
    Ideal.absNorm (Ideal.span {d}) ≤ (p ^ g) ^ h := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [absNorm_span_eq_prod_embeddings]
  calc
    _ ≤ ∏ _τ : Emb E, Real.sqrt p ^ h :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => harch τ)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card, hdeg, ← pow_mul,
        show h * (2 * g) = 2 * (g * h) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
        pow_mul, Nat.cast_pow, Nat.cast_pow]

private lemma coprime_of_absNorm {I H : Ideal (𝓞 E)}
    (h : (Ideal.absNorm I).Coprime (Ideal.absNorm H)) : IsCoprime I H := by
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.absNorm_eq_one_iff]
  apply Nat.eq_one_of_dvd_one
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd (Ideal.absNorm_dvd_absNorm_of_le le_sup_left)
    (Ideal.absNorm_dvd_absNorm_of_le le_sup_right)

/-- A correction whose norm is prime to `p` cannot absorb any of the
prescribed prime factors of `α^h`. -/
theorem pow_dvd_frob_span (hJ : Ideal.absNorm J = p ^ g)
    (hc : p.Coprime (Ideal.absNorm (Ideal.span {b}))) (he : α ^ h = b * d)
    (ha : J ∣ Ideal.span {α}) : J ^ h ∣ Ideal.span {d} := by
  have hcop : IsCoprime (J ^ h) (Ideal.span {b}) := by
    apply coprime_of_absNorm
    rw [map_pow, hJ]
    exact (hc.pow_left g).pow_left h
  apply hcop.dvd_of_dvd_mul_left
  rw [Ideal.span_singleton_mul_span_singleton, ← he, ← Ideal.span_singleton_pow]
  exact pow_dvd_pow_of_dvd ha _

/-- Divisibility plus the upper bound forces equality. The unit-away
condition is not needed here: the coprimality of the correction already
gives the full lower bound, leaving no room for any additional divisor. -/
theorem frob_span_eq_pow (hp : p.Prime) (hdeg : Module.finrank ℚ E = 2 * g)
    (hJ : Ideal.absNorm J = p ^ g) (hα : α ≠ 0) (he : α ^ h = b * d)
    (ha : J ∣ Ideal.span {α}) (harch : ∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h)
    (hlt : Ideal.absNorm (Ideal.span {b}) < p) : Ideal.span {d} = J ^ h := by
  have hbd : b * d ≠ 0 := he ▸ pow_ne_zero h hα
  obtain ⟨hb,hd⟩ := mul_ne_zero_iff.mp hbd
  have hbpos : 0 < Ideal.absNorm (Ideal.span {b}) := Nat.pos_of_ne_zero (by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot])
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hlt)
  obtain ⟨I,hI⟩ := pow_dvd_frob_span hJ hc he ha
  have hle := absNorm_span_le_of_frob_bound hdeg harch
  rw [hI, map_mul, map_pow, hJ] at hle
  have hle' : Ideal.absNorm I ≤ 1 := Nat.le_of_mul_le_mul_left
    (by rw [mul_one]; exact hle) (pow_pos (pow_pos hp.pos g) h)
  have hne : Ideal.absNorm I ≠ 0 := by
    intro hz
    rw [Ideal.absNorm_eq_zero_iff] at hz
    rw [hz, ← Ideal.zero_eq_bot, mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hI
    exact hd hI
  have hone : I = ⊤ := Ideal.absNorm_eq_one_iff.mp (le_antisymm hle' (Nat.pos_of_ne_zero hne))
  rw [hI, hone, ← Ideal.one_eq_top, mul_one]

#print axioms finite_bounded_integers
#print axioms intValuation_eq_one_of_unit_away
#print axioms absNorm_span_le_of_frob_bound
#print axioms pow_dvd_frob_span
#print axioms frob_span_eq_pow
end TorsionFields.Geometry.CMModel
