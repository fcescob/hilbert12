import Research.Geometry.ControlInduction
import Research.Geometry.ReturnComparison

/-! Return comparison fixes the arithmetic support, even at ramified primes. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Filter

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

lemma supportPoint_change {D E : Type} [Field D] [Field E] [Algebra K D] [Algebra K E]
    (P : Y.Pt D) (i : D →ₐ[K] E) : Y.supportPoint (Y.change i P) = Y.supportPoint P := by
  have := genericMap_isPreimmersion K
  apply (pullback.fst Y.π (genericMap K K)).isEmbedding.injective
  change (Y.genericPoint (Y.change i P) ≫ pullback.fst Y.π (genericMap K K))
      (IsLocalRing.closedPoint E) =
    (Y.genericPoint P ≫ pullback.fst Y.π (genericMap K K)) (IsLocalRing.closedPoint D)
  rw [Y.genericPoint_fst, Y.genericPoint_fst]
  exact congrArg P.val (Subsingleton.elim _ _)

variable [IsProper Y.π] [Algebra K ℂ] {P : Y.Pt ℂ} {v : Place K}

/-- The arithmetic support is unchanged all along a prime cycle, since one
step on the cycle acts by Frobenius on a Galois field of definition. -/
theorem geometricEnd_supportPoint_of_returns (hr : Y.Returns P v) :
    Y.geometricEnd K (primeId v) (Y.supportPoint P) = Y.supportPoint P := by
  obtain ⟨E, _, _, Q, rfl⟩ := Y.galois_definition P (Y.defined_of_returns hr)
  have : NumberField E := NumberField.of_module_finite K E
  obtain ⟨w, hw⟩ := exists_place_above E v
  obtain ⟨σ, hσ⟩ := exists_frobAt v w hw
  have he := Y.compares_of_returns Q v ((Y.returns_change E.val Q v).mp hr) w σ hσ
  rw [Y.supportPoint_change]
  exact (Y.supportPoint_act (primeId v) Q).symm.trans
    ((congrArg Y.supportPoint he).trans (Y.supportPoint_change Q σ.toAlgHom))

theorem supportPoint_act_prime_pow_of_returns (hr : Y.Returns P v) (n : ℕ) :
    Y.supportPoint (Y.act (primeId v ^ n) P) = Y.supportPoint P := by
  rw [Y.supportPoint_act]
  exact Y.geometricEnd_pow_fixed (Y.geometricEnd_supportPoint_of_returns hr) n

theorem eventually_geometricEnd_supportPoint (ho : Y.FiniteOrbit P) :
    ∀ᶠ v : Place K in cofinite, Y.geometricEnd K (primeId v) (Y.supportPoint P) = Y.supportPoint P :=
  (Y.finiteOrbit_action P (Y.defined_of_finiteOrbit ho) ho).2.mono fun _ hr ↦
    Y.geometricEnd_supportPoint_of_returns hr

#print axioms geometricEnd_supportPoint_of_returns
#print axioms supportPoint_act_prime_pow_of_returns
#print axioms eventually_geometricEnd_supportPoint
end TorsionFields.Geometry.Model
