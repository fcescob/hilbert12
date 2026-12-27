import PadicCertificates

/-! # Rigidity of linear combinations of independent p-adic logarithms

The logarithm independence theorem applies to a whole rational basis of logarithms.
A derivation with finitely supported values then detects the coefficients in all but
finitely many columns, even when the coefficients themselves are transcendental.
-/

namespace TorsionFields.Rigidity

open Filter OAI.NumberTheory.Transcendence

/-- The p-adic logarithms of nonzero numbers algebraic over the rationals. -/
def algebraicLogs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ b : ℂ_[p], b ≠ 0 ∧ IsAlgebraic ℚ b ∧ PadicComplex.log b = x}

/-- Rational linear combinations of algebraic logarithms, plus algebraic constants. -/
noncomputable def logarithmicPeriods (p : ℕ) [Fact p.Prime] : Submodule ℚ ℂ_[p] :=
  Submodule.span ℚ (algebraicLogs p) ⊔ (algebraicClosure ℚ ℂ_[p]).toSubmodule

variable {p : ℕ} [Fact p.Prime]

private theorem derivation_algebraic (d : Derivation ℚ ℂ_[p] (ℂ_[p] →₀ ℂ_[p]))
    {c : ℂ_[p]} (hc : IsAlgebraic ℚ c) : d c = 0 := by
  rw [← d.liftKaehlerDifferential_comp_D, Fields.D_eq_zero.mpr hc, map_zero]

/-- Use the logarithms themselves as coordinate labels, padding by zero off the basis. -/
private theorem log_derivation {κ : Type*} {x : κ → ℂ_[p]}
    (hx : ∀ k, x k ∈ algebraicLogs p) (hli : LinearIndependent ℚ x) :
    ∃ d : Derivation ℚ ℂ_[p] (ℂ_[p] →₀ ℂ_[p]),
      (∀ k, d (x k) = Finsupp.single (x k) 1) ∧
      ∀ y ∈ logarithmicPeriods p, ∀ z, ∃ q : ℚ, d y z = q := by
  classical
  obtain ⟨B, hB, hxB, hspan, hind⟩ := exists_linearIndepOn_id_extension
    hli.linearIndepOn_id (Set.range_subset_iff.mpr hx)
  choose b hb hbAlg hbLog using fun u : B => hB u.property
  have he : PadicComplex.log ∘ b = ((↑) : B → ℂ_[p]) := funext hbLog
  have hai : AlgebraicIndependent ℚ ((↑) : B → ℂ_[p]) := by
    rw [← he]
    apply AlgebraicIndependent.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ_[p])).injective
    apply PadicLogarithms.algebraicIndependent_logarithms p B b hb hbAlg
    rw [he]
    exact hind
  obtain ⟨d, hd⟩ := Fields.exists_derivation hai
    (fun u : B => Finsupp.single (u : ℂ_[p]) (1 : ℂ_[p]))
  have hdB (u : ℂ_[p]) (hu : u ∈ B) : d u = Finsupp.single u 1 := hd ⟨u, hu⟩
  refine ⟨d, fun k => hdB _ (hxB (Set.mem_range_self k)), ?_⟩
  intro y hy z
  obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, derivation_algebraic d (mem_algebraicClosure_iff.mp hc), add_zero]
  have hlB : l ∈ Submodule.span ℚ B := Submodule.span_le.mpr hspan hl
  clear hy hl
  induction hlB using Submodule.span_induction with
  | mem u hu =>
    rw [hdB u hu, Finsupp.single_apply]
    split
    · exact ⟨1, Rat.cast_one.symm⟩
    · exact ⟨0, Rat.cast_zero.symm⟩
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨q, hq⟩ := hu
    obtain ⟨r, hr⟩ := hv
    exact ⟨q + r, by rw [map_add, Finsupp.add_apply, hq, hr, Rat.cast_add]⟩
  | smul q u _ hu =>
    obtain ⟨r, hr⟩ := hu
    refine ⟨q * r, ?_⟩
    rw [d.map_smul, Finsupp.smul_apply, hr, ← Rat.cast_smul_eq_qsmul ℂ_[p], smul_eq_mul,
      Rat.cast_mul]

variable {ι J : Type*} [Fintype ι]

/-- Outside finitely many columns, a single combination detects rationality or
vanishing of every coefficient. The exceptional set can depend on the coefficients. -/
theorem padicLog_coefficients_eventually {x : ι × J → ℂ_[p]}
    (hx : ∀ k, x k ∈ algebraicLogs p) (hli : LinearIndependent ℚ x) (β : ι → ℂ_[p]) :
    ∀ᶠ j in cofinite,
      ((∑ i, β i * x (i, j)) ∈ logarithmicPeriods p → ∀ i, ∃ q : ℚ, β i = q) ∧
      (IsAlgebraic ℚ (∑ i, β i * x (i, j)) → ∀ i, β i = 0) := by
  classical
  obtain ⟨d, hd, hrat⟩ := log_derivation hx hli
  have hclean : ∀ᶠ j in cofinite, ∀ i k, d (β k) (x (i, j)) = 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have hinj : Function.Injective (fun j => x (i, j)) :=
      fun _ _ h => congrArg Prod.snd (hli.injective h)
    exact eventually_cofinite.mpr (((d (β k)).support.finite_toSet.preimage hinj.injOn).subset
      (fun _ h => Finsupp.mem_support_iff.mpr h))
  refine hclean.mono fun j hj => ?_
  have hcoord (i : ι) : d (∑ k, β k * x (k, j)) (x (i, j)) = β i := by
    simp [Finsupp.finsetSum_apply, Derivation.leibniz, hd, hj, Finsupp.single_apply,
      hli.injective.eq_iff, smul_eq_mul]
  constructor
  · intro hy i
    rw [← hcoord i]
    exact hrat _ hy _
  · intro hy i
    rw [← hcoord i, derivation_algebraic d hy, Finsupp.zero_apply]

variable [Infinite J] {a : ι → J → ℂ_[p]}
  (ha : ∀ i j, a i j ≠ 0) (halg : ∀ i j, IsAlgebraic ℚ (a i j))
  (hli : LinearIndependent ℚ (fun k : ι × J => PadicComplex.log (a k.1 k.2)))
  (β : ι → ℂ_[p])

include ha halg hli

/-- If every column gives an algebraic constant plus a rational combination of
logarithms of algebraic numbers, all fixed coefficients are rational. -/
theorem padicLog_coefficients_rational
    (hy : ∀ j, (∑ i, β i * PadicComplex.log (a i j)) ∈ logarithmicPeriods p) :
    ∀ i, ∃ q : ℚ, β i = q := by
  obtain ⟨j, hj⟩ := (padicLog_coefficients_eventually
    (fun k => ⟨a k.1 k.2, ha _ _, halg _ _, rfl⟩) hli β).exists
  exact hj.1 (hy j)

/-- If every column gives an algebraic number, all fixed coefficients vanish. -/
theorem padicLog_coefficients_zero
    (hy : ∀ j, IsAlgebraic ℚ (∑ i, β i * PadicComplex.log (a i j))) :
    ∀ i, β i = 0 := by
  obtain ⟨j, hj⟩ := (padicLog_coefficients_eventually
    (fun k => ⟨a k.1 k.2, ha _ _, halg _ _, rfl⟩) hli β).exists
  exact hj.2 (hy j)

#print axioms padicLog_coefficients_eventually
#print axioms padicLog_coefficients_rational
#print axioms padicLog_coefficients_zero

end TorsionFields.Rigidity
