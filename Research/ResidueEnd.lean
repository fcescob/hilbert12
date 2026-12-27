import Research.InverseSpectrum

namespace TorsionFields.Rigidity.InverseSpectrum

open PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- At the closed point the induced endomorphism of the finite residue field is bijective. -/
theorem degreeAtMax [IsLocalRing R] [Finite (IsLocalRing.ResidueField R)]
    {f : R →+* R} {P : PrimeSpectrum R} (hp : P.asIdeal = IsLocalRing.maximalIdeal R)
    (hP : TotallyFixed f P) : residueDegree f P = 1 := by
  let := f.toAlgebra
  have : P.asIdeal.LiesOver P.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.fixed.symm⟩
  have : P.asIdeal.IsMaximal := hp ▸ inferInstance
  have : Finite (R ⧸ P.asIdeal) := by
    rw [hp]
    exact ‹Finite (IsLocalRing.ResidueField R)›
  let := Ideal.Quotient.field P.asIdeal
  let := Ideal.Quotient.algebraOfLiesOver P.asIdeal P.asIdeal
  rw [residueDegree, Ideal.inertiaDeg_eq_of_isMaximal P.asIdeal P.asIdeal]
  apply Module.finrank_of_bijective_algebraMap
  exact Finite.injective_iff_bijective.mp (RingHom.injective _)

/-- A power map modulo `π` fixes every prime of the special fiber. Since `π` is
fixed, no point outside this fiber can map into it. -/
theorem verticalFixed {f : R →+* R} {π : R} (hfix : f π = π) {Q : ℕ} (hQ : 1 < Q)
    (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {π}) (P : PrimeSpectrum R) (hP : π ∈ P.asIdeal) :
    TotallyFixed f P := by
  have fixed (T : PrimeSpectrum R) (hT : π ∈ T.asIdeal) : comap f T = T := by
    apply PrimeSpectrum.ext
    ext x
    have hx : f x - x ^ Q ∈ T.asIdeal := (T.asIdeal.span_singleton_le_iff_mem.mpr hT) (hF x)
    refine Iff.trans ?_ (T.isPrime.pow_mem_iff_mem Q (Nat.zero_lt_of_lt hQ))
    exact ⟨fun h ↦ (T.asIdeal.sub_mem_iff_right h).mp hx,
      fun h ↦ (T.asIdeal.sub_mem_iff_left h).mp hx⟩
  intro T
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fixed P hP⟩
  have ht : f π ∈ T.asIdeal := show π ∈ (comap f T).asIdeal from h.symm ▸ hP
  rw [hfix] at ht
  exact (fixed T ht).symm.trans h

/-- Iteration raises the power on the special fiber to the corresponding exponent. -/
theorem verticalIterate {f : R →+* R} {π : R} {Q : ℕ}
    (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {π}) (n : ℕ) (x : R) :
    (f ^ n) x - x ^ (Q ^ n) ∈ Ideal.span {π} := by
  rw [← Ideal.Quotient.eq]
  induction n with
  | zero => simp [RingHom.one_def]
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, Ideal.Quotient.eq.mpr (hF _),
      map_pow, ih, ← map_pow, pow_succ, pow_mul]

end TorsionFields.Rigidity.InverseSpectrum
