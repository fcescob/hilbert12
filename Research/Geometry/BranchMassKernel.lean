import Research.Geometry.BranchMass
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace TorsionFields.Geometry.BranchMass

open scoped nonZeroDivisors

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem height_le_one {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal (Polynomial A)) [I.IsPrime] (hC : ∀ a, Polynomial.C a ∈ I → a = 0) :
    I.height ≤ 1 := by
  have hd : Disjoint (↑(A⁰.map Polynomial.C) : Set (Polynomial A)) ↑I := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ h
    exact nonZeroDivisors.ne_zero ha (hC a h)
  let S := Polynomial (FractionRing A)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (A⁰.map Polynomial.C) S I
    inferInstance hd
  rw [← IsLocalization.height_map_of_disjoint (S := S) (A⁰.map Polynomial.C) I hd]
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _
    ⟨⟨hp, le_rfl⟩, fun _ hj _ => hj.2⟩

open MvPolynomial

variable {ι k : Type*} [Field k]

/-- If the remaining coordinates are algebraically independent, localizing in
them puts a nonzero kernel in a one-variable polynomial ring over a field.
Height is preserved, and unique factorization gives a prime generator back in
the original polynomial ring. -/
theorem exists_prime_kernel {S : Type*} [CommRing S] [IsDomain S] [Algebra k S]
    (φ : MvPolynomial ι k →ₐ[k] S) (t : ι) {g : MvPolynomial ι k}
    (hind : AlgebraicIndependent k fun i : {i // i ≠ t} => φ (X i.val))
    (hg : g ≠ 0) (hφ : φ g = 0) :
    ∃ q, Prime q ∧ RingHom.ker φ.toRingHom = Ideal.span {q} := by
  classical
  let E := (optionEquivLeft k {i // i ≠ t}).symm.trans (renameEquiv k (Equiv.optionSubtypeNe t))
  let I := RingHom.ker φ.toRingHom
  have hp : I.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hI : I ≠ ⊥ := by
    intro h
    have hm : g ∈ I := RingHom.mem_ker.mpr hφ
    rw [h, Ideal.mem_bot] at hm
    exact hg hm
  have hC : (φ.toRingHom.comp E.toRingEquiv.toRingHom).comp Polynomial.C =
      (aeval (R := k) fun i : {i // i ≠ t} => φ (X i.val)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change φ (E (Polynomial.C (C a))) = aeval _ (C a)
      simp [E, algHom_C]
    · intro i
      change φ (E (Polynomial.C (X i))) = aeval _ (X i)
      simp [E]
  have hheight : I.height = 1 := by
    refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hI))
    rw [← E.toRingEquiv.height_comap I]
    have := hp.comap E.toRingEquiv
    apply height_le_one
    intro a ha
    apply hind.eq_zero_of_aeval_eq_zero a
    change (aeval (R := k) fun i : {i // i ≠ t} => φ (X i.val)).toRingHom a = 0
    rw [← hC]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hheight
  exact ⟨_, Submodule.IsPrincipal.prime_generator_of_isPrime I hI,
    (Ideal.span_singleton_generator I).symm⟩

/-- Apply the kernel computation on the reduced divisor. The resulting prime
divides the reduced branch equation but none of the equations avoided by the
chosen point. -/
theorem exists_prime_factor {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    (f : MvPolynomial ι k →ₐ[k] R) (t : ι) {x b : R} {g : MvPolynomial ι k} {e : ℕ}
    (hx : Prime x) (hb : IsUnit b) (he : 0 < e) (hfg : f g = b * x ^ e)
    (hind : AlgebraicIndependent k fun i : {i // i ≠ t} =>
      Ideal.Quotient.mk (Ideal.span {x}) (f (X i.val))) :
    ∃ q, Prime q ∧ q ∣ g ∧ (∀ w, IsUnit (f w) → ¬ q ∣ w) ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f.toRingHom) = Ideal.span {q} := by
  have := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  let φ := (Ideal.Quotient.mkₐ k (Ideal.span {x})).comp f
  have hg : g ≠ 0 := by
    intro h
    exact mul_ne_zero hb.ne_zero (pow_ne_zero _ hx.ne_zero) (hfg.symm.trans (by rw [h, map_zero]))
  have hφ : φ g = 0 := by
    change Ideal.Quotient.mk (Ideal.span {x}) (f g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hfg]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
  obtain ⟨q, hq, hker⟩ := exists_prime_kernel φ t hind hg hφ
  have hdiv (w : MvPolynomial ι k) : q ∣ w ↔ φ w = 0 := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
    rfl
  refine ⟨q, hq, (hdiv g).mpr hφ, ?_, hker⟩
  intro w hu hd
  exact (hu.map (Ideal.Quotient.mk (Ideal.span {x}))).ne_zero ((hdiv w).mp hd)

#print axioms exists_prime_kernel
#print axioms exists_prime_factor

end TorsionFields.Geometry.BranchMass
