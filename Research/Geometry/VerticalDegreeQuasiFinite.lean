import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Passing from a zero-dimensional closed fiber to an algebraic generic extension. -/
namespace TorsionFields.Geometry.VerticalDegree
open Algebra IsLocalRing

variable {R A D : Type*} [CommRing R] [CommRing A] [CommRing D]

private lemma quasiFinite_of_nil_ker [Algebra R A] [Algebra R D] [IsNoetherianRing A]
    [QuasiFinite R D] (g : A →ₐ[R] D) (hs : Function.Surjective g)
    (hn : RingHom.ker g ≤ nilradical A) : QuasiFinite R A := by
  refine ⟨fun P _ ↦ ?_⟩
  let i := AlgHom.id P.ResidueField P.ResidueField
  have hi : Function.Surjective i := Function.surjective_id
  have hi' : RingHom.ker i = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  refine Module.finite_of_surjective_of_ker_le_nilradical (Algebra.TensorProduct.map i g)
    (Algebra.TensorProduct.map_surjective i g hi hs) ?_ ?_
  · rw [Algebra.TensorProduct.map_ker _ _ hi hs, hi', Ideal.map_bot, bot_sup_eq,
      Ideal.map_le_iff_le_comap]
    exact fun _ hx ↦ IsNilpotent.map (hn hx) _
  · rw [Algebra.TensorProduct.map_ker _ _ hi hs, hi', Ideal.map_bot, bot_sup_eq]
    exact Ideal.FG.map (IsNoetherian.noetherian _) _

variable [Algebra R D]

/-- Zariski's main theorem on a finite type presentation of the local ring.
The closed fiber may be nonreduced. -/
lemma quasiFinite_of_local [IsLocalRing D] [IsNoetherianRing D] [EssFiniteType R D]
    [QuasiFinite R (D ⧸ maximalIdeal D)]
    {I : Ideal D} (hm : maximalIdeal D ∈ I.minimalPrimes)
    (hi : I ≤ ((maximalIdeal D).under R).map (algebraMap R D)) : QuasiFinite R D := by
  let J := ((maximalIdeal D).under R).map (algebraMap R D)
  have hj : J ≤ maximalIdeal D := Ideal.map_comap_le
  have hrad : maximalIdeal D ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P hP ↦ hm.2 ⟨hP.2, hi.trans hP.1⟩ (le_maximalIdeal hP.2.ne_top)
  have hf : QuasiFinite R (D ⧸ J) := by
    refine quasiFinite_of_nil_ker (Ideal.Quotient.factorₐ R hj) (Ideal.Quotient.factor_surjective hj) ?_
    refine (Ideal.Quotient.factor_ker hj).trans_le (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    obtain ⟨n, hn⟩ := hrad hx
    exact ⟨n, (map_pow (Ideal.Quotient.mk J) x n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩
  let B := EssFiniteType.subalgebra R D
  let P := (maximalIdeal D).under B
  have hP : IsLocalization P.primeCompl D := by
    have he : P.primeCompl = EssFiniteType.submonoid R D := by
      ext b
      change ¬ ¬ IsUnit (algebraMap B D b) ↔ IsUnit (algebraMap B D b)
      exact not_not
    rw [he]
    exact EssFiniteType.isLocalization R D
  let e := (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) D).restrictScalars R
  have hw : WeaklyQuasiFiniteAt R P := by
    rw [weaklyQuasiFiniteAt_iff]
    refine (QuasiFinite.iff_of_algEquiv (Ideal.quotientEquivAlg _ J e ?_)).mpr hf
    rw [Ideal.map_map, show (e : Localization.AtPrime P →+* D).comp
      (algebraMap R (Localization.AtPrime P)) = algebraMap R D from e.toAlgHom.comp_algebraMap]
    exact congrArg (Ideal.map (algebraMap R D)) (Ideal.under_under (B := B) (maximalIdeal D)).symm
  exact (QuasiFinite.iff_of_algEquiv e).mp (QuasiFiniteAt.of_weaklyQuasiFiniteAt P)

/-- The extension of fraction fields of a dominant quasi-finite map is finite. -/
lemma isAlgebraic_of_quasiFinite [IsDomain R] [IsDomain D] [FaithfulSMul R D]
    [QuasiFinite R D] : Algebra.IsAlgebraic R D := by
  let L := FractionRing D
  let K := FractionRing R
  have hi : Function.Injective (algebraMap R L) := FaithfulSMul.algebraMap_injective _ _
  let : Algebra K L := (IsFractionRing.lift hi : K →+* L).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hi a).symm
  have : QuasiFinite R L := .trans R D L
  have : QuasiFinite K L := .of_restrictScalars R K L
  have : Module.Finite K L := .of_quasiFinite
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R L := .trans R K L
  exact .of_injective (IsScalarTower.toAlgHom R D L) (IsFractionRing.injective D L)

#print axioms quasiFinite_of_local
#print axioms isAlgebraic_of_quasiFinite
end TorsionFields.Geometry.VerticalDegree
