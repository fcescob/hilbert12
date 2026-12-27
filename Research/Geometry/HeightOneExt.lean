import Research.Geometry.HeightOneExtDerivation
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Smooth.Fiber

noncomputable section

namespace TorsionFields.Geometry.HeightOneExt

open IsLocalRing
open scoped TensorProduct

/-- Over a perfect field a finite reduced algebra is a product of separable fields. -/
theorem formallyEtale_of_finite_reduced (K C : Type*) [Field K] [PerfectField K]
    [CommRing C] [Algebra K C] [Module.Finite K C] [IsReduced C] :
    Algebra.FormallyEtale K C := by
  have := IsArtinianRing.of_finite K C
  rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi C).restrictScalars K),
    Algebra.FormallyEtale.pi_iff]
  intro m
  let := Ideal.Quotient.field m.asIdeal
  exact Algebra.FormallyEtale.of_isSeparable K _

/-- Vanishing of the differentials of the special fiber implies vanishing of the
relative differentials by Nakayama, hence étaleness for finite flat algebras. -/
theorem etale_of_reduced_special_fiber (R C : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [PerfectField (ResidueField R)] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Module.Flat R C] (hred : IsReduced (ResidueField R ⊗[R] C)) :
    Algebra.Etale R C := by
  have := formallyEtale_of_finite_reduced (ResidueField R) (ResidueField R ⊗[R] C)
  have : Module.Finite R Ω[C⁄R] := Module.Finite.trans C _
  have : Algebra.FormallyUnramified R C := by
    constructor
    rw [← IsLocalRing.subsingleton_tensorProduct (R := R)]
    let : Algebra C (ResidueField R ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
    exact (KaehlerDifferential.tensorKaehlerEquivBase R (ResidueField R) C
      (ResidueField R ⊗[R] C)).injective.subsingleton
  have : Algebra.FinitePresentation R C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

/-- A height-one localization of a normal Noetherian domain is a DVR. -/
theorem dvr_at_height_one (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let R := Localization.AtPrime p
  have hdim : ringKrullDim R = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hp]
    rfl
  have hn : ¬ IsField R := fun h ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hdim)
  have hle : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have hnorm := isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hd : IsDedekindDomain R :=
    { hnorm with maximalOfPrime := fun {I} ↦ Ring.krullDimLE_one_iff_of_isPrime_bot.mp hle I }
  exact ((IsDiscreteValuationRing.TFAE R hn).out 3 1).mp hd

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]

/-- Local freeness in codimension one is automatic: localization preserves
torsion-freeness, and the localized base is a DVR. -/
theorem free_at_height_one (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B) := by
  have := dvr_at_height_one p hp
  let : Algebra B (Localization.AtPrime p ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have : Module.IsTorsionFree (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B) :=
    Module.IsTorsionFree.of_isLocalization A B p.primeCompl_le_nonZeroDivisors
  infer_instance

/-- A reduced generic fiber over a prime divisor with perfect residue field
makes the entire finite algebra étale over the corresponding DVR. -/
theorem etale_at_height_one_of_reduced (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    [PerfectField p.ResidueField] (hred : IsReduced (p.Fiber B)) :
    Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B) := by
  have := free_at_height_one (B := B) p hp
  let e := Algebra.TensorProduct.cancelBaseChange A (Localization.AtPrime p)
    p.ResidueField p.ResidueField B
  exact etale_of_reduced_special_fiber _ _ (isReduced_of_injective e e.injective)

variable {k : Type*} [Field k] [CharZero k] [Algebra k A] [Algebra k B]
  [IsScalarTower k A B] [IsIntegrallyClosed B]

/-- In characteristic zero, reduced fibers in codimension one suffice for the
unique extension of every base derivation to the finite normal domain. -/
theorem existsUnique_of_height_one_reduced
    (hred : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → IsReduced (p.Fiber B))
    (d : Derivation k A A) :
    ∃! D : Derivation k B B, ∀ a : A, D (algebraMap A B a) = algebraMap A B (d a) := by
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra _ _
  have := charZero_of_injective_algebraMap (algebraMap k (FractionRing A)).injective
  have := isAlgebraic_of_isFractionRing A B (FractionRing A) (FractionRing B)
  refine existsUnique_of_height_one_etale ?_ d
  intro p hp hheight
  have := charZero_of_injective_algebraMap (algebraMap k p.ResidueField).injective
  exact etale_at_height_one_of_reduced p hheight (hred p hheight)

#print axioms dvr_at_height_one
#print axioms free_at_height_one
#print axioms etale_at_height_one_of_reduced
#print axioms existsUnique_of_height_one_reduced

end TorsionFields.Geometry.HeightOneExt
