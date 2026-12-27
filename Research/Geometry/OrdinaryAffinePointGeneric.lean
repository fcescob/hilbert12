import Research.Geometry.OrdinaryAffinePointField
import Research.Geometry.OrdinaryAffineLift
import Research.Geometry.SmoothParameters
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalRing

/-! Going down for an étale coordinate chart produces a separating field point
on the special fibre below any given special prime. -/

namespace TorsionFields.Geometry.Disk
open KaehlerDifferential MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {A J : Type} [CommRing A] [Algebra ℤ_[p] A]

private lemma chart_reduction (t : J → A) {L : Type} [CommRing L] [CharP L p]
    (r : A →+* L) :
    letI := (ZMod.castHom (dvd_refl p) L).toAlgebra
    r.comp (aeval (R := ℤ_[p]) t).toRingHom =
      (aeval (R := ZMod p) (r ∘ t)).toRingHom.comp (MvPolynomial.map PadicInt.toZMod) := by
  let _ := (ZMod.castHom (dvd_refl p) L).toAlgebra
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_C, map_C]
    exact RingHom.congr_fun (padicInt_eq_toZMod (r.comp (algebraMap ℤ_[p] A))) c
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X, map_X, Function.comp_apply]

/-- An essentially finite type unramified algebra has separable residue field
extension over any subfield through which its coefficient ring maps. -/
private lemma residue_separable_over {P : Type} [CommRing P] [Algebra P A]
    [Algebra.FormallyUnramified P A] [Algebra.EssFiniteType P A] (q : Ideal A) [q.IsPrime]
    (F : Type) [Field F] [Algebra F q.ResidueField] (φ : P →+* F)
    (hφ : ∀ a, algebraMap P q.ResidueField a = algebraMap F q.ResidueField (φ a)) :
    Algebra.IsSeparable F q.ResidueField := by
  let _ := φ.toAlgebra
  have : IsScalarTower P F q.ResidueField := IsScalarTower.of_algebraMap_eq hφ
  have : Algebra.FormallyUnramified A q.ResidueField :=
    .comp A (Localization.AtPrime q) q.ResidueField
  have : Algebra.FormallyUnramified P q.ResidueField := .comp P A _
  have : Algebra.FormallyUnramified F q.ResidueField := .of_restrictScalars P F _
  have : Algebra.EssFiniteType P q.ResidueField := .comp P A _
  have : Algebra.EssFiniteType F q.ResidueField := .of_comp P F _
  exact Algebra.FormallyUnramified.isSeparable _ _

variable [Fintype J] [DecidableEq J]

/-- Every prime in the special fibre contains a prime where the divided determinant
is nonzero. No geometric irreducibility of the special fibre is needed. -/
theorem exists_ordinaryAffinePrime [Algebra.Smooth ℤ_[p] A] (m : Ideal A) [m.IsPrime]
    (hm : (p : A) ∈ m) (t g : J → A) (b : Module.Basis J A Ω[A⁄ℤ_[p]])
    (hb : ∀ i, b i = D ℤ_[p] A (t i)) :
    ∃ q : Ideal A, q ≤ m ∧ q.IsPrime ∧ (p : A) ∈ q ∧
      (ordinaryAffineMatrix (p := p) t g b).det ∉ q := by
  let P := MvPolynomial J ℤ_[p]
  let φ := aeval (R := ℤ_[p]) t
  let _ : Algebra P A := φ.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] P A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.FormallyEtale P A := formallyEtale_aeval_of_basis t b hb
  have : Algebra.FiniteType P A := .of_restrictScalars_finiteType ℤ_[p] _ _
  have : Algebra.Etale P A := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let u := MvPolynomial.map (σ := J) (PadicInt.toZMod (p := p))
  have hmchar : CharP m.ResidueField p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap A m.ResidueField)]
    exact Ideal.algebraMap_residueField_eq_zero.mpr hm
  have hle : RingHom.ker u ≤ m.under P := by
    intro x hx
    rw [Ideal.mem_under, ← Ideal.algebraMap_residueField_eq_zero]
    have he := RingHom.congr_fun (chart_reduction t (algebraMap A m.ResidueField)) x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero] at he
    exact he
  have : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
  obtain ⟨q, hqm, hq, hqp⟩ := Ideal.exists_ideal_le_liesOver_of_le m hle
  have heq : RingHom.ker u = q.under P := Ideal.over_def q _
  have hqp' : (p : A) ∈ q := by
    rw [← map_natCast (algebraMap P A), ← Ideal.mem_under, ← heq, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ p
  refine ⟨q, hqm, hq, hqp', ?_⟩
  let L := q.ResidueField
  let r := algebraMap A L
  have : CharP L p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast r]
    exact Ideal.algebraMap_residueField_eq_zero.mpr hqp'
  let _ := (PadicInt.toZMod (p := p)).toAlgebra
  let _ := (ZMod.castHom (dvd_refl p) L).toAlgebra
  have : IsScalarTower ℤ_[p] (ZMod p) L :=
    IsScalarTower.of_algebraMap_eq' (padicInt_eq_toZMod _)
  have hred (x : P) : r (algebraMap P A x) = aeval (R := ZMod p) (r ∘ t) (u x) :=
    RingHom.congr_fun (chart_reduction t r) x
  have ht : AlgebraicIndependent (ZMod p) (r ∘ t) := by
    rw [algebraicIndependent_iff]
    intro f hf
    have hsur : Function.Surjective (PadicInt.toZMod (p := p)) := by
      intro c
      exact ⟨c.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    obtain ⟨x, rfl⟩ := MvPolynomial.map_surjective _ hsur f
    change u x = 0
    rw [← RingHom.mem_ker, heq, Ideal.mem_under, ← Ideal.algebraMap_residueField_eq_zero]
    exact (hred x).trans hf
  let F := IntermediateField.adjoin (ZMod p) (Set.range (r ∘ t))
  let y (i : J) : F := ⟨r (t i), IntermediateField.mem_adjoin_of_mem _ (Set.mem_range_self i)⟩
  let ψ := (aeval (R := ZMod p) y).toRingHom.comp u
  have : Algebra.IsSeparable F L := by
    apply residue_separable_over q F ψ
    intro x
    rw [IsScalarTower.algebraMap_apply P A L, hred]
    change aeval (R := ZMod p) (r ∘ t) (u x) = F.val (aeval (R := ZMod p) y (u x))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  rw [← Ideal.algebraMap_residueField_eq_zero]
  exact ordinaryAffineMatrix_det_ne_zero_of_separable L t g b hb ht

#print axioms exists_ordinaryAffinePrime

end TorsionFields.Geometry.Disk
