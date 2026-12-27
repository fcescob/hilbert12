import Research.Geometry.SmoothCompletion
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Local

/-! Relative parameters through a section of a formally smooth local algebra. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing KaehlerDifferential

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]

/-- The Jacobi–Zariski sequence detects formal étaleness of a map into a
formally smooth algebra when it induces an isomorphism on differentials. -/
theorem formallyEtale_of_bijective_differentials (O P R : Type*)
    [CommRing O] [CommRing P] [CommRing R] [Algebra O P] [Algebra P R] [Algebra O R]
    [IsScalarTower O P R] [Algebra.FormallySmooth O R]
    (h : Function.Bijective (mapBaseChange O P R)) : Algebra.FormallyEtale P R := by
  constructor
  · refine (subsingleton_iff_forall_eq 0).mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := map_surjective O P R y
    exact (exact_mapBaseChange_map O P R x).mpr (h.2 x)
  · refine (subsingleton_iff_forall_eq 0).mpr fun y ↦ ?_
    have hy : Algebra.H1Cotangent.δ O P R y = 0 := by
      apply h.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange O P R _).mpr ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ O P R y).mp hy
    rw [Subsingleton.elim x 0, map_zero]

/-- A tuple whose differentials are a basis is a formally étale polynomial chart. -/
theorem formallyEtale_aeval_of_basis [Algebra.FormallySmooth O R] {ι : Type*}
    (x : ι → R) (b : Module.Basis ι R Ω[R⁄O]) (hb : ∀ i, b i = D O R (x i)) :
    (MvPolynomial.aeval (R := O) x).toRingHom.FormallyEtale := by
  let P := MvPolynomial ι O
  let f := MvPolynomial.aeval (R := O) x
  let : Algebra P R := f.toRingHom.toAlgebra
  have : IsScalarTower O P R := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let a := (mvPolynomialBasis O ι).baseChange R
  have h : mapBaseChange O P R = (a.equiv b (Equiv.refl ι)).toLinearMap := by
    apply a.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb]
    dsimp only [a, P]
    rw [Module.Basis.baseChange_apply, mvPolynomialBasis_apply, mapBaseChange_tmul,
      one_smul, map_D]
    exact congrArg (D O R) (MvPolynomial.aeval_X x i)
  apply formallyEtale_of_bijective_differentials O P R
  rw [h]
  exact (a.equiv b (Equiv.refl ι)).bijective

variable [IsLocalRing O] [IsLocalRing R]

/-- A retraction onto the coefficient ring gives a rational closed point. -/
theorem residue_surjective_of_section (e : R →ₐ[O] O) :
    Function.Surjective (algebraMap O (ResidueField R)) := by
  intro y
  obtain ⟨r, rfl⟩ := residue_surjective y
  refine ⟨e r, ?_⟩
  change residue R (algebraMap O R (e r)) = residue R r
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact le_maximalIdeal (RingHom.ker_ne_top e) ((RingHom.sub_mem_ker_iff e).mpr (e.commutes _))

/-- Over a noetherian local ring, the coordinates of a pointed formally
unramified chart generate the section ideal, not just its cotangent space. -/
theorem ker_section_eq_span [IsNoetherianRing R] (e : R →ₐ[O] O) {ι : Type*}
    (x : ι → R) (hx : ∀ i, x i ∈ RingHom.ker e)
    (hf : (MvPolynomial.aeval (R := O) x).toRingHom.FormallyUnramified) :
    RingHom.ker e = Ideal.span (Set.range x) := by
  let P := MvPolynomial ι O
  let f := MvPolynomial.aeval (R := O) x
  let : Algebra P R := f.toRingHom.toAlgebra
  have : Algebra.FormallyUnramified P R := hf
  let J := Ideal.span (Set.range x)
  have hJ : J ≤ RingHom.ker e := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (RingHom.ker_ne_top e) hJ)
  let q := Ideal.Quotient.mk J
  have : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ J) := .of_surjective q Ideal.Quotient.mk_surjective
  let g := (Ideal.Quotient.mkₐ O J).comp ((Algebra.ofId O R).comp e)
  have h : g.comp f = (Ideal.Quotient.mkₐ O J).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (algebraMap O R (e (f (MvPolynomial.X i)))) = q (f (MvPolynomial.X i))
    rw [show f (MvPolynomial.X i) = x i from MvPolynomial.aeval_X x i,
      RingHom.mem_ker.mp (hx i), map_zero, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))).symm
  let g' : R →ₐ[P] R ⧸ J := ⟨g.toRingHom, fun p ↦ DFunLike.congr_fun h p⟩
  have hg : Ideal.Quotient.mkₐ P J = g' := by
    apply Algebra.FormallyUnramified.ext_of_iInf (maximalIdeal (R ⧸ J))
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top)
    intro r
    apply Ideal.Quotient.eq.mpr
    change q r - q (algebraMap O R (e r)) ∈ _
    rw [← map_sub]
    apply map_maximalIdeal_le q
    apply Ideal.mem_map_of_mem
    exact le_maximalIdeal (RingHom.ker_ne_top e)
      ((RingHom.sub_mem_ker_iff e).mpr (e.commutes _).symm)
  refine le_antisymm (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) hJ
  change (Ideal.Quotient.mkₐ P J) r = 0
  rw [hg]
  change q (algebraMap O R (e r)) = 0
  rw [RingHom.mem_ker.mp hr, map_zero, map_zero]

variable [Algebra.EssFiniteType O R] [Algebra.FormallySmooth O R]

/-- Choose exact differentials from the spanning family, then subtract the values
on the section. The number of parameters is the rank of the differential module. -/
theorem exists_formallyEtale_parameters (e : R →ₐ[O] O) :
    ∃ (n : ℕ) (x : Fin n → R), n = Module.finrank R Ω[R⁄O] ∧
      (∀ i, x i ∈ RingHom.ker e) ∧
      (MvPolynomial.aeval (R := O) x).toRingHom.FormallyEtale ∧
      Function.Surjective (algebraMap O (ResidueField R)) ∧
      (∀ i, x i ∈ maximalIdeal R) := by
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat (D O R) (span_range_derivation O R)
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite κ
  let u := Fintype.equivFin κ
  let t (i : Fin (Fintype.card κ)) := a (u.symm i)
  let x (i : Fin (Fintype.card κ)) := t i - algebraMap O R (e (t i))
  have hx (i) : x i ∈ RingHom.ker e := (RingHom.sub_mem_ker_iff e).mpr (e.commutes _).symm
  refine ⟨_, x, (Module.finrank_eq_card_basis b).symm, hx, ?_,
    residue_surjective_of_section e, fun i ↦ le_maximalIdeal (RingHom.ker_ne_top e) (hx i)⟩
  apply formallyEtale_aeval_of_basis x (b.reindex u)
  intro i
  rw [Module.Basis.reindex_apply, hb]
  change D O R (t i) = D O R (t i - algebraMap O R (e (t i)))
  rw [map_sub, Derivation.map_algebraMap, sub_zero]

variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- Formal coordinates on a smooth local algebra through a section over a complete
base. The equivalence takes the chosen generators of the section ideal to `Xᵢ`. -/
theorem exists_smooth_completion_parameters (e : R →ₐ[O] O) :
    ∃ (x : Fin (Module.finrank R Ω[R⁄O]) → R)
      (φ : AdicCompletion (maximalIdeal R) R ≃ₐ[O] MvPowerSeries (Fin (Module.finrank R Ω[R⁄O])) O),
      RingHom.ker e = Ideal.span (Set.range x) ∧
      ∀ i, φ (algebraMap R _ (x i)) = MvPowerSeries.X i := by
  obtain ⟨_, x, rfl, hx, hf, hr, hm⟩ := exists_formallyEtale_parameters e
  let P := MvPolynomial (Fin (Module.finrank R Ω[R⁄O])) O
  let f := MvPolynomial.aeval (R := O) x
  let : Algebra P R := f.toRingHom.toAlgebra
  have : IsScalarTower O P R := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale P R := hf
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing O R
  have : IsLocalHom (algebraMap O R) := by
    constructor
    intro a ha
    exact (show e (algebraMap O R a) = a from e.commutes a) ▸ ha.map e
  have hX (i) : algebraMap P R (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  have hm' (i) : algebraMap P R (MvPolynomial.X i) ∈ maximalIdeal R := (hX i).symm ▸ hm i
  refine ⟨x, smoothCompletionEquiv hr hm', ker_section_eq_span e x hx
    (inferInstanceAs (Algebra.FormallyUnramified P R)), fun i ↦ ?_⟩
  rw [← hX i, smoothCompletionEquiv_X]

/-- The completion is the power series ring in exactly the relative dimension. -/
theorem nonempty_smoothParametersEquiv (e : R →ₐ[O] O) :
    Nonempty (AdicCompletion (maximalIdeal R) R ≃ₐ[O]
      MvPowerSeries (Fin (Module.finrank R Ω[R⁄O])) O) := by
  obtain ⟨_, φ, _⟩ := exists_smooth_completion_parameters e
  exact ⟨φ⟩

/-- In particular, completion at a smooth rational point over a field is a domain. -/
theorem isDomain_completion_of_formallySmooth [IsDomain O] (e : R →ₐ[O] O) :
    IsDomain (AdicCompletion (maximalIdeal R) R) := by
  obtain ⟨φ⟩ := nonempty_smoothParametersEquiv e
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (Module.finrank R Ω[R⁄O])) O)
  exact φ.injective.isDomain φ

#print axioms formallyEtale_of_bijective_differentials
#print axioms formallyEtale_aeval_of_basis
#print axioms residue_surjective_of_section
#print axioms ker_section_eq_span
#print axioms exists_formallyEtale_parameters
#print axioms exists_smooth_completion_parameters
#print axioms nonempty_smoothParametersEquiv
#print axioms isDomain_completion_of_formallySmooth
end TorsionFields.Geometry.Disk
