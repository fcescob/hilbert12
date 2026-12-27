import Research.Geometry.VerticalDegreeQuasiFinite
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.EssFiniteType

/-! Dimension formula at a generic point of a principal special fiber. -/
namespace TorsionFields.Geometry.VerticalDegree
open Algebra MvPolynomial IsLocalRing

/-- A relation vanishing modulo the uniformizer can be divided through by it as
long as its image is regular. Krull intersection rules out a nonzero relation. -/
private lemma injective_of_reduction {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] (g : A →+* B) {p : A}
    (hp : g p ≠ 0) (hn : Ideal.span {p} ≠ ⊤) (hk : RingHom.ker g ≤ Ideal.span {p}) :
    Function.Injective g := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain _ hn]
  refine le_iInf fun n ↦ ?_
  rw [Ideal.span_singleton_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hk ha)
    have hb : b ∈ RingHom.ker g := by
      rw [RingHom.mem_ker, map_mul] at ha
      exact (mul_eq_zero.mp ha).resolve_left hp
    rw [pow_succ', Ideal.mem_span_singleton]
    exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp (ih hb))

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma quasiFinite_of_basis {R k L ι : Type*} [CommRing R] [Field k] [Field L]
    [Algebra R L] [Algebra k L] [EssFiniteType k L] {x : ι → L}
    (hx : IsTranscendenceBasis k x) (q : R →+* MvPolynomial ι k)
    (hs : Function.Surjective q) (he : algebraMap R L = (aeval x).toRingHom.comp q) :
    QuasiFinite R L := by
  let B := Algebra.adjoin k (Set.range x)
  let E := IntermediateField.adjoin k (Set.range x)
  have : Algebra.IsAlgebraic E L := hx.isAlgebraic_field
  have : EssFiniteType E L := .of_comp k E L
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : QuasiFinite B L := .trans B E L
  let i := hx.1.aevalEquiv.toRingEquiv.toRingHom.comp q
  let : Algebra R B := i.toAlgebra
  have : Module.Finite R B := RingHom.Finite.of_surjective i (hx.1.aevalEquiv.surjective.comp hs)
  have : IsScalarTower R B L := .of_algebraMap_eq fun r ↦
    (RingHom.congr_fun he r).trans (hx.1.aevalEquiv_apply_coe (q r)).symm
  exact .trans R B L

variable {O D : Type} [CommRing O] [CommRing D] [IsLocalRing O] [IsLocalRing D]
  [Algebra O D] [IsLocalHom (algebraMap O D)]

private lemma reduction_square {ι : Type} {x : ι → ResidueField D} {a : ι → D}
    (ha : ∀ i, residue D (a i) = x i) :
    (residue D).comp (aeval a : MvPolynomial ι O →ₐ[O] D).toRingHom =
      (aeval x).toRingHom.comp (MvPolynomial.map (residue O)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_C, aeval_C, ResidueField.algebraMap_residue]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_X, aeval_X, ha]

variable [IsDomain O] [IsNoetherianRing O] [IsDomain D] [EssFiniteType O D]

/-- The dimension formula over a DVR. Lift a transcendence basis of the special
component to the local ring. The resulting map to affine space is dominant by
Krull intersection, and quasi-finite by Zariski's main theorem. -/
theorem trdeg_eq_residue {p : O} (hp : maximalIdeal O = Ideal.span {p})
    (hne : algebraMap O D p ≠ 0)
    (hm : maximalIdeal D ∈ (Ideal.span {algebraMap O D p}).minimalPrimes) :
    trdeg O D = trdeg (ResidueField O) (ResidueField D) := by
  have : IsNoetherianRing D := EssFiniteType.isNoetherianRing O D
  have : EssFiniteType (ResidueField O) (ResidueField D) := by
    have h := (RingHom.essFiniteType_algebraMap (R := O) (S := D)).mpr inferInstance
    exact RingHom.essFiniteType_algebraMap.mp h.residueFieldMap
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis (ResidueField O) (ResidueField D)
  let x : s → ResidueField D := (↑)
  choose a ha using fun i : s ↦ residue_surjective (x i)
  let R := MvPolynomial s O
  let q : R →+* MvPolynomial s (ResidueField O) := MvPolynomial.map (residue O)
  let g : R →+* D := (aeval a : R →ₐ[O] D).toRingHom
  have he : (residue D).comp g = (aeval x).toRingHom.comp q := reduction_square ha
  have hg (b : O) : g (C b) = algebraMap O D b := aeval_C a b
  have hk : RingHom.ker q = Ideal.span {C p} := by
    rw [show q = MvPolynomial.map (residue O) from rfl, MvPolynomial.ker_map,
      ker_residue, hp, Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective g := by
    apply injective_of_reduction g (p := C p) (by rwa [hg])
    · rw [← hk]; exact RingHom.ker_ne_top q
    · rw [← hk]
      intro b hb
      apply (show Function.Injective (aeval x : MvPolynomial s (ResidueField O) →ₐ[ResidueField O]
        ResidueField D) from hs.1)
      change ((aeval x).toRingHom.comp q) b = _
      rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hb, map_zero, map_zero]
  let : Algebra R D := g.toAlgebra
  have : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower O R D := .of_algebraMap_eq fun b ↦ (hg b).symm
  have : EssFiniteType R D := .of_comp O R D
  have : QuasiFinite R (ResidueField D) := quasiFinite_of_basis hs q
    (MvPolynomial.map_surjective _ residue_surjective) he
  have : QuasiFinite R (D ⧸ maximalIdeal D) := ‹QuasiFinite R (ResidueField D)›
  have : QuasiFinite R D := by
    apply quasiFinite_of_local hm
    rw [Ideal.span_singleton_le_iff_mem, ← hg]
    apply Ideal.mem_map_of_mem
    change g (C p) ∈ maximalIdeal D
    rw [hg]
    exact hm.1.2 (Ideal.subset_span rfl)
  have hz : trdeg R D = 0 := trdeg_eq_zero_iff.mpr isAlgebraic_of_quasiFinite
  rw [← trdeg_add_eq O R, hz, add_zero, ← hs.cardinalMk_eq_trdeg]
  exact MvPolynomial.trdeg_of_isDomain.trans (Cardinal.lift_id _)

#print axioms trdeg_eq_residue
end TorsionFields.Geometry.VerticalDegree
