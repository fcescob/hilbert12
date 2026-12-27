import Research.Geometry.WittChartAffine
import Research.Geometry.ChartTangentSeries

/-! Base change of an exact differential frame and translation through a section. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison
open TensorProduct KaehlerDifferential
local notation "D" => KaehlerDifferential.D

variable {R A O J : Type} [CommRing R] [CommRing A] [CommRing O]

section Ring
variable [Algebra R A]

/-- Read the linear part of any expansion with prescribed coordinates by
evaluating the corresponding coefficient of the Kähler differential. -/
theorem linear_coeff_of_basis (i : R →+* O) (T : A →+* MvPowerSeries J O)
    (hT : T.comp (algebraMap R A) = MvPowerSeries.C.comp i)
    (t : J → A) (b : Module.Basis J A Ω[A⁄R]) (hb : ∀ j, b j = D R A (t j))
    (ht : ∀ j, T (t j) = MvPowerSeries.X j + MvPowerSeries.C (MvPowerSeries.constantCoeff (T (t j))))
    (g : A) (k : J) :
    MvPowerSeries.coeff (Finsupp.single k 1) (T g) =
      MvPowerSeries.constantCoeff (T (b.repr (D R A g) k)) := by
  classical
  let e := MvPowerSeries.constantCoeff.comp T
  let := e.toAlgebra
  let := (e.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A O := .of_algebraMap_eq' rfl
  let d (a : A) := MvPowerSeries.coeff (Finsupp.single k 1) (T a)
  have hd (a a' : A) : d (a * a') = e a * d a' + e a' * d a := by
    unfold d
    rw [map_mul, ChartTangent.coeff_linear_mul]
    rfl
  have hd0 (r : R) : d (algebraMap R A r) = 0 := by
    change MvPowerSeries.coeff _ (T.comp (algebraMap R A) r) = 0
    rw [hT, RingHom.comp_apply]
    simp [MvPowerSeries.coeff_C]
  let δ : Derivation R A O := Derivation.mk' {
    toFun := d
    map_add' := fun a a' => by simp only [d, map_add]
    map_smul' := fun r a => by
      rw [Algebra.smul_def, hd, hd0, mul_zero, add_zero, Algebra.smul_def]
      rfl } (fun a a' => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact hd a a')
  have he : δ.liftKaehlerDifferential = (Algebra.linearMap A O).comp (b.coord k) := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      hb, Derivation.liftKaehlerDifferential_comp_D]
    change MvPowerSeries.coeff _ (T (t j)) = e (if j = k then 1 else 0)
    rw [ht, map_add, MvPowerSeries.coeff_index_single_X]
    simp [MvPowerSeries.coeff_C, eq_comm]
  change δ g = (Algebra.linearMap A O).comp (b.coord k) (D R A g)
  rw [← he, Derivation.liftKaehlerDifferential_comp_D]

variable [Algebra R O] [Algebra.Smooth R A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- An exact frame on an affine smooth algebra remains an exact frame after
extension of scalars and localization at any prime of the tensor product. -/
theorem basis_of_tensor_localization {S : Type} [CommRing S] [Algebra O S]
    (l : O ⊗[R] A →+* S) (hl : l.comp (algebraMap O _) = algebraMap O S)
    (q : PrimeSpectrum (O ⊗[R] A)) (hq : letI := l.toAlgebra; IsLocalization.AtPrime S q.asIdeal)
    (t : J → A) (b : Module.Basis J A Ω[A⁄R]) (hb : ∀ j, b j = D R A (t j)) :
    Algebra.EssFiniteType O S ∧ Algebra.FormallySmooth O S ∧
      ∃ c : Module.Basis J S Ω[S⁄O], ∀ j,
        c j = D O S (l (Algebra.TensorProduct.includeRight (t j))) := by
  let B := O ⊗[R] A
  let := l.toAlgebra
  have : IsScalarTower O B S := .of_algebraMap_eq' hl.symm
  have : IsLocalization.AtPrime S q.asIdeal := hq
  have : Algebra.EssFiniteType B S := .of_isLocalization S q.asIdeal.primeCompl
  have : Algebra.FormallyEtale B S := .of_isLocalization q.asIdeal.primeCompl
  let d := (b.baseChange B).map (tensorKaehlerEquiv R O A B)
  let E := tensorKaehlerEquivOfFormallyEtale O B S
  refine ⟨.comp O B S, .comp O B S, (d.baseChange S).map E, fun j => ?_⟩
  change _ = D O S (algebraMap B S (algebraMap A B (t j)))
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, ← E.eq_symm_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  unfold d
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb, tensorKaehlerEquiv_tmul_D, one_smul]

end Ring

section Affine
variable {X : Scheme.{0}} {π : X ⟶ Spec (.of R)} {i : R →+* O} {W : X.Opens}
  [Algebra R Γ(X, W)] {y : ↥(pullback π (sp i))}
local notation "j₁" => pullback.fst π (sp i)
local notation "π₁" => pullback.snd π (sp i)

/-- Linear coefficients in the translated chart are computed on the original
open, before base change. -/
theorem Chart.affineTaylor_linear (C : Chart π₁ y J) (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W)
    (t : J → Γ(X, W)) (b : Module.Basis J Γ(X, W) Ω[Γ(X, W)⁄R])
    (hb : ∀ j, b j = D R Γ(X, W) (t j))
    (hC : ∀ j, C.affineTaylor hy (t j) = MvPowerSeries.X j +
      MvPowerSeries.C (MvPowerSeries.constantCoeff (C.affineTaylor hy (t j)))) (g : Γ(X, W)) (k : J) :
    MvPowerSeries.coeff (Finsupp.single k 1) (C.affineTaylor hy g) =
      MvPowerSeries.constantCoeff (C.affineTaylor hy (b.repr (D R Γ(X, W) g) k)) :=
  linear_coeff_of_basis i _ (C.affineTaylor_base hW hA hy) t b hb hC g k

theorem affineGerm_smooth_basis [Algebra.Smooth R Γ(X, W)] (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W)
    (t : J → Γ(X, W)) (b : Module.Basis J Γ(X, W) Ω[Γ(X, W)⁄R])
    (hb : ∀ j, b j = D R Γ(X, W) (t j)) :
    let S := (pullback π (sp i)).presheaf.stalk y
    letI := (stalkBase π₁ y).toAlgebra
    Algebra.EssFiniteType O S ∧ Algebra.FormallySmooth O S ∧
      ∃ c : Module.Basis J S Ω[S⁄O], ∀ j, c j = D O S (affineGerm j₁ hy (t j)) := by
  let := (stalkBase π₁ y).toAlgebra
  let := i.toAlgebra
  obtain ⟨q, l, hl, hr, hq⟩ := exists_affineGermLocalization hW hA hy
  obtain ⟨hft, hs, c, hc⟩ := basis_of_tensor_localization l hl q hq t b hb
  refine ⟨hft, hs, c, fun j => ?_⟩
  rw [hc]
  exact congrArg (D O _) (RingHom.congr_fun hr (t j))

end Affine

section Center
variable [Finite J] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsLocalRing A] [Algebra O A] [IsNoetherianRing A] [Algebra.FormallySmooth O A]

/-- Translate prescribed parameters by their values on the section. The
Jacobi–Zariski criterion gives the formally étale polynomial chart. -/
theorem completion_of_exact_frame (e : A →ₐ[O] O) (s : J → A)
    (b : Module.Basis J A Ω[A⁄O]) (hb : ∀ j, b j = D O A (s j)) :
    let x := fun j => s j - algebraMap O A (e (s j))
    ∃ φ : AdicCompletion (maximalIdeal A) A ≃ₐ[O] MvPowerSeries J O,
      RingHom.ker e = Ideal.span (Set.range x) ∧
      ∀ j, φ (algebraMap A _ (x j)) = MvPowerSeries.X j := by
  let x := fun j => s j - algebraMap O A (e (s j))
  have hx (j) : x j ∈ RingHom.ker e := (RingHom.sub_mem_ker_iff e).mpr (e.commutes _).symm
  have hdx (j) : b j = D O A (x j) := by
    rw [hb, show x j = _ from rfl, map_sub, Derivation.map_algebraMap, sub_zero]
  let P := MvPolynomial J O
  let f := MvPolynomial.aeval (R := O) x
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower O P A := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale P A := formallyEtale_aeval_of_basis x b hdx
  have : IsLocalHom (algebraMap O A) := by
    constructor
    intro a ha
    exact (show e (algebraMap O A a) = a from e.commutes a) ▸ ha.map e
  have hX (j) : algebraMap P A (MvPolynomial.X j) = x j := MvPolynomial.aeval_X x j
  have hm (j) : algebraMap P A (MvPolynomial.X j) ∈ maximalIdeal A := by
    rw [hX]
    exact le_maximalIdeal (RingHom.ker_ne_top e) (hx j)
  refine ⟨smoothCompletionEquiv (residue_surjective_of_section e) hm,
    ker_section_eq_span e x hx (inferInstanceAs (Algebra.FormallyUnramified P A)), fun j => ?_⟩
  change smoothCompletionEquiv _ hm (algebraMap A _ (x j)) = _
  rw [← hX j, smoothCompletionEquiv_X]

end Center

#print axioms Chart.affineTaylor_linear
#print axioms affineGerm_smooth_basis
#print axioms completion_of_exact_frame
end TorsionFields.Geometry.Disk
