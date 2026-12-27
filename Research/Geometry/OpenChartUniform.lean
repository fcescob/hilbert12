import Research.Geometry.OpenBoundaryLift
import Research.Geometry.OpenChartPoint
import Research.Geometry.OpenSpread
import Research.Geometry.OpenUniform

/-! Uniform integrality on an inverse tree in the ordinary chart. We use the
whole inverse orbit of the origin for the return action, but require avoidance
of the denominator only on the subtree rooted at the chosen prime. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing OpenDisk PrimeSpectrum
open Rigidity.InverseSpectrum
open Filter (cofinite)

variable {K O J : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Fintype J] (C : Y.OpenChart v p O J)
  {S : Submonoid (Id K)} {t : PrimeSpectrum (R O J)}

private lemma comap_mem_inverseOrbit (a : C.returning)
    (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J)) :
    comap (C.endo a).toRingHom t ∈ inverseOrbit C.D.f (OpenDisk.origin O J) := by
  obtain ⟨n, hn⟩ := ht
  have hc : Function.Commute (comap C.D.f) (comap (C.endo a).toRingHom) :=
    fun x ↦ congrArg (fun g : R O J →+* R O J ↦ comap g x) (C.commute a).eq
  refine ⟨n, ?_⟩
  rw [hc.iterate_left n t, hn]
  apply PrimeSpectrum.ext
  ext u
  change MvPowerSeries.constantCoeff (C.endo a u) = 0 ↔ MvPowerSeries.constantCoeff u = 0
  rw [constantCoeff_of_centered (g := C.endo a) (C.constant a)]

variable [DecidableEq J] (hS : S ≤ C.returning)
  (hunit : ∀ a : S, IsUnit (C.linear (Submonoid.inclusion hS a)))

include hS hunit

/-- The unit derivative gives periodicity of the field-valued point itself,
not just its image in the underlying topological space. -/
theorem periodic_image {F : Type} [Field F] [Algebra K F]
    (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J)) (P : Y.Pt F)
    (hP : Y.tangentPoint P = C.image t) (a : S) :
    ∃ n : ℕ, 0 < n ∧ Y.act (a.val ^ n) P = P := by
  let b := Submonoid.inclusion hS a
  obtain rfl : ‹DecidableEq J› = fun x y ↦ Classical.propDecidable (x = y) := Subsingleton.elim _ _
  obtain ⟨n, hn, h⟩ := C.D.periodic_of_isUnit_jacobian (g := C.endo b)
    (C.constant b) (C.commute b) (hunit a) ht
  exact ⟨n, hn, (C.image_fixed_iff (b ^ n) P hP).mpr (by rw [map_pow]; exact h)⟩

/-- Off one finite set of base places every realization of every descendant
of `t` extends over every valuation ring above the place. -/
theorem eventually_integralAt_image
    (hf : ∀ᶠ r : Place K in cofinite, ∃ m : ℕ, 0 < m ∧ primeId r ^ m ∈ S)
    (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J))
    {U₁ U₂ : Y.X.Opens} (ha₁ : IsAffineOpen U₁) (ha₂ : IsAffineOpen U₂)
    (e : U₁ ≤ Y.ψ C.step ⁻¹ᵁ U₂) {h : Γ(Y.X,U₂)}
    (hint : let f := ((Y.ψ C.step).appLE U₂ U₁ e).hom
            letI := f.toAlgebra
            ∀ z : Γ(Y.X,U₁), ∃ n : ℕ, _root_.IsIntegral Γ(Y.X,U₂) (f h ^ n * z))
    (hy : C.q C.y ∈ U₁) (havoid : ∀ x ∈ inverseOrbit C.D.f t, C.image x ∈ Y.X.basicOpen h) :
    ∀ᶠ r : Place K in cofinite, ∀ x ∈ inverseOrbit C.D.f t,
      ∀ {D : Type} [Field D] [NumberField D] [Algebra K D] (P : Y.Pt D),
        Y.tangentPoint P = C.image x → ∀ w : Place D, w.asIdeal.LiesOver r.asIdeal →
        Y.IntegralAt P w := by
  filter_upwards [Y.eventually_integralAt_tangentPoint (C.image t),
    Y.eventually_integralAt_of_act S C.step (Y.X.basicOpen h) hf] with r hbase hstep
  intro x hx D _ _ _ P hP w hw
  let T (Q : Y.Pt D) : Prop :=
    ∃ s ∈ inverseOrbit C.D.f (OpenDisk.origin O J), Y.tangentPoint Q = C.image s
  have hs : ∀ Q, T Q → ∀ b ∈ S, T (Y.act b Q) := by
    rintro Q ⟨s, hs, hQ⟩ b hb
    let a : C.returning := ⟨b, hS hb⟩
    refine ⟨_, C.comap_mem_inverseOrbit a hs, ?_⟩
    change Y.ψ a.val (Y.tangentPoint Q) = _
    rw [hQ, C.image_act]
  have hp : ∀ Q, T Q → ∀ b ∈ S, ∃ n : ℕ, 0 < n ∧ Y.act (b ^ n) Q = Q := by
    rintro Q ⟨s, hs, hQ⟩ b hb
    exact C.periodic_image hS hunit hs Q hQ ⟨b, hb⟩
  have hdown := hstep T hs hp w hw (by
    rintro Q ⟨s, -, hQ⟩ Z hZ - hred
    refine integralAt_of_act ha₁ ha₂ e hint ?_ Z hZ hred
    rw [hQ]
    exact (C.image_specializes s).mem_open U₁.isOpen hy)
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x P with
  | zero =>
    change x = t at hn
    subst x
    exact hbase P hP w hw
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have he : Y.tangentPoint (Y.act C.step P) = C.image (comap C.D.f x) := by
      change Y.ψ C.step (Y.tangentPoint P) = _
      rw [hP, C.image_step]
    have hx' : comap C.D.f x ∈ inverseOrbit C.D.f (OpenDisk.origin O J) := by
      obtain ⟨k, hk⟩ := ht
      exact ⟨k + n, by rw [Function.iterate_add_apply, hn, hk]⟩
    have hx := (inverseOrbit_invariant C.D.f_origin _).mp hx'
    exact hdown P ⟨x, hx, hP⟩ ⟨_, hx', he⟩ (by rw [he]; exact havoid _ ⟨n, hn⟩)
      (ih _ _ he hn)

#print axioms periodic_image
#print axioms eventually_integralAt_image
end TorsionFields.Geometry.Model.OpenChart
