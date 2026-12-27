import Research.Geometry.OpenChartTests
import Research.Geometry.OpenChartUniform
import Research.Geometry.OpenChartEscape
import Research.Geometry.OpenChartEquality

/-! Ray continuity without properness. The integral part of the proof uses a
single boundary-avoiding inverse subtree; it need not control all inverse points. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Hilbert12 Filter
open OpenDisk Rigidity.InverseSpectrum PrimeSpectrum
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J] [DecidableEq J]
  (C : Y.OpenChart v p O J) {m : Modulus K} {t : PrimeSpectrum (R O J)}

omit [DecidableEq J] in
private lemma trans_inverse {x : PrimeSpectrum (R O J)}
    (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J)) (hx : x ∈ inverseOrbit C.D.f t) :
    x ∈ inverseOrbit C.D.f (OpenDisk.origin O J) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hx
  exact ⟨i+j,by rw [Function.iterate_add_apply,hj,hi]⟩

/-- The arithmetic content of the selected subtree. -/
def IntegralTree (t : PrimeSpectrum (R O J)) (w : Place K) : Prop :=
  ∀ x ∈ inverseOrbit C.D.f t, ∀ {D : Type} [Field D] [NumberField D] [Algebra K D]
    (P : Y.Pt D), Y.tangentPoint P = C.image x → ∀ u : Place D,
      u.asIdeal.LiesOver w.asIdeal → Y.IntegralAt P u

variable [complex : Algebra K ℂ]
include complex in
theorem eventually_fixed_tree (h : rayMonoid m ≤ C.returning)
    (hu : ∀ a : rayMonoid m, IsUnit (C.linear (Submonoid.inclusion h a)))
    (hs : m.realPlaces = Finset.univ) (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J))
    (hr : ∀ w : Place K, ¬m.finite ≤ w.asIdeal → C.IntegralTree t w)
    (x : PrimeSpectrum (R O J)) (hx : x ∈ inverseOrbit C.D.f t) :
    ∀ᶠ a : rayMonoid m in signedRayFilter m, ∀ u, C.endo (Submonoid.inclusion h a) u - u ∈ x.asIdeal := by
  have hx' := C.trans_inverse ht hx
  obtain ⟨P,hP⟩ := C.exists_point_image hx'
  obtain ⟨ho,hd⟩ := C.preperiodic_image hx' P hP
  have ha : ∀ᶠ a : rayMonoid m in signedRayFilter m, Y.act a.val P = P := by
    apply Y.eventually_fixed_of_integral hd ho hs
    intro D _ _ _ Q hQ w hw
    have he := hQ.trans hP
    refine ⟨?_,hr w hw x hx Q he⟩
    obtain ⟨r,hpos,hpow⟩ := prime_pow_mem_rayMonoid w hw
    obtain ⟨s,hspos,hfix⟩ := C.periodic_image h hu hx' Q he ⟨_,hpow⟩
    exact ⟨r*s,Nat.mul_pos hpos hspos,by rw [pow_mul]; exact hfix⟩
  exact ha.mono fun a hact => (C.image_fixed_iff (Submonoid.inclusion h a) P hP).mp hact

variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] (i : O →+* F)

/-- Change the matrix coefficients of the return action. -/
def matrices (h : rayMonoid m ≤ C.returning) : rayMonoid m →* Matrix J J F :=
  i.mapMatrix.toMonoidHom.comp (C.linear.comp (Submonoid.inclusion h))

include complex in
/-- The bad reduction support is fixed independently of the required precision. -/
theorem tendsto_matrices [Finite (ResidueField O)] (hi : ∀ x, ‖i x‖ ≤ 1)
    (h : rayMonoid m ≤ C.returning)
    (hu : ∀ a : rayMonoid m, IsUnit (C.linear (Submonoid.inclusion h a)))
    (hs : m.realPlaces = Finset.univ) (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J))
    (hr : ∀ w : Place K, ¬m.finite ≤ w.asIdeal → C.IntegralTree t w) :
    Tendsto (C.matrices i h) (signedRayFilter m) (𝓝 1) := by
  exact tendsto_jacobian (C.D.descendant_density C.D.etaleAt_origin ht) C.D.hp i hi
    (fun a => C.endo (Submonoid.inclusion h a)) (C.eventually_fixed_tree h hu hs ht hr)

section Witt
variable {k : Type} [Field k] [CharP k p] [Finite k] [IsReduced Y.X]
  (A : Y.OpenChart v p (WittVector p k) J)

omit complex in
/-- At the initially chosen ordinary point we may cut down to one affine
component. The nonzero denominator need not be a unit at the section. -/
theorem exists_integral_tree (hσ : A.D.σ = WittVector.frobeniusEquiv p k)
    {x : Y.X} {U : Y.X.Opens} (hz : A.q A.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x})
    (h : rayMonoid m ≤ A.returning)
    (hu : ∀ a : rayMonoid m, IsUnit (A.linear (Submonoid.inclusion h a))) :
    ∃ t, t ∈ inverseOrbit A.D.f (OpenDisk.origin (WittVector p k) J) ∧
      ∀ᶠ w : Place K in cofinite, A.IntegralTree t w := by
  have hx := A.step_fixes_generalization hz hU
  have hy : Y.ψ A.step (A.q A.y) = A.q A.y := by
    change (A.q ≫ Y.ψ A.step) A.y = _
    rw [← A.uq,Scheme.Hom.comp_apply,A.closed_fixed A.prime]
  obtain ⟨U₁,U₂,_,_,hz₁,hz₂,ha₁,ha₂,_,_,e,_,g,_,hg,hint⟩ := Y.exists_openBoundary hx hy hz hU
  obtain ⟨t,ht,hoff⟩ := A.exists_escape hσ hz₂ g (hg hz₂)
  exact ⟨t,ht,A.eventually_integralAt_image h hu (eventually_prime_pow_rayMonoid m) ht
    ha₁ ha₂ e hint hz₁ hoff⟩

include complex in
theorem exists_convergent_ray (hσ : A.D.σ = WittVector.frobeniusEquiv p k)
    {x : Y.X} {U : Y.X.Opens} (hz : A.q A.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x})
    (j : WittVector p k →+* F) (hj : ∀ a, ‖j a‖ ≤ 1) :
    ∃ (n : Modulus K) (h : rayMonoid n ≤ A.returning), n.realPlaces = Finset.univ ∧
      n.finite ≤ Ideal.span {(p : 𝓞 K)} ∧
      (∀ a : rayMonoid n, IsUnit (A.linear (Submonoid.inclusion h a))) ∧
      Tendsto (A.matrices j h) (signedRayFilter n) (𝓝 1) := by
  obtain ⟨m,hm,hum⟩ := A.exists_unit_ray
  obtain ⟨t,ht,hint⟩ := A.exists_integral_tree hσ hz hU hm hum
  obtain ⟨n,hn,hs,hp,hr⟩ := exists_test_modulus hint m (Fact.out : p.Prime)
  let h := (rayMonoid_le hn).trans hm
  have hu (a : rayMonoid n) : IsUnit (A.linear (Submonoid.inclusion h a)) :=
    hum (Submonoid.inclusion (rayMonoid_le hn) a)
  exact ⟨n,h,hs,hp,hu,A.tendsto_matrices j hj h hu hs ht hr⟩
end Witt

#print axioms eventually_fixed_tree
#print axioms tendsto_matrices
#print axioms exists_integral_tree
#print axioms exists_convergent_ray
end TorsionFields.Geometry.Model.OpenChart
