import Research.Geometry.Base
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.TorsionFree

/-! A common denominator for the pullback on affine neighborhoods of a fixed
point of a component-preserving operator. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace

section Algebra

variable (R S : Type) [CommRing R] [CommRing S] [IsDomain R]

/-- A common denominator for generators clears every element after raising it
    to a power that may depend on the element. -/
private lemma exists_denominator [Algebra R S] [Algebra.FiniteType R S]
    [Algebra.IsAlgebraic R S] :
    ∃ h : R, h ≠ 0 ∧ ∀ t : S, ∃ n : ℕ, _root_.IsIntegral R (algebraMap R S h ^ n * t) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  obtain ⟨h, hh, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples R s
  refine ⟨h, hh, fun t ↦ ?_⟩
  have ht : t ∈ Algebra.adjoin R (s : Set S) := by rw [hs]; trivial
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, by rw [pow_one, ← Algebra.smul_def]; exact hi x hx⟩
  | algebraMap r =>
    exact ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_algebraMap⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ y, mul_comm (_ ^ m) (_ ^ n), mul_assoc]
    exact ((isIntegral_algebraMap.pow n).mul hm).add ((isIntegral_algebraMap.pow m).mul hn)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact hm.mul hn⟩

variable [IsDomain S] [FaithfulSMul ℤ R]

private lemma trdeg_away [Algebra R S] {r : R} (hr : r ≠ 0) [IsLocalization.Away r S] :
    Algebra.trdeg ℤ S = Algebra.trdeg ℤ R := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hr))
  have := IsLocalization.isAlgebraic S (.powers r)
  rw [← trdeg_add_eq ℤ R, trdeg_eq_zero_iff.mpr this, add_zero]

omit [IsDomain R] in
/-- Compare the two charts over `ℤ`, so that the tower law applies to the
    pullback without identifying either of the induced number field actions. -/
private lemma algebraic_of_eq_trdeg [Algebra.FiniteType ℤ R] [Algebra R S]
    (hi : Function.Injective (algebraMap R S)) (hd : Algebra.trdeg ℤ S = Algebra.trdeg ℤ R) :
    Algebra.IsAlgebraic R S := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have hf : Algebra.trdeg ℤ R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  apply trdeg_eq_zero_iff.mp
  apply le_zero_iff.mp
  rw [← Cardinal.add_le_add_iff_of_lt_aleph0 hf, zero_add, add_comm, trdeg_add_eq]
  exact hd.le

end Algebra

section Component

variable {X : Scheme.{0}} [IsReduced X] {x : X} {V : X.Opens}

private lemma mem_basicOpen_of_ne_zero (hV : (V : Set X) ⊆ closure {x})
    {s : Γ(X,V)} (hs : s ≠ 0) : x ∈ X.basicOpen s := by
  obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff s).not.mpr hs)
  exact (specializes_iff_mem_closure.mpr (hV (X.basicOpen_le s hy))).mem_open
    (X.basicOpen s).isOpen hy

private lemma component_domain (hV : (V : Set X) ⊆ closure {x}) {z : X} (hz : z ∈ V) :
    IsDomain Γ(X,V) := by
  have : Nonempty V := ⟨⟨z, hz⟩⟩
  have : NoZeroDivisors Γ(X,V) := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra! h
    have hx : x ∈ X.basicOpen (a * b) := by
      rw [X.basicOpen_mul]
      exact ⟨mem_basicOpen_of_ne_zero hV h.1, mem_basicOpen_of_ne_zero hV h.2⟩
    rw [(basicOpen_eq_bot_iff _).mpr hab] at hx
    exact hx
  exact NoZeroDivisors.to_isDomain _

private lemma component_injective (hV : (V : Set X) ⊆ closure {x})
    {W : X.Opens} (hx : x ∈ W) {g : X ⟶ X} (hg : g x = x) (e : W ≤ g ⁻¹ᵁ V) :
    Function.Injective (g.appLE V W e).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra h
  have hx' : x ∈ X.basicOpen (g.appLE V W e s) := by
    rw [Scheme.basicOpen_appLE, Opens.mem_inf, Scheme.Hom.mem_preimage, hg]
    exact ⟨hx, mem_basicOpen_of_ne_zero hV h⟩
  rw [(basicOpen_eq_bot_iff _).mpr hs] at hx'
  exact hx'

end Component

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

private lemma arithmetic_chart {V : Y.X.Opens} (hV : IsAffineOpen V) [IsDomain Γ(Y.X,V)] :
    Algebra.FiniteType ℤ Γ(Y.X,V) ∧ FaithfulSMul ℤ Γ(Y.X,V) := by
  let i := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv
  let : Algebra (𝓞 K) Γ(Y.X,V) := (i ≫ Y.π.appLE ⊤ V le_top).hom.toAlgebra
  have hi := ConcreteCategory.bijective_of_isIso i
  have hf : Algebra.FiniteType (𝓞 K) Γ(Y.X,V) :=
    (Y.π.finiteType_appLE (isAffineOpen_top _) hV le_top).comp (.of_surjective _ hi.2)
  have : Module.Flat (𝓞 K) Γ(Y.X,V) :=
    (RingHom.Flat.of_bijective (f := i.hom) hi).comp (Y.π.flat_appLE (isAffineOpen_top _) hV le_top)
  exact ⟨.trans inferInstance hf, .trans ℤ (𝓞 K) _⟩

/-- Take the source to be a principal open of the target chart. Restriction
preserves transcendence degree, while the operator acts dominantly on that
same component. Its pullback therefore has an algebraic generic extension. -/
theorem exists_openBoundary [IsReduced Y.X] {a : Id K} {x z : Y.X} {U : Y.X.Opens}
    (hx : Y.ψ a x = x) (hz : Y.ψ a z = z) (hzU : z ∈ U)
    (hU : (U : Set Y.X) ⊆ closure {x}) :
    ∃ U₁ U₂ : Y.X.Opens, U₁ ≤ U₂ ∧ U₂ ≤ U ∧ z ∈ U₁ ∧ z ∈ U₂ ∧
      IsAffineOpen U₁ ∧ IsAffineOpen U₂ ∧ IsDomain Γ(Y.X,U₁) ∧ IsDomain Γ(Y.X,U₂) ∧
      ∃ e : U₁ ≤ Y.ψ a ⁻¹ᵁ U₂,
        let f := ((Y.ψ a).appLE U₂ U₁ e).hom
        letI := f.toAlgebra
        Function.Injective f ∧ ∃ h : Γ(Y.X,U₂), h ≠ 0 ∧
          (∀ hz₂ : z ∈ U₂, Y.X.presheaf.germ U₂ z hz₂ h ≠ 0) ∧
          ∀ t : Γ(Y.X,U₁), ∃ n : ℕ, _root_.IsIntegral Γ(Y.X,U₂) (f h ^ n * t) := by
  obtain ⟨U₂, ha₂, hz₂, h₂U⟩ := exists_isAffineOpen_mem_and_subset hzU
  have hp : z ∈ Y.ψ a ⁻¹ᵁ U₂ := by rw [Scheme.Hom.mem_preimage, hz]; exact hz₂
  obtain ⟨r, e, hz₁⟩ := ha₂.exists_basicOpen_le ⟨z, hp⟩ hz₂
  let U₁ := Y.X.basicOpen r
  have h₁₂ : U₁ ≤ U₂ := Y.X.basicOpen_le r
  have ha₁ : IsAffineOpen U₁ := ha₂.basicOpen r
  have h₂ : (U₂ : Set Y.X) ⊆ closure {x} := h₂U.trans hU
  have h₁ : (U₁ : Set Y.X) ⊆ closure {x} := Set.Subset.trans h₁₂ h₂
  have hd₁ : IsDomain Γ(Y.X,U₁) := component_domain h₁ hz₁
  have hd₂ : IsDomain Γ(Y.X,U₂) := component_domain h₂ hz₂
  refine ⟨U₁, U₂, h₁₂, h₂U, hz₁, hz₂, ha₁, ha₂, hd₁, hd₂, e, ?_⟩
  obtain ⟨ht₂, hf₂⟩ := Y.arithmetic_chart ha₂
  have ht₁ := (Y.arithmetic_chart ha₁).1
  have hr : r ≠ 0 := (basicOpen_eq_bot_iff _).not.mp
    ((Opens.ne_bot_iff_nonempty _).mpr ⟨z, hz₁⟩)
  have heq : Algebra.trdeg ℤ Γ(Y.X,U₁) = Algebra.trdeg ℤ Γ(Y.X,U₂) := by
    have := ha₂.isLocalization_basicOpen r
    exact trdeg_away _ _ hr
  let f := ((Y.ψ a).appLE U₂ U₁ e).hom
  let := f.toAlgebra
  have hx₁ := (specializes_iff_mem_closure.mpr (hU hzU)).mem_open U₁.isOpen hz₁
  have hi : Function.Injective f := component_injective h₂ hx₁ hx e
  have : Algebra.IsAlgebraic Γ(Y.X,U₂) Γ(Y.X,U₁) := algebraic_of_eq_trdeg _ _ hi heq
  have : Algebra.FiniteType Γ(Y.X,U₂) Γ(Y.X,U₁) := .of_restrictScalars_finiteType ℤ _ _
  obtain ⟨h, hh, hint⟩ := exists_denominator Γ(Y.X,U₂) Γ(Y.X,U₁)
  refine ⟨hi, h, hh, fun hz' ↦ ?_, hint⟩
  let p : U₂ := ⟨z, hz'⟩
  let := Y.X.presheaf.algebra_section_stalk p
  have := ha₂.isLocalization_stalk p
  exact (map_ne_zero_iff (algebraMap Γ(Y.X,U₂) (Y.X.presheaf.stalk p))
    (IsLocalization.injective _ (ha₂.primeIdealOf p).asIdeal.primeCompl_le_nonZeroDivisors)).mpr hh

#print axioms exists_openBoundary
end TorsionFields.Geometry.Model
