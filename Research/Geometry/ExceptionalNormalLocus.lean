import Research.Geometry.ExceptionalDegree
import Research.Geometry.ExceptionalOrbit

/-! The exceptional locus of a prime action on a normalized horizontal subvariety. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open VerticalBranch CoprimeLifting ExceptionalOrbit

private lemma generalizing_comap {A B : Type} [CommRing A] [CommRing B]
    [IsIntegrallyClosed A] [IsDomain B] (φ : A →+* B) (hi : Function.Injective φ)
    (hf : φ.Finite) : GeneralizingMap (PrimeSpectrum.comap φ) := by
  let := φ.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have : Module.Finite A B := hf
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance

/-- Finite dominant maps to normal varieties are open by going down. No flatness
assumption on the cover is needed. -/
theorem isOpenMap_of_finite_normal {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) : IsOpenMap f := by
  apply isOpenMap_of_generalizingMap
  intro x y hy
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hxV : x ∈ V := hx
  have hyU : y ∈ U := hy.mem_open U.isOpen hx
  have : Nonempty U := ⟨⟨f x, hx⟩⟩
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have := normal_sections hn hU
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have hg := generalizing_comap (f.app U).hom (f.app_injective U) (f.finite_app U hU)
  let i : (U : Set Y) ≃ₜ PrimeSpectrum Γ(Y, U) := hU.isoSpec.hom.homeomorph
  let j : (V : Set X) ≃ₜ PrimeSpectrum Γ(X, V) := hV.isoSpec.hom.homeomorph
  have he (z : V) : PrimeSpectrum.comap (f.app U).hom (j z) = i ⟨f z, z.property⟩ := by
    have e := IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU _ hV le_rfl z.property
    rw [Scheme.Hom.appLE_eq_app] at e
    exact e
  have h : i ⟨y, hyU⟩ ⤳ PrimeSpectrum.comap (f.app U).hom (j ⟨x, hxV⟩) := by
    rw [he]
    exact ((subtype_specializes_iff _ _).mpr hy).map i.continuous
  obtain ⟨q, hq, hq'⟩ := hg h
  obtain ⟨z, rfl⟩ := j.surjective q
  exact ⟨z, (subtype_specializes_iff _ _).mp (j.isInducing.specializes_iff.mp hq),
    congrArg Subtype.val (i.injective ((he z).symm.trans hq'))⟩

namespace Model
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (Y : Model K) {x : Y.geometricFiber L} {m : ℕ}
  (fix : ∀ a : Id K, Y.geometricEnd L (a ^ m) x = x)

/-- The non-dense scheme-point trees for a prime of the normalized action. -/
abbrev normalExceptional (v : Place K) : Set (Y.normalComponent x) :=
  exceptional (Y.poweredMap fix (primeId v))

lemma poweredMap_iterate (a : Id K) (n : ℕ) :
    ⇑(Y.poweredMap fix (a ^ n)) = (⇑(Y.poweredMap fix a))^[n] := by
  induction n with
  | zero => rw [pow_zero, Y.poweredMap_one]; rfl
  | succ n ih =>
    funext z
    rw [pow_succ, Y.poweredMap_mul, Scheme.Hom.comp_apply, Function.iterate_succ_apply, ← ih]

lemma poweredMap_commute (a b : Id K) :
    Function.Commute (Y.poweredMap fix a) (Y.poweredMap fix b) := by
  intro z
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Y.poweredMap_mul,
    ← Y.poweredMap_mul, mul_comm]

variable [IsProper Y.π]

lemma poweredMap_surjective (a : Id K) : Function.Surjective (Y.poweredMap fix a) := by
  let f := Y.poweredMap fix a
  have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  exact f.surjective

lemma poweredMap_isOpenMap (a : Id K) : IsOpenMap (Y.poweredMap fix a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y.normalBase x)
  exact isOpenMap_of_finite_normal _ (normalVariety_integrallyClosed _)

variable (hm : 0 < m) {W : (Y.normalComponent x).Opens}
  (hd : Dense (W : Set (Y.normalComponent x))) (he : ∀ a, Etale (Y.poweredMap fix a ∣_ W))
include hm he

private lemma generic_of_singleton (v : Place K) (n : ℕ) (hn : 0 < n)
    (y : Y.normalComponent x) (hy : y ∈ W)
    (hs : (⇑(Y.poweredMap fix (primeId v)))^[n] ⁻¹' {y} = {y}) :
    y = _root_.genericPoint (Y.normalComponent x) := by
  by_contra hne
  rw [← Y.poweredMap_iterate, Y.poweredMap_pow] at hs
  have hfix : (End.of (Y.poweredMap fix (primeId v)) ^ n).base y = y := by
    change y ∈ (End.of (Y.poweredMap fix (primeId v)) ^ n).base ⁻¹' {y}
    rw [hs]; exact Set.mem_singleton _
  have h := he (primeId v ^ n)
  rw [Y.poweredMap_pow] at h
  exact Y.normalReturn_pow_not_etale_of_singleton hm (fix (primeId v)) hn y hfix hne hs hy h

include hd

/-- The exceptional locus is proper closed, avoids the common étale open, and
is totally invariant under every ideal, not just under the given prime. -/
theorem normalExceptional_properties (v : Place K) :
    IsClosed (Y.normalExceptional fix v) ∧ Y.normalExceptional fix v ⊂ Set.univ ∧
      Disjoint (Y.normalExceptional fix v) (W : Set (Y.normalComponent x)) ∧
      ∀ a, Y.poweredMap fix a ⁻¹' Y.normalExceptional fix v = Y.normalExceptional fix v := by
  have : AlgebraicGeometry.IsNoetherian (Y.normalComponent x) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (Y.normalBase x)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (Y.normalBase x) }
  let f := Y.poweredMap fix (primeId v)
  have hs := Y.poweredMap_surjective fix (primeId v)
  have ho := Y.poweredMap_isOpenMap fix (primeId v)
  have hi : ∀ ⦃y z : Y.normalComponent x⦄, y ⤳ z → f y = f z → y = z :=
    fun _ _ h e ↦ (f.isDiscrete_preimage_singleton _).eq_of_specializes h e rfl
  have hg := Y.generic_of_singleton fix hm he v
  have hc := isClosed_exceptional f.continuous hs ho hi W.isOpen hg hd
  exact ⟨hc, exceptional_ssubset f.continuous hs ho hi W.isOpen hg hd,
    disjoint_exceptional f.continuous hs ho hi W.isOpen hg,
    fun a ↦ preimage_exceptional hc (Y.poweredMap fix a).continuous (Y.poweredMap_surjective fix a)
      (Y.poweredMap_commute fix a (primeId v))⟩

/-- Any good preimage forces nonexceptionality for every prime. -/
theorem notMem_normalExceptional_of_preimage (v : Place K) {a : Id K}
    {y z : Y.normalComponent x} (hy : y ∈ W) (hz : Y.poweredMap fix a y = z) :
    z ∉ Y.normalExceptional fix v := by
  obtain ⟨-, -, hdis, hpre⟩ := Y.normalExceptional_properties fix hm hd he v
  rw [← hz, ← Set.mem_preimage, hpre]
  exact fun h ↦ Set.disjoint_left.mp hdis h hy

/-- All primes have the same exceptional set: a dense tree for one of them
meets the common étale open, so the tree for any other prime is dense too. -/
theorem normalExceptional_eq (v w : Place K) :
    Y.normalExceptional fix v = Y.normalExceptional fix w := by
  suffices H : ∀ a b, Y.normalExceptional fix a ⊆ Y.normalExceptional fix b from
    Set.Subset.antisymm (H v w) (H w v)
  intro a b z hz hden
  obtain ⟨y, hy, hyW⟩ := hden.exists_mem_open W.isOpen hd.nonempty
  obtain ⟨n, hn⟩ := mem_inverseOrbit.mp hy
  rw [← Y.poweredMap_iterate] at hn
  exact Y.notMem_normalExceptional_of_preimage fix hm hd he a hyW hn hz

#print axioms poweredMap_isOpenMap
#print axioms normalExceptional_properties
#print axioms notMem_normalExceptional_of_preimage
#print axioms normalExceptional_eq
end Model
end TorsionFields.Geometry
