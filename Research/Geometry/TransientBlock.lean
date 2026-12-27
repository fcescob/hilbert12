import Research.Geometry.TransientBlockDescent
import Research.Geometry.TransientTree
import Research.Geometry.TransientLocus

/-! Simultaneous block fixation on a dense relative open of an arithmetic
subvariety. Only the auxiliary tree, not the local test opens, is fixed
before the rational place. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry NumberField Filter

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  [IsProper Y.π] {S : Set (Row K)}

/-- The good open in the conclusion works for all but finitely many rational
places. Each of the local test opens is allowed to depend on its own prime. -/
theorem exists_transient_block_open {x : Y.genericFiber}
    (hx : ∀ᶠ v : Place K in cofinite, Y.genericEnd (primeId v) x = x)
    (hl : ∀ r : Place K, Y.genericEnd (primeId r) x = x →
      ∃ V : Y.genericFiber.Opens, x ∈ V ∧ Y.TransientLocalTest x r V)
    (hs : ∀ᶠ ℓ : Place ℚ in cofinite, ∀ u ∈ blockKernel S ℓ,
      Fixes (recK K u) Y.stableSubsystem.model.finiteField) :
    ∃ U : Y.genericFiber.Opens, x ∈ U ∧ ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ,
      Y.supportPoint P ∈ U → Y.supportPoint P ∈ closure {x} → Y.FiniteOrbit P →
        Y.BlockTest S ℓ 1 P := by
  obtain ⟨v,hv,U,hU,ht⟩ := Y.exists_transient_tree x hx
  refine ⟨U,hU,?_⟩
  filter_upwards [Y.eventually_transient_placesAbove v hx,hs] with ℓ hr hℓ P hP hc ho
  obtain ⟨q,rfl,hd⟩ := ht P hP hc
  exact Y.blockTest_of_transient_tree hv hr (fun r h => hl r (hr r h).1) hℓ ho hd

/-- Eliminate the residual closed locus by applying the single-tree argument
at its generic points. -/
theorem eventually_blockTest_of_transient_local
    (hl : ∀ x : Y.genericFiber, (∀ᶠ v : Place K in cofinite, Y.genericEnd (primeId v) x = x) →
      ∀ r : Place K, Y.genericEnd (primeId r) x = x →
        ∃ V : Y.genericFiber.Opens, x ∈ V ∧ Y.TransientLocalTest x r V)
    (hs : ∀ᶠ ℓ : Place ℚ in cofinite, ∀ u ∈ blockKernel S ℓ,
      Fixes (recK K u) Y.stableSubsystem.model.finiteField) :
    ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.BlockTest S ℓ 1 P :=
  Y.eventually_blockTest_of_cofinite_fixed_open S fun x hx =>
    Y.exists_transient_block_open hx (hl x hx) hs

#print axioms exists_transient_block_open
#print axioms eventually_blockTest_of_transient_local
end TorsionFields.Geometry.Model
