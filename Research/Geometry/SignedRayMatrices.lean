import Research.Geometry.SignedRayMatricesCore
import Research.Geometry.SignedRayAdditive
import Research.Geometry.SignedRayAlgebraic
import Research.Geometry.SignedRayCharacters

/-! Rigidity of finite-rational-span matrix representations on a signed ray. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter
open scoped Classical Topology

variable {K D F : Type} [Field K] [NumberField K] [Field D] [NumberField D] [IsGalois ℚ D]
  [NormedField F] [CharZero F] [IsAlgClosed F] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] {m : Modulus K}

/-- A single deeper ray, with no new finite places, works for all entries of
all pairs in the universal row kernel. -/
theorem matrix_signedRay_kernel (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
    (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p) (e : Emb D)
    (he : ∀ i, e.comp (j i) = i) (hs : m.realPlaces = Finset.univ)
    {J : Type} [Fintype J] [DecidableEq J] (M : rayMonoid m →* Matrix J J F)
    (hu : ∀ a, IsUnit (M a)) (hr : Module.Finite ℚ (Submodule.span ℚ (Set.range M)))
    (ht : Tendsto M (signedRayFilter m) (𝓝 1)) :
    ∃ n : Modulus K, Deeper m n ∧ ∀ a b : rayMonoid m, a.val ∈ rayMonoid n →
      b.val ∈ rayMonoid n → KernelRatio (allRows K) a.val b.val → M a = M b := by
  have hj : Function.Injective j := Function.LeftInverse.injective (g := e.comp) he
  exact signedRay_matrix_kernel_of_semisimple M hu hr ht
    (signedRay_matrix_semisimple M hu hr ht finite_span_div
      (additive_signedRay_zero ι j hm hp hj hs))
    (signedRay_kernel_eq ι j hm hp e he hs)

#print axioms matrix_signedRay_kernel
end TorsionFields.Geometry.RankTest
