import Research.Geometry.SignedRayCharacterCore
import Research.Geometry.SignedRayAlgebraic

/-! A multiplicative character of finite rational span is controlled by one
fixed-support refinement of the ray. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter
open scoped Classical Topology

variable {K D F : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  [IsGalois ℚ D] [NormedField F] [CharZero F] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] {m : Modulus K}

theorem signedRay_kernel_eq (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
    (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p)
    (e : Emb D) (he : ∀ i, e.comp (j i) = i) (hs : m.realPlaces = Finset.univ)
    (χ : rayMonoid m →* Fˣ)
    (hr : Module.Finite ℚ (Submodule.span ℚ (Set.range fun a => (χ a).val)))
    (ht : Tendsto (fun a => (χ a).val) (signedRayFilter m) (𝓝 1)) :
    ∃ n : Modulus K, Deeper m n ∧ ∀ a b : rayMonoid m, a.val ∈ rayMonoid n →
      b.val ∈ rayMonoid n → KernelRatio (allRows K) a.val b.val → χ a = χ b := by
  obtain ⟨E,hE,φ,hφ⟩ := exists_algebraic_character χ hr
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hp' : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  obtain ⟨n,hn,hc⟩ := eventually_signedRayFilter.mp (Metric.tendsto_nhds.mp ht _ hp')
  let i := Submonoid.inclusion hn.subset
  let θ := φ.comp i
  have hθ (a : rayMonoid n) : E.val.toRingHom (θ a).val = (χ (i a)).val := hφ _
  have hs' : n.realPlaces = Finset.univ := Finset.eq_univ_of_forall fun v =>
    hn.1.2 (by rw [hs]; exact Finset.mem_univ _)
  have hc' (a : rayMonoid n) : ‖E.val.toRingHom (θ a).val - 1‖ < (p : ℝ)⁻¹ := by
    rw [hθ,← dist_eq_norm_sub]
    exact hc (i a) a.property
  have ht' : Tendsto (fun a => E.val.toRingHom (θ a).val) (signedRayFilter n) (𝓝 1) := by
    simp_rw [hθ]
    exact ht.comp hn.tendsto
  refine ⟨n,hn,fun a b ha hb h => ?_⟩
  have hh := kernel_eq_of_close ι j (hn.1.1.trans hm) hp e he hs' E.val.toRingHom θ ht' hc'
    ⟨a.val,ha⟩ ⟨b.val,hb⟩ h
  apply Units.ext
  rw [← hφ,← hφ]
  exact congrArg (fun u : Eˣ => u.val.val) hh

#print axioms signedRay_kernel_eq
end TorsionFields.Geometry.RankTest
