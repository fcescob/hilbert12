import Research.Geometry.RankRelativeKernelBasic
import Research.Geometry.RankRelativeGenerators
import Research.Geometry.RankRigidity

/-! Characters of finite rational rank for the topology induced by split test coordinates. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Filter Topology

variable {A : Type*} [CommGroup A] {D : Type} [Field D] [NumberField D]
  {p k : ℕ} [Fact p.Prime]

/-- The kernel must have full local rank. A single positive power therefore takes
all test points into its closure, which suffices by continuity at the identity. -/
theorem finite_rank_relative_pow_eq_one (hp : 2 < p) (hk : 0 < k) (ι : D →+* ℚ_[p])
    (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    {H : Type*} [CommGroup H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    (f : A →* H) (hf : Tendsto f (comap d (𝓝 1)) (𝓝 1)) {m : ℕ}
    (hfinite : ∀ x : Fin m → A, ∃ b : Fin m → ℤ, b ≠ 0 ∧ (∏ i, f (x i) ^ b i) = 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : A, f x ^ M = 1 := by
  rcases relative_dichotomy hp hk (d.comp f.ker.subtype) with ⟨g, hg, hgen⟩ | ⟨M, hM, hcl⟩
  · obtain ⟨y, hy, hyf⟩ := independent_kernel_blocks τ hτ f hfinite (tests k)
    exfalso
    apply not_inRank ι hy (show k - 1 < k from Nat.sub_lt hk Nat.one_pos)
    exact ⟨g, fun i j => (d (y i) j).val.val, hg, fun i j => hd (y i) j,
      fun i => hgen ⟨y i, hyf i⟩⟩
  · refine ⟨M, hM, fun x => ?_⟩
    rw [← map_pow]
    apply eq_one_of_mem_closure_kernel d f hf
    rw [map_pow]
    exact hcl (d x)

/-- No splitting condition on `E` is needed. After transport to `F` the finite-rank
character has bounded exponent, and the additive group of `F` is torsion-free. -/
theorem additive_relative_eq_one (hp : 2 < p) (hk : 0 < k) (ι : D →+* ℚ_[p])
    (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    {E F : Type} [Field E] [NumberField E] [NormedField F] [CharZero F]
    (ρ : E →+* F) (f : A →* Multiplicative E)
    (hf : Tendsto (fun x => ρ (f x).toAdd) (comap d (𝓝 1)) (𝓝 0)) : f = 1 := by
  let g := (AddMonoidHom.toMultiplicative ρ.toAddMonoidHom).comp f
  have hg : Tendsto g (comap d (𝓝 1)) (𝓝 1) := hf
  obtain ⟨M, hM, hpow⟩ := finite_rank_relative_pow_eq_one hp hk ι τ hτ d hd g hg
    (additive_image_block_relation ρ.toAddMonoidHom f)
  refine MonoidHom.ext fun x => Multiplicative.toAdd.injective ?_
  change (f x).toAdd = 0
  apply ρ.injective
  rw [map_zero]
  have hz : M • (g x).toAdd = 0 := by rw [← toAdd_pow, hpow, toAdd_one]
  exact (nsmul_eq_zero_iff_right hM.ne').mp hz

#print axioms finite_rank_relative_pow_eq_one
#print axioms additive_relative_eq_one

end TorsionFields.Geometry.RankTest
