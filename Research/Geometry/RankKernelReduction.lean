import Research.Geometry.RankKernelBlocks
import Research.Geometry.RankRigidity
import Mathlib.Topology.Algebra.Group.Units

/-! Passage between number-field characters and characters of subgroups of local units. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

variable {A B : Type*} [CommGroup A] [CommGroup B] {D : Type} [Field D]
  {p k m n : ℕ} [Fact p.Prime] {H : Subgroup ℤ_[p]ˣ}

/-- A nontrivial character of finite rank on the test points would put a full
independent array in the strictly smaller rank of its kernel. -/
theorem finite_rank_character_eq_one [NumberField D] (ι : D →+* ℚ_[p]) (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → H)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    (χ : (Fin k → H) →* B)
    (hfinite : ∀ x : Fin m → A, ∃ b : Fin m → ℤ, b ≠ 0 ∧ (∏ i, χ (d (x i)) ^ b i) = 1)
    (hker : χ ≠ 1 → ∃ g : Fin (k - 1) → Fin k → ℤ_[p], Principal g ∧
      ∀ z, χ z = 1 → (fun j => (z j).val.val) ∈ generated g) : χ = 1 := by
  by_contra hne
  have hk : k - 1 < k := by
    cases k with
    | zero =>
      apply False.elim ∘ hne
      refine MonoidHom.ext fun z => ?_
      rw [Subsingleton.elim z 1, map_one, MonoidHom.one_apply]
    | succ k => simp
  obtain ⟨g, hg, hkg⟩ := hker hne
  obtain ⟨y, hy, hyχ⟩ := independent_kernel_blocks τ hτ (χ.comp d) hfinite (tests k)
  exact not_inRank ι hy hk ⟨g, fun i j => (d (y i) j).val.val, hg,
    fun i j => hd (y i) j, fun i => hkg _ (hyχ i)⟩

/-- The pointwise algebraic lifts are automatically multiplicative by injectivity. -/
theorem lift_unit_character (ι : D →+* ℚ_[p]) (θ : A →* H)
    (hval : ∀ x : A, ∃ u : Dˣ, ι (u : D) = ((θ x).val.val : ℚ_[p])) :
    ∃ φ : A →* Dˣ, ∀ x, ι (φ x : D) = ((θ x).val.val : ℚ_[p]) := by
  choose f hf using hval
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · apply Units.ext
    apply ι.injective
    rw [hf, map_one, Units.val_one, map_one]
    rfl
  · intro x y
    apply Units.ext
    apply ι.injective
    rw [hf, map_mul, Units.val_mul, map_mul, hf, hf]
    rfl

/-- Transport the finite-rank relation to a continuous product character, then
transport its triviality back to the number field. -/
theorem character_relation_of_finite_rank (ι : D →+* ℚ_[p]) (d : A →* (Fin k → H))
    (f : Fin n → A →* Dˣ) (ψ : Fin n → (Fin k → H) →* H) (hψ : ∀ j, Continuous (ψ j))
    (hcompat : ∀ x j, ι (f j x : D) = ((ψ j (d x)).val.val : ℚ_[p])) (a : Fin n → ℤ)
    (hfinite : ∀ x : Fin m → A, ∃ b : Fin m → ℤ, b ≠ 0 ∧
      (∏ i, (∏ j, f j (x i) ^ a j) ^ b i) = 1)
    (hkill : ∀ θ : (Fin k → H) →* H, Continuous θ → (∀ x : Fin m → A,
      ∃ b : Fin m → ℤ, b ≠ 0 ∧ (∏ i, θ (d (x i)) ^ b i) = 1) → θ = 1) :
    ∀ x : A, (∏ j, f j x ^ a j) = 1 := by
  let ν : H →* ℚ_[p]ˣ := (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp H.subtype
  let μ : Dˣ →* ℚ_[p]ˣ := Units.map ι.toMonoidHom
  have hν : Function.Injective ν :=
    (Units.map_injective (f := (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom)
      (fun _ _ h => Subtype.ext h)).comp H.subtype_injective
  have hμ : Function.Injective μ := Units.map_injective ι.injective
  have heq (x : A) (j : Fin n) : ν (ψ j (d x)) = μ (f j x) :=
    Units.ext (hcompat x j).symm
  let θ : (Fin k → H) →* H := ∏ j, ψ j ^ a j
  have hθ (z) : θ z = ∏ j, ψ j z ^ a j := by
    simp only [θ, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
  have hθc : Continuous θ := by
    change Continuous (fun z => θ z)
    simp_rw [hθ]
    exact continuous_finsetProd _ fun j _ => (hψ j).zpow (a j)
  have hmap (x : A) : ν (θ (d x)) = μ (∏ j, f j x ^ a j) := by
    simp only [hθ, map_prod, map_zpow, heq]
  have ht : θ = 1 := by
    apply hkill θ hθc
    intro x
    obtain ⟨b, hb, hrel⟩ := hfinite x
    refine ⟨b, hb, hν ?_⟩
    simpa only [map_prod, map_zpow, hmap, map_one] using congrArg μ hrel
  intro x
  apply hμ
  rw [← hmap, ht, MonoidHom.one_apply, map_one, map_one]

#print axioms finite_rank_character_eq_one
#print axioms lift_unit_character
#print axioms character_relation_of_finite_rank

end TorsionFields.Geometry.RankTest
