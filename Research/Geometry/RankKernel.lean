import Research.Geometry.RankKernelReduction
import Research.Geometry.RankDirections
import Research.Geometry.RankGenerators

/-! Rigidity of continuous characters with algebraic values on independent test points. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

variable {A : Type*} [CommGroup A] {D : Type} [Field D] [NumberField D]
  {p k : ℕ} [Fact p.Prime]

/-- The additive group of a number field has finite rational rank, so its values
supply independent blocks in the kernel of any such additive character. -/
theorem add_character_eq_one (hp : 2 < p) (ι : D →+* ℚ_[p]) (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    (χ : (Fin k → U p) →* Multiplicative ℚ_[p]) (hχ : Continuous χ)
    (hval : ∀ x : A, ∃ u : D, ι u = (χ (d x)).toAdd) : χ = 1 :=
  finite_rank_character_eq_one ι τ hτ d hd χ (additive_block_relation ι (χ.comp d) hval)
    (add_kernel_generated hp χ hχ)

/-- A continuous principal-unit character whose test values have finite rank is trivial. -/
theorem finite_rank_unit_character_eq_one (hp : 2 < p) (ι : D →+* ℚ_[p])
    (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    (χ : (Fin k → U p) →* U p) (hχ : Continuous χ) {m : ℕ}
    (hfinite : ∀ x : Fin m → A, ∃ b : Fin m → ℤ, b ≠ 0 ∧
      (∏ i, χ (d (x i)) ^ b i) = 1) : χ = 1 :=
  finite_rank_character_eq_one ι τ hτ d hd χ hfinite
    (kernel_generated hp χ hχ)

/-- A single positive power of the character is an integral monomial in the
original characters on all test points, not just on a finite subfamily. -/
theorem character_monomial (hp : 2 < p) (ι : D →+* ℚ_[p]) (τ : Fin k → A →* Dˣ)
    (hτ : ∀ r : ℕ, ∃ x : Fin r → A, Independent (fun i j => (τ j (x i) : D)))
    (d : A →* (Fin k → U p)) (hd : ∀ x j, ι (τ j x : D) = ((d x j).val.val : ℚ_[p]))
    (χ : (Fin k → U p) →* U p) (hχ : Continuous χ)
    (hval : ∀ x : A, ∃ u : Dˣ, ι (u : D) = ((χ (d x)).val.val : ℚ_[p])) :
    ∃ (b : ℕ) (a : Fin k → ℤ), 0 < b ∧ ∀ x : A,
      ((χ (d x)).val.val : ℚ_[p]) ^ b = ι (∏ j, (τ j x : D) ^ a j) := by
  obtain ⟨φ, hφ⟩ := lift_unit_character ι (χ.comp d) hval
  let f : Fin (k + 1) → A →* Dˣ := Fin.cons φ τ
  rcases multiplicative_dichotomy f (tests (k + 1)) with ⟨a, ha, m, hm⟩ | ⟨x, hx⟩
  · let ψ : Fin (k + 1) → (Fin k → U p) →* U p :=
      Fin.cons χ (Pi.evalMonoidHom (fun _ : Fin k => U p))
    have hψ (j) : Continuous (ψ j) := by
      refine Fin.cases hχ (fun i => ?_) j
      exact continuous_apply i
    have hc (z j) : ι (f j z : D) = ((ψ j (d z)).val.val : ℚ_[p]) := by
      exact Fin.cases (hφ z) (hd z) j
    have hr := character_relation_of_finite_rank ι d f ψ hψ hc a hm
      (fun θ hθ ht => finite_rank_unit_character_eq_one hp ι τ hτ d hd θ hθ ht)
    obtain ⟨b, c, hb, hbc⟩ := monomial_of_relation φ τ (hτ 1) a ha hr
    refine ⟨b, c, hb, fun z => ?_⟩
    simpa only [Units.val_pow_eq_pow_val, map_pow, hφ, MonoidHom.comp_apply,
      Units.coe_prod, Units.val_zpow_eq_zpow_val] using congrArg (fun u : Dˣ => ι (u : D)) (hbc z)
  · obtain ⟨g, hg, hgen⟩ := graph_generated hp χ hχ
    let y (i : Fin (tests (k + 1))) : Fin (k + 1) → U p :=
      Fin.cons (χ (d (x i))) (d (x i))
    exfalso
    apply not_inRank ι hx (Nat.lt_succ_self k)
    refine ⟨g, fun i j => (y i j).val.val, hg, ?_, fun i => hgen (d (x i))⟩
    intro i j
    exact Fin.cases (hφ (x i)) (hd (x i)) j

#print axioms add_character_eq_one
#print axioms finite_rank_unit_character_eq_one
#print axioms character_monomial

end TorsionFields.Geometry.RankTest
