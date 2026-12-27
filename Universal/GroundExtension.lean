import Universal.Ground

noncomputable section
namespace TorsionFields.Ground
open IntermediateField

variable {K : Type} [Field K] [Algebra K ℂ] {k : ℕ}

private lemma principal_integral (K : Type) [Field K] [Algebra K ℂ] (m : ℕ) [NeZero m] :
    IsIntegral K (principal m) := by
  apply IsIntegral.of_pow (NeZero.pos m)
  rw [(principal_primitive m).pow_eq_one]
  exact isIntegral_one

/-- One finite Galois field suffices for the target, the cyclotomic coordinate and
all the selected roots. The ambient complex extension need not be algebraic. -/
theorem exists_extension (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
    (L : IntermediateField K ℂ) [FiniteDimensional K L] (M : ℕ) [NeZero M]
    (a : Fin k → Block k) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ IsGalois K E ∧ L ≤ E ∧
      principal M ∈ E ∧ ∀ i, Holds x (a i) E := by
  let S : Set ℂ := insert (principal M) (Set.range (fun i => principal (a i).m) ∪
    ⋃ i, Set.range ((a i).root (algebraMap K ℂ x) 1))
  have hS : S.Finite :=
    ((Set.finite_range _).union (Set.finite_iUnion fun _ => Set.finite_range _)).insert _
  have : Finite S := hS.to_subtype
  have : FiniteDimensional K (adjoin K S) := by
    apply finiteDimensional_adjoin
    rintro z (rfl | ⟨i, rfl⟩ | hz)
    · exact principal_integral K M
    · exact principal_integral K (a i).m
    · obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.mp hz
      exact (a i).root_isIntegral x hx v
  let F := L ⊔ adjoin K S
  have : FiniteDimensional K F := finiteDimensional_sup _ _
  have hn : IsNormalClosure K F (normalClosure K F ℂ) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal K (normalClosure K F ℂ) := hn.normal
  have : CharZero K := (algebraMap K ℂ).charZero
  have hmem : S ⊆ normalClosure K F ℂ := fun _ hz =>
    F.le_normalClosure ((show adjoin K S ≤ F from le_sup_right) (subset_adjoin K S hz))
  refine ⟨normalClosure K F ℂ, inferInstance, ⟨⟩, (show L ≤ F from le_sup_left).trans
    F.le_normalClosure, hmem (Set.mem_insert _ _), fun i => ⟨?_, fun v => ?_⟩⟩
  · exact hmem (.inr (.inl ⟨i, rfl⟩))
  · exact hmem (.inr (.inr (Set.mem_iUnion.mpr ⟨i, v, rfl⟩)))

/-- Fixing the chosen primitive root detects the trivial cyclotomic action,
including at modulus one. -/
lemma cyc_eq_one_of_fixed {m : ℕ} [NeZero m] (σ : RingAut ℂ)
    (hσ : σ (principal m) = principal m) : cyc m σ = 1 := by
  apply Units.ext
  apply ZMod.val_injective m
  apply (principal_primitive m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyc_spec σ (principal_primitive m).pow_eq_one, hσ, ← map_one (cyc m),
    ← cyc_spec (1 : RingAut ℂ) (principal_primitive m).pow_eq_one]
  rfl

variable {x : K} {E : IntermediateField K ℂ}

lemma Holds.phase_eq_one_of_fixed {p : Block k} (hp : Holds x p E) (σ : Gal(ℂ/K))
    (hσ : ∀ z ∈ E, σ z = z) : p.phase (algebraMap K ℂ x) σ.toRingEquiv = 1 := by
  apply phaseOf_eq_one_of_equivariant (p.root_ne_zero _ 1)
  intro v
  rw [cyc_eq_one_of_fixed σ.toRingEquiv (hσ _ hp.1), one_mul]
  exact hσ _ (hp.2 v)

/-- The pointwise stabilizer of the auxiliary field acts trivially on every
cyclotomic and phase coordinate of the tuple. -/
theorem trivial_of_fixed {M : ℕ} [NeZero M] {a : Fin k → Block k}
    (hM : principal M ∈ E) (ha : ∀ i, Holds x (a i) E) (σ : Gal(ℂ/K))
    (hσ : ∀ z ∈ E, σ z = z) :
    cyc M σ.toRingEquiv = 1 ∧ ∀ i, (a i).phase (algebraMap K ℂ x) σ.toRingEquiv = 1 :=
  ⟨cyc_eq_one_of_fixed _ (hσ _ hM), fun i => (ha i).phase_eq_one_of_fixed σ hσ⟩

end TorsionFields.Ground
