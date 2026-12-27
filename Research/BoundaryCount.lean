import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Ring

/-! Counting nonintegral points in a tower. All proportions are expressed by
cross multiplication; no choices of measures or enumerations are needed. -/
namespace TorsionFields.Rigidity.Boundary

open Set Function

section Fiber

variable {X Y : Type*} {F : X → Y}

/-- The common degree is allowed to vary with the level. -/
def UniformFibers (F : X → Y) : Prop := ∃ d : ℕ, ∀ y, (F ⁻¹' {y}).ncard = d

/-- On finite torsion groups, surjectivity of the transition homomorphism
suffices; the common degree is exactly the kernel order. -/
@[to_additive uniformFibers_of_surjective_addHom]
theorem uniformFibers_of_surjective [Group X] [Group Y] {f : X →* Y}
    (hf : Surjective f) : UniformFibers f := by
  refine ⟨Nat.card f.ker, fun y => ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hf y)

variable [Finite X] [Finite Y]

theorem ncard_preimage {d : ℕ} (h : ∀ y, (F ⁻¹' {y}).ncard = d) (s : Set Y) :
    (F ⁻¹' s).ncard = s.ncard * d := by
  have hs := s.toFinite
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha _ ih =>
    have hd : Disjoint {a} s := disjoint_singleton_left.mpr ha
    rw [← singleton_union, preimage_union, ncard_union_eq (hd.preimage F), h, ih,
      ncard_union_eq hd, ncard_singleton, Nat.add_mul, one_mul]

/-- Count whole fibers above nonintegral parents or exceptional integral
parents. In particular there is no assumption on the distribution of their
children inside a fiber. -/
theorem parent_count (hF : UniformFibers F) {I' : Set X} {I E : Set Y}
    (hparent : ∀ x ∉ I', F x ∈ I → F x ∈ E) :
    ∃ d : ℕ, Nat.card X = Nat.card Y * d ∧ I'ᶜ.ncard ≤ (Iᶜ.ncard + E.ncard) * d := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨d, by simpa using ncard_preimage hd univ, ?_⟩
  have sub : I'ᶜ ⊆ F ⁻¹' (Iᶜ ∪ E) := by
    intro x hx
    by_cases h : F x ∈ I
    · exact Or.inr (hparent x hx h)
    · exact Or.inl h
  apply (ncard_le_ncard sub).trans
  rw [ncard_preimage hd]
  exact Nat.mul_le_mul_right d (ncard_union_le _ _)

end Fiber

section Tower

variable {T : ℕ → Type*} [∀ j, Finite (T j)]
  {F : ∀ j, T (j + 1) → T j} {I E : ∀ j, Set (T j)} {N q c : ℕ}

/-- The unused tail allowance at level `j` is `2c/q^j`. Charging one
exceptional set leaves at least `2c/q^(j+1)` for the subsequent steps. -/
private theorem next_estimate {u t M b e d b' M' : ℕ} (hq : 2 ≤ q)
    (hM : M' = M * d) (hb : b' ≤ (b + e) * d) (he : u * e ≤ c * M)
    (ih : u * b + 2 * c * M ≤ t * (2 * c * M)) :
    u * q * b' + 2 * c * M' ≤ t * q * (2 * c * M') := by
  subst M'
  calc
    _ ≤ u * q * ((b + e) * d) + 2 * c * (M * d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hb) le_rfl
    _ = (q * (u * b + u * e) + 2 * (c * M)) * d := by ring
    _ ≤ (q * (u * b + c * M) + q * (c * M)) * d :=
      Nat.mul_le_mul_right d (Nat.add_le_add
        (Nat.mul_le_mul_left q (Nat.add_le_add le_rfl he)) (Nat.mul_le_mul_right _ hq))
    _ = q * (u * b + 2 * c * M) * d := by ring
    _ ≤ q * (t * (2 * c * M)) * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left q ih)
    _ = _ := by ring

/-- Starting with the entire level `N`, the proportion missing on *every*
later level is bounded by `2c/q^N`. -/
theorem missing_bound (hq : 2 ≤ q) (hstart : I N = univ)
    (hF : ∀ j ≥ N, UniformFibers (F j))
    (hparent : ∀ j ≥ N, ∀ x ∉ I (j + 1), F j x ∈ I j → F j x ∈ E j)
    (hE : ∀ j ≥ N, q ^ j * (E j).ncard ≤ c * Nat.card (T j))
    {j : ℕ} (hj : N ≤ j) : q ^ N * (I j)ᶜ.ncard ≤ 2 * c * Nat.card (T j) := by
  have estimate (k : ℕ) :
      q ^ (N + k) * (I (N + k))ᶜ.ncard + 2 * c * Nat.card (T (N + k)) ≤
        q ^ k * (2 * c * Nat.card (T (N + k))) := by
    induction k with
    | zero => simp [hstart]
    | succ k ih =>
      have hn := Nat.le_add_right N k
      obtain ⟨d, hM, hb⟩ := parent_count (hF _ hn) (hparent _ hn)
      rw [← Nat.add_assoc, pow_succ, pow_succ q k]
      exact next_estimate hq hM hb (hE _ hn) ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := (Nat.le_add_right _ _).trans (estimate k)
  rw [pow_add, Nat.mul_comm (q ^ N), Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by omega))

theorem majority_of_missing_bound {X : Type*} [Finite X] [Nonempty X] {I : Set X}
    (hN : 4 * c < q ^ N) (hb : q ^ N * Iᶜ.ncard ≤ 2 * c * Nat.card X) :
    Nat.card X < 2 * I.ncard := by
  have h : q ^ N * (2 * Iᶜ.ncard) < q ^ N * Nat.card X := by
    calc
      _ = 2 * (q ^ N * Iᶜ.ncard) := by ring
      _ ≤ 2 * (2 * c * Nat.card X) := Nat.mul_le_mul_left 2 hb
      _ = 4 * c * Nat.card X := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hN Nat.card_pos
  have := Nat.lt_of_mul_lt_mul_left h
  have := ncard_add_ncard_compl I
  omega

end Tower

/-- If the two homomorphisms disagree at `x`, translation by `x` injects
the agreement set into its complement. -/
@[to_additive addHom_eq_of_majority]
theorem hom_eq_of_majority {G H : Type*} [Group G] [Finite G] [Group H]
    {I : Set G} {f g : G →* H} (hI : Nat.card G < 2 * I.ncard)
    (heq : ∀ x ∈ I, f x = g x) : f = g := by
  ext x
  by_contra hne
  have ht : ∀ a ∈ I, x * a ∈ Iᶜ := by
    intro a ha hxa
    have h := heq _ hxa
    rw [map_mul, map_mul, heq _ ha] at h
    exact hne (mul_right_cancel h)
  have := ncard_le_ncard_of_injOn (x * ·) ht (mul_right_injective x).injOn
  have := ncard_add_ncard_compl I
  omega

end TorsionFields.Rigidity.Boundary
