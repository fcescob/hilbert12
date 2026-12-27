import Research.TypeDimension

/-! Independent conjugate-pair flips and the sharp row cost of a CM type. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open scoped Classical Pointwise
open Function MulAction Finset

variable {Ω Δ G J : Type*} {c : Ω → Ω} {Φ Ψ : Set Ω} {g : ℕ}

/-- Flip the choices in `S ⊆ Φ`, using `Φ` as the representatives of the pairs. -/
private def switchType (c : Ω → Ω) (Φ S : Set Ω) : Set Ω :=
  {x | if x ∈ Φ then x ∉ S else c x ∈ S}

private theorem switchType_sdiff (hΦ : IsHalf c Φ) (hΨ : IsHalf c Ψ) :
    switchType c Φ (Φ \ Ψ) = Ψ := by
  ext x
  by_cases hx : x ∈ Φ <;> simp [switchType, hΦ x, hΨ x, hx]

/-- Restricting to the pairs on which a type differs from `Φ` parametrizes all types. -/
private theorem switchType_bijOn (hc : Involutive c) (hΦ : IsHalf c Φ) :
    Set.BijOn (switchType c Φ) (𝒫 Φ) {Ψ | IsHalf c Ψ} := by
  refine ⟨fun S _ x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Φ <;> simp [switchType, hΦ x, hc x, hx]
  · intro S hS T hT he
    ext x
    by_cases hx : x ∈ Φ
    · simpa [switchType, hx] using not_congr (Set.ext_iff.mp he x)
    · exact iff_of_false (mt (@hS x) hx) (mt (@hT x) hx)
  · intro Ψ hΨ
    exact ⟨Φ \ Ψ, Set.sdiff_subset, switchType_sdiff hΦ hΨ⟩

theorem IsHalf.ncard [Fintype Ω] (hΦ : IsHalf c Φ) (hc : Involutive c)
    (hcard : Fintype.card Ω = 2 * g) : Φ.ncard = g := by
  have h : Set.BijOn c Φ Φᶜ := by
    refine ⟨fun x hx => ?_, hc.injective.injOn, fun y hy => ⟨c y, (hΦ y).mpr hy, hc y⟩⟩
    exact fun h => (hΦ x).mp h hx
  have hsum := Set.ncard_add_ncard_compl Φ
  rw [← h.ncard_eq, Nat.card_eq_fintype_card, hcard] at hsum
  omega

theorem ncard_isHalf [Fintype Ω] (hc : Involutive c) (hf : ∀ x, c x ≠ x)
    (hcard : Fintype.card Ω = 2 * g) : {Ψ | IsHalf c Ψ}.ncard = 2 ^ g := by
  obtain ⟨Φ, hΦ⟩ := exists_half hc hf
  rw [← (switchType_bijOn hc hΦ).ncard_eq, Set.ncard_powerset, hΦ.ncard hc hcard]

/-- Each conjugate pair can be interchanged while fixing every other embedding. -/
def IndependentFlips (G : Type*) [Group G] [MulAction G Ω] (c : Ω → Ω) : Prop :=
  ∀ x, ∃ a : G, a • x = c x ∧ a • c x = x ∧ ∀ y, y ≠ x → y ≠ c x → a • y = y

variable [Group G] [MulAction G Ω]

/-- No compatibility of the other elements of `G` with conjugation is needed
for the orbit to contain every CM type. -/
theorem IndependentFlips.mem_orbit [Finite Ω] (hf : IndependentFlips G c)
    (hc : Involutive c) (hΦ : IsHalf c Φ) (hΨ : IsHalf c Ψ) : Ψ ∈ orbit G Φ := by
  rw [← switchType_sdiff hΦ hΨ]
  refine Set.Finite.induction_on_subset (motive := fun S _ => switchType c Φ S ∈ orbit G Φ)
    (Φ \ Ψ) (Set.toFinite _) ?_ ?_
  · have he : switchType c Φ ∅ = Φ := by ext x; simp [switchType]
    rw [he]
    exact mem_orbit_self _
  · intro x S hx _ hxs ih
    obtain ⟨a, ha, hac, hfix⟩ := hf x
    have he : switchType c Φ (insert x S) = a⁻¹ • switchType c Φ S := by
      ext y
      rw [Set.mem_inv_smul_set_iff]
      by_cases hy : y = x
      · subst y; simp [switchType, ha, hΦ x, hx.1, hc x, hxs]
      by_cases hz : y = c x
      · subst y; simp [switchType, hac, hΦ x, hx.1, hc x, hxs]
      simp [switchType, hfix y hy hz, hy, hc.eq_iff, hz]
    rw [he]
    exact mem_orbit_of_mem_orbit _ ih

/-- For an action preserving the conjugate pairs, the orbit consists exactly of the types. -/
theorem IndependentFlips.orbit_eq [Finite Ω] (hf : IndependentFlips G c)
    (hc : Involutive c) (hcomm : ∀ (a : G) x, c (a • x) = a • c x) (hΦ : IsHalf c Φ) :
    orbit G Φ = {Ψ | IsHalf c Ψ} := by
  refine Set.Subset.antisymm ?_ fun _ hΨ => hf.mem_orbit hc hΦ hΨ
  rintro _ ⟨a, rfl⟩ x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, ← hcomm]
  exact hΦ _

theorem IndependentFlips.pow_le_orbit_ncard [Fintype Ω] (hf : IndependentFlips G c)
    (hc : Involutive c) (hcard : Fintype.card Ω = 2 * g) (hΦ : IsHalf c Φ) :
    2 ^ g ≤ (orbit G Φ).ncard := by
  rw [← ncard_isHalf hc hΦ.free hcard]
  exact Set.ncard_le_ncard fun _ hΨ => hf.mem_orbit hc hΦ hΨ

theorem IndependentFlips.orbit_ncard [Fintype Ω] (hf : IndependentFlips G c)
    (hc : Involutive c) (hcomm : ∀ (a : G) x, c (a • x) = a • c x)
    (hcard : Fintype.card Ω = 2 * g) (hΦ : IsHalf c Φ) : (orbit G Φ).ncard = 2 ^ g := by
  rw [hf.orbit_eq hc hcomm hΦ, ncard_isHalf hc hΦ.free hcard]

/-- The flips supply a conjugating element for the row, even when `c` was given
as a permutation rather than as an element of `G`. -/
private theorem IndependentFlips.exists_half_smul [Finite Ω] (hf : IndependentFlips G c)
    (hc : Involutive c) (hΦ : IsHalf c Φ) : ∃ a : G, IsHalf (a • ·) Φ := by
  obtain ⟨a, ha⟩ := hf.mem_orbit hc hΦ hΦ.compl
  change a • Φ = Φᶜ at ha
  refine ⟨a⁻¹, fun x => ?_⟩
  rw [← Set.mem_smul_set_iff_inv_smul_mem, ha]
  rfl

variable [Fintype Ω] [Fintype J] {B : J → Set Ω} {e : Ω} {r : Set Ω → ℕ}

/-- The row cost is unchanged by restriction of embeddings, including when
conjugation need not be central on the original embedding set. -/
theorem GridCounts.exponential_type_bound [MulAction G Δ] [Fintype Δ]
    (hr : GridCounts G e B r) {π : Ω → Δ} (hs : Surjective π)
    (hp : ∀ (a : G) x, π (a • x) = a • π x) {d : Δ → Δ} (hf : IndependentFlips G d)
    (hd : Involutive d) (hcard : Fintype.card Δ = 2 * g) {T : Set Δ} (hT : IsHalf d T)
    (j : J) (hj : B j = π ⁻¹' T) : 2 ^ (g - 1) ≤ Fintype.card J := by
  obtain ⟨a, ha⟩ := hf.exists_half_smul hd hT
  have h := (hf.pow_le_orbit_ncard hd hcard hT).trans (hr.type_orbit_ncard_le hs hp ha j hj)
  cases g <;> simp only [pow_zero, pow_succ, Nat.succ_sub_one] at h ⊢ <;> omega

theorem GridCounts.exponential_bound (hr : GridCounts G e B r) (hf : IndependentFlips G c)
    (hc : Involutive c) (hcard : Fintype.card Ω = 2 * g) (j : J) (hj : IsHalf c (B j)) :
    2 ^ (g - 1) ≤ Fintype.card J :=
  hr.exponential_type_bound (π := id) surjective_id (fun _ _ => rfl) hf hc hcard hj j rfl

/-- Take one row for each member of the orbit through the base point.
After translation these count all orbit members containing the test set. -/
private theorem orbit_grid (he : e ∈ Φ) (hc : Φᶜ ∈ orbit G Φ)
    (hcard : (orbit G Φ).ncard = 2 ^ g) :
    ∃ (B : Fin (2 ^ (g - 1)) → Set Ω) (r : Set Ω → ℕ),
      GridCounts G e B r ∧ Φ ∈ Set.range B := by
  let O := (orbit G Φ).toFinset
  let S := O.filter (e ∈ ·)
  have hs : Fintype.card ↥S = 2 ^ (g - 1) := by
    have h : 2 * S.card = 2 ^ g := (orbit_ncard_eq_twice e hc).symm.trans hcard
    rw [Fintype.card_coe]
    cases g <;> simp only [pow_zero, pow_succ, Nat.succ_sub_one] at h ⊢ <;> omega
  let f := (Fintype.equivFinOfCardEq hs).symm
  let B := fun i => (f i).val
  refine ⟨B, fun A => #{T ∈ O | A ⊆ T}, ⟨fun i => (mem_filter.mp (f i).property).2, ?_⟩, ?_⟩
  · intro a A ha
    symm
    refine card_bij (fun i _ => a • B i) ?_ ?_ ?_
    · intro i hi
      have hO := Set.mem_toFinset.mp (mem_filter.mp (f i).property).1
      exact mem_filter.mpr ⟨Set.mem_toFinset.mpr (mem_orbit_of_mem_orbit a hO),
        (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact f.injective (Subtype.ext ((smul_left_cancel_iff a).mp hij))
    · intro T hT
      obtain ⟨hO, hA⟩ := mem_filter.mp hT
      have hS : a⁻¹ • T ∈ S := mem_filter.mpr
        ⟨Set.mem_toFinset.mpr (mem_orbit_of_mem_orbit a⁻¹ (Set.mem_toFinset.mp hO)),
          Set.mem_inv_smul_set_iff.mpr (hA ha)⟩
      obtain ⟨i, hi⟩ := f.surjective ⟨_, hS⟩
      have hi' : a • B i = T := by simp [B, hi]
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi'.symm ▸ hA⟩, hi'⟩
  · have hS : Φ ∈ S := mem_filter.mpr ⟨Set.mem_toFinset.mpr (mem_orbit_self _), he⟩
    exact ⟨f.symm ⟨_, hS⟩, by simp [B]⟩

/-- Sharpness for the grid axioms: a pulled-back type through the base point
occurs in a grid of exactly `2^(g-1)` rows. -/
theorem IndependentFlips.exponential_type_bound_sharp [MulAction G Δ] [Fintype Δ]
    {d : Δ → Δ} (hf : IndependentFlips G d) (hd : Involutive d)
    (hcomm : ∀ (a : G) y, d (a • y) = a • d y) (hcard : Fintype.card Δ = 2 * g)
    {T : Set Δ} (hT : IsHalf d T) {π : Ω → Δ} (hs : Surjective π)
    (hp : ∀ (a : G) x, π (a • x) = a • π x) (he : π e ∈ T) :
    ∃ (B : Fin (2 ^ (g - 1)) → Set Ω) (r : Set Ω → ℕ),
      GridCounts G e B r ∧ π ⁻¹' T ∈ Set.range B := by
  obtain ⟨a, ha⟩ := hf.exists_half_smul hd hT
  have h : IsHalf (a • ·) (π ⁻¹' T) := fun x => by
    simpa only [Set.mem_preimage, hp] using ha (π x)
  exact orbit_grid he h.compl_mem_orbit
    ((orbit_ncard_preimage hs hp T).trans (hf.orbit_ncard hd hcomm hcard hT))

end TorsionFields.Rigidity.CM
