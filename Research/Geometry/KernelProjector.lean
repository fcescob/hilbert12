import Research.Geometry.RowMonomials

/-! An integral multiple of the orthogonal projection away from all row translates.
The multiple clears the lattice witnesses as well as the matrix entries. -/
noncomputable section
namespace TorsionFields.Geometry
open TorsionFields.Rigidity.CM
open scoped Classical Pointwise

section Integral
variable {ι : Type*} [Fintype ι]

/-- Fraction-free orthogonalization. The same positive multiplier works for every
input, and the error belongs to the actual lattice, not just its saturation. -/
theorem exists_integral_orthogonal_projection (L : Submodule ℤ (ι → ℤ)) :
    ∃ c : ℤ, 0 < c ∧ ∀ x : ι → ℤ, ∃ y : ι → ℤ,
      y - c • x ∈ L ∧ ∀ n ∈ L, y ⬝ᵥ n = 0 := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian L
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
    exact ⟨1, one_pos, fun x => ⟨x, by simp, by rintro _ rfl; exact dotProduct_zero _⟩⟩
  | @insert b s _ ih =>
    rw [Finset.coe_insert]
    let L := Submodule.span ℤ (s : Set (ι → ℤ))
    let L' := Submodule.span ℤ (insert b (s : Set (ι → ℤ)))
    have hle : L ≤ L' := Submodule.span_mono (Set.subset_insert _ _)
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨w, hw, hwo⟩ := h b
    have extend (y : ι → ℤ) (hy : ∀ n ∈ L, y ⬝ᵥ n = 0) (hyw : y ⬝ᵥ w = 0) :
        ∀ n ∈ L', y ⬝ᵥ n = 0 := by
      have hb := hy _ hw
      rw [dotProduct_sub, hyw, dotProduct_smul, smul_eq_mul, zero_sub, neg_eq_zero] at hb
      have he := (mul_eq_zero.mp hb).resolve_left hc.ne'
      intro n hn
      obtain ⟨a, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hn
      rw [dotProduct_add, dotProduct_smul, he, smul_zero, hy z hz, add_zero]
    by_cases hw0 : w = 0
    · refine ⟨c, hc, fun x => ?_⟩
      obtain ⟨y, hy, hyo⟩ := h x
      exact ⟨y, hle hy, extend y hyo (by rw [hw0, dotProduct_zero])⟩
    have hw' : w ∈ L' := by
      have hb : b ∈ L' := Submodule.subset_span (Set.mem_insert _ _)
      simpa only [sub_add_cancel] using L'.add_mem (hle hw) (L'.smul_mem c hb)
    have hk : 0 < w ⬝ᵥ w := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hw0))
    refine ⟨(w ⬝ᵥ w) * c, mul_pos hk hc, fun x => ?_⟩
    obtain ⟨y, hy, hyo⟩ := h x
    refine ⟨(w ⬝ᵥ w) • y - (y ⬝ᵥ w) • w, ?_, extend _ ?_ ?_⟩
    · rw [mul_smul, sub_right_comm, ← smul_sub]
      exact L'.sub_mem (L'.smul_mem _ (hle hy)) (L'.smul_mem _ hw')
    · intro n hn
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, hyo n hn, hwo n hn,
        smul_zero, smul_zero, sub_zero]
    · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        mul_comm, sub_self]

private lemma orthogonal_unique {L : Submodule ℤ (ι → ℤ)} {x y z : ι → ℤ}
    (hy : y - x ∈ L) (hz : z - x ∈ L)
    (hyo : ∀ n ∈ L, y ⬝ᵥ n = 0) (hzo : ∀ n ∈ L, z ⬝ᵥ n = 0) : y = z := by
  have h : y - z ∈ L := by simpa only [sub_sub_sub_cancel_right] using L.sub_mem hy hz
  apply sub_eq_zero.mp
  rw [← dotProduct_self_eq_zero, sub_dotProduct, hyo _ h, hzo _ h, sub_zero]

end Integral

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)}

/-- The integral monomial matrix, with a positive power on the full kernel. -/
structure KernelProjector (S : Set (Row K)) where
  c : ℕ
  pos : 0 < c
  M : Matrix (Emb K) (Emb K) ℤ
  row_mem : ∀ i, M i - (c : ℤ) • Pi.single i 1 ∈ rowLattice S
  row_orthogonal : ∀ i n, n ∈ rowLattice S → M i ⬝ᵥ n = 0

namespace KernelProjector

theorem nonempty (S : Set (Row K)) : Nonempty (KernelProjector S) := by
  obtain ⟨c, hc, h⟩ := exists_integral_orthogonal_projection (rowLattice S)
  choose M hM ho using fun i : Emb K => h (Pi.single i 1)
  refine ⟨⟨c.toNat, by omega, Matrix.of M, fun i => ?_, ho⟩⟩
  rw [Int.toNat_of_nonneg hc.le]
  exact hM i

/-- A choice for each family of rows, independent of all local places and targets. -/
def ofRows (S : Set (Row K)) : KernelProjector S := (nonempty S).some

variable (P : KernelProjector S)

theorem symm (i j : Emb K) : P.M i j = P.M j i := by
  have h (a b : Emb K) : P.M a ⬝ᵥ P.M b = (P.c : ℤ) * P.M a b := by
    have he := P.row_orthogonal a _ (P.row_mem b)
    rw [dotProduct_sub, dotProduct_smul, dotProduct_single_one, smul_eq_mul] at he
    exact sub_eq_zero.mp he
  apply mul_left_cancel₀ (Int.natCast_pos.mpr P.pos).ne'
  rw [← h, ← h, dotProduct_comm]

theorem column_orthogonal (j : Emb K) {n : Emb K → ℤ} (hn : n ∈ rowLattice S) :
    (fun i => P.M i j) ⬝ᵥ n = 0 := by
  simp only [show (fun i => P.M i j) = P.M j from funext fun i => P.symm i j]
  exact P.row_orthogonal _ _ hn

private lemma precomp_mem (g : Aut) {n : Emb K → ℤ} (hn : n ∈ rowLattice S) :
    (fun i => n (g • i)) ∈ rowLattice S := by
  induction hn using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨B, hB, a, rfl⟩ := h
    have he : (fun i => indicator (a • B) (g • i)) = indicator ((g⁻¹ * a) • B) := by
      funext i
      simp only [mul_smul, indicator, Set.mem_inv_smul_set_iff]
    rw [he]
    exact indicator_smul_mem_rowLattice hB (g⁻¹ * a)
  | zero => exact (rowLattice S).zero_mem
  | add _ _ _ _ ha hb => exact (rowLattice S).add_mem ha hb
  | smul k _ _ ha => exact (rowLattice S).smul_mem k ha

/-- Uniqueness forces equivariance, without introducing a further factor equal
to the order of the finite permutation image. -/
theorem equivariant (g : Aut) (i j : Emb K) : P.M (g • i) (g • j) = P.M i j := by
  suffices (fun k => P.M (g • i) (g • k)) = P.M i from congrFun this j
  refine orthogonal_unique ?_ (P.row_mem i) ?_ (P.row_orthogonal i)
  · have he : (fun k => (Pi.single (g • i) 1 : Emb K → ℤ) (g • k)) = Pi.single i 1 := by
      funext k
      have h : g • k = g • i ↔ k = i := (MulAction.toPerm g).injective.eq_iff
      simp only [Pi.single_apply, h]
    rw [← he]
    exact precomp_mem g (P.row_mem (g • i))
  · intro n hn
    refine Eq.trans ?_ (P.row_orthogonal (g • i) _ (precomp_mem g⁻¹ hn))
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun k => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]

theorem equivariant_perm (g : (MulAction.toPermHom Aut (Emb K)).range) (i j : Emb K) :
    P.M (g.val i) (g.val j) = P.M i j := by
  obtain ⟨a, ha⟩ := g.property
  rw [← ha]
  exact P.equivariant a i j

variable {A B : Type*} [CommGroup A] [CommGroup B]

/-- The same monomial homomorphism on every split torus, including torsion points. -/
def H : (Emb K → A) →* (Emb K → A) where
  toFun z i := character z (P.M i)
  map_one' := by ext; simp [character]
  map_mul' x y := by ext; simp [character, mul_zpow, Finset.prod_mul_distrib]

theorem H_apply (z : Emb K → A) (i : Emb K) : P.H z i = character z (P.M i) := rfl

theorem H_map (f : A →* B) (z : Emb K → A) (i : Emb K) :
    f (P.H z i) = P.H (fun j => f (z j)) i := by
  simp only [H_apply, character, map_prod, map_zpow]

theorem H_equivariant (f : Aut → A →* A) (z : Emb K → A)
    (hz : ∀ (g : Aut) i, z (g • i) = f g (z i)) (g : Aut) (i : Emb K) :
    P.H z (g • i) = f g (P.H z i) := by
  rw [H_map]
  symm
  refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun j => ?_
  simp only [MulAction.toPerm_apply, hz, P.equivariant]

private lemma character_sum (z : Emb K → A) (s : Finset (Emb K)) (m : Emb K → Emb K → ℤ) :
    character z (∑ i ∈ s, m i) = ∏ i ∈ s, character z (m i) := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, ih]

theorem H_kernel (z : Emb K → A) {n : Emb K → ℤ} (hn : n ∈ rowLattice S) :
    character (P.H z) n = 1 := by
  have he : ∑ i, n i • P.M i = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (dotProduct_comm n (fun i => P.M i j)).trans (P.column_orthogonal j hn)
  change ∏ i, character z (P.M i) ^ n i = 1
  simp only [← character_smul, ← character_sum, he]
  simp [character]

theorem H_translate (z : Emb K → A) {T : Row K} (hT : T ∈ S) (g : Aut) :
    character (P.H z) (indicator (g • T)) = 1 :=
  P.H_kernel z (indicator_smul_mem_rowLattice hT g)

theorem H_eq_pow (z : Emb K → A)
    (hz : ∀ T ∈ S, ∀ g : Aut, character z (indicator (g • T)) = 1) : P.H z = z ^ P.c := by
  have hk : ∀ n ∈ rowLattice S, character z n = 1 := by
    apply (character_span_iff _ _).mpr
    rintro _ ⟨T, hT, g, rfl⟩
    exact hz _ hT g
  funext i
  have h := hk _ (P.row_mem i)
  have he : character z (Pi.single i 1) = z i := by
    rw [character, Fintype.prod_eq_single i, Pi.single_eq_same, zpow_one]
    intro j hj
    rw [Pi.single_eq_of_ne hj, zpow_zero]
  rw [character_sub, div_eq_one, character_smul, he, zpow_natCast] at h
  exact h

theorem H_H (z : Emb K → A) : P.H (P.H z) = P.H z ^ P.c :=
  P.H_eq_pow _ (fun _ hT g => P.H_translate z hT g)

#print axioms exists_integral_orthogonal_projection
#print axioms ofRows
#print axioms column_orthogonal
#print axioms equivariant_perm
#print axioms H_equivariant
#print axioms H_kernel
#print axioms H_eq_pow
#print axioms H_H

end KernelProjector
end TorsionFields.Geometry
