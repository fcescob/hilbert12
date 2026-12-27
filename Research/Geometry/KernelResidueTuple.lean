import Research.Geometry.KernelResidueBasic
import Research.Geometry.KernelResidueTupleLocal

noncomputable section
namespace TorsionFields.Geometry.KernelResidue

open SplitValuations NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : Place ℚ} {W : Place (D K)}
  {u : IdeleGroup K}

/-- Contraction along every embedding at one prime tests membership at every
prime of `K` above the same rational prime. -/
theorem mem_above_iff (hW : finitePlaceBelow (K := ℚ) W = v) (a : 𝓞 K) :
    (∀ w : Place K, finitePlaceBelow (K := ℚ) w = v → a ∈ w.asIdeal) ↔
    ∀ i : Emb K, RingOfIntegers.mapRingHom (j K i).toRingHom a ∈ W.asIdeal := by
  constructor
  · intro h i
    exact h (contract (j K i) W) ((below_contract _ _).trans hW)
  · intro h w hw
    obtain ⟨i, rfl⟩ := contract_surjective (j K).injective hW hw
    exact h i

/-- Equality of the residue tuples descends to simultaneous congruences in `K`. -/
theorem sub_mem_above_iff (hW : finitePlaceBelow (K := ℚ) W = v) (b x : 𝓞 K) :
    (∀ w : Place K, finitePlaceBelow (K := ℚ) w = v → b - x ∈ w.asIdeal) ↔
    ∀ i : Emb K, Ideal.Quotient.mk W.asIdeal (RingOfIntegers.mapRingHom (j K i).toRingHom b) =
      Ideal.Quotient.mk W.asIdeal (RingOfIntegers.mapRingHom (j K i).toRingHom x) := by
  simp only [mem_above_iff hW, map_sub, Ideal.Quotient.eq]

/-- Simultaneous integral approximation of the block together with its actual unit
residues at the embeddings into the normal closure. Every row product is exactly one. -/
theorem exists_residue_tuple (hW : finitePlaceBelow (K := ℚ) W = v)
    (hu : u ∈ blockKernel (allRows K) v) :
    ∃ x : 𝓞 K, (∀ w : Place K, finitePlaceBelow (K := ℚ) w = v →
        ‖(u.2 w).val - algebraMap (𝓞 K) (w.adicCompletion K) x‖ < 1) ∧
      ∃ z : Emb K → (𝓞 (D K) ⧸ W.asIdeal)ˣ,
        (∀ i, (z i).val = Ideal.Quotient.mk W.asIdeal (RingOfIntegers.mapRingHom (j K i).toRingHom x)) ∧
        ∀ B ∈ allRows K, ∏ i ∈ Finset.univ.filter (· ∈ B), z i = 1 := by
  obtain ⟨x, hx⟩ := exists_representative v (u := u) hu.1.1
  let r (i : Emb K) := Ideal.Quotient.mk W.asIdeal (RingOfIntegers.mapRingHom (j K i).toRingHom x)
  have he (i : Emb K) : (D K).val.comp (j K i) = i := (j K).symm_apply_apply i
  have hprod (B : Row K) (hB : B ∈ allRows K) : ∏ i ∈ Finset.univ.filter (· ∈ B), r i = 1 :=
    prod_residue_eq_one (D K).val (j K) he hW (hu.1.2 B hB) hx
  have hall : ∏ i, r i = 1 := by simpa using hprod Set.univ (Or.inl rfl)
  have hr (i : Emb K) : IsUnit (r i) := IsUnit.prod_iff.mp (hall.symm ▸ isUnit_one) i
    (Finset.mem_univ _)
  refine ⟨x, hx, fun i ↦ (hr i).unit, fun i ↦ (hr i).unit_spec, fun B hB ↦ Units.ext ?_⟩
  rw [Units.coe_prod, Units.val_one]
  exact hprod B hB

#print axioms mem_above_iff
#print axioms sub_mem_above_iff
#print axioms exists_residue_tuple

end TorsionFields.Geometry.KernelResidue
