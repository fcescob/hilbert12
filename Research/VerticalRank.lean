import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic

namespace TorsionFields.Rigidity.VerticalRank

open scoped Pointwise
open Module LinearMap IsLocalRing

variable {D M N : Type*} [CommRing D] [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N]

/-- The two successive cokernels of `P ↪ M ↪ N` contribute additively. -/
private theorem length_quotient_map (f : M →ₗ[D] N) (hf : Function.Injective f)
    (P : Submodule D M) :
    length D (N ⧸ P.map f) = length D (M ⧸ P) + length D (N ⧸ f.range) := by
  refine length_eq_add_of_exact (P.mapQ _ f (Submodule.le_comap_map f P))
    (Submodule.factor map_le_range) ?_ (Submodule.factor_surjective _) ?_
  · rw [← ker_eq_bot, Submodule.ker_mapQ, Submodule.comap_map_eq_of_injective hf,
      Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.comap_id, Submodule.range_mapQ]

/-- For an inclusion `M ↪ N` with finite-length cokernel, reduction by an element
regular on `N` gives equal lengths. Compute the length of `N / πM` twice:
its map to `N / M` has kernel `M / πM`, and its map to `N / πN` has kernel
`N / M` via multiplication by `π`. This cancels the torsion contribution before
passing to the kernel and cokernel of multiplication on `N / M`. -/
theorem length_quotient_smul_top_of_injective (f : M →ₗ[D] N) (hf : Function.Injective f)
    (hc : IsFiniteLength D (N ⧸ f.range)) {π : D} (hπ : Function.Injective (π • · : N → N)) :
    length D (N ⧸ (π • (⊤ : Submodule D N))) = length D (M ⧸ (π • (⊤ : Submodule D M))) := by
  have h₁ := length_quotient_map f hf (π • ⊤)
  rw [Submodule.map_pointwise_smul, Submodule.map_top] at h₁
  have h₂ := length_quotient_map (DistribSMul.toLinearMap D N π) hπ f.range
  rw [← Submodule.map_top (DistribSMul.toLinearMap D N π), ← Submodule.pointwise_smul_def,
    ← Submodule.pointwise_smul_def] at h₂
  apply ENat.add_right_injective_of_ne_top (length_ne_top_iff.mpr hc)
  exact h₂.symm.trans (h₁.trans (add_comm _ _))

private theorem length_free_reduction (π : D) (n : ℕ) :
    length D ((Fin n → D) ⧸ (π • (⊤ : Submodule D (Fin n → D)))) =
      n * length D (D ⧸ Ideal.span {π}) := by
  let P : Fin n → Submodule D D := fun _ => Ideal.span {π}
  have heq : π • (⊤ : Submodule D (Fin n → D)) = Submodule.pi Set.univ P := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_pi]
    constructor
    · rintro ⟨y, _, rfl⟩ i _
      exact Ideal.mem_span_singleton.mpr ⟨y i, rfl⟩
    · intro hx
      choose y hy using fun i => Ideal.mem_span_singleton.mp (hx i (Set.mem_univ _))
      exact ⟨y, Submodule.mem_top, funext fun i => (hy i).symm⟩
  rw [heq, (Submodule.quotientPi P).length_eq]
  change length D (Fin n → D ⧸ Ideal.span {π}) = _
  rw [length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

variable [IsNoetherianRing D] [Ring.KrullDimLE 1 D]

/-- A finite torsion module over a Noetherian ring of dimension at most one
is a quotient of finitely many copies of `D / a` for some regular `a`. -/
theorem isFiniteLength_of_isTorsion [Module.Finite D M] (hM : IsTorsion D M) :
    IsFiniteLength D M := by
  obtain ⟨a, ha, ha'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' D M
  let P := a • (⊤ : Submodule D (Fin n → D))
  have hP : P ≤ f.ker := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [mem_ker, map_smul]
    exact Submodule.mem_annihilator.mp ha _ Submodule.mem_top
  have hlen : IsFiniteLength D ((Fin n → D) ⧸ P) := by
    have h := length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton D ha')
    rw [← length_ne_top_iff, length_free_reduction, ← ENat.natCast_toNat h, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  apply hlen.of_surjective (f := P.liftQ f hP)
  intro x
  obtain ⟨y, rfl⟩ := hf x
  exact ⟨P.mkQ y, rfl⟩

variable [IsDomain D]

/-- Vertical rank formula. Neither locality nor normality is required, and `π`
need not generate a prime ideal. In particular this counts the full length of a
possibly nonreduced special fiber. -/
theorem length_quotient_smul_top (M : Type*) [AddCommGroup M] [Module D M]
    [Module.Finite D M] [IsTorsionFree D M] {π : D} (hπ : π ≠ 0) :
    length D (M ⧸ (π • (⊤ : Submodule D M))) = finrank D M * length D (D ⧸ Ideal.span {π}) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank D M))
  let f := Fintype.linearCombination D v
  have hf : Function.Injective f := linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  have hc : IsTorsion D (M ⧸ f.range) := by
    have h := f.range.finrank_quotient_add_finrank
    rw [finrank_range_of_inj hf, finrank_pi, Fintype.card_fin] at h
    exact finrank_eq_zero_iff_isTorsion.mp (Nat.add_right_cancel (h.trans (zero_add _).symm))
  rw [length_quotient_smul_top_of_injective f hf (isFiniteLength_of_isTorsion hc)
    (smul_right_injective M hπ), length_free_reduction]

variable [IsLocalRing D]

/-- Compare the two lengths of the source special fiber of a finite local map.
The scalar structures are explicit so this also applies to an endomorphism. -/
theorem finrank_mul_length {B : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    (σ : D →+* B) [IsLocalHom σ] (hfin : σ.Finite) (hinj : Function.Injective σ)
    {π : D} (hπ : π ≠ 0) :
    @finrank D B _ _ σ.toModule * length D (D ⧸ Ideal.span {π}) =
      @finrank (ResidueField D) (ResidueField B) _ _ (ResidueField.map σ).toModule *
        length B (B ⧸ Ideal.span {σ π}) := by
  let _ := σ.toAlgebra
  have : IsLocalHom (algebraMap D B) := ‹IsLocalHom σ›
  have : Module.Finite D B := hfin
  have : IsTorsionFree D B := isTorsionFree_iff_algebraMap_injective.mpr hinj
  have h := length_quotient_smul_top B hπ
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Ideal.map_span,
    Set.image_singleton, (Submodule.Quotient.restrictScalarsEquiv D _).length_eq,
    length_restrictScalars D B, length_eq_finrank, mul_comm] at h
  have hmod : (ResidueField.map σ).toModule =
      (inferInstance : Module (ResidueField D) (ResidueField B)) := by
    apply Module.ext'
    intro x y
    obtain ⟨x, rfl⟩ := residue_surjective x
    rfl
  rw [hmod]
  exact h.symm

/-- A finite injective local endomorphism fixing a nonzero nonunit has rank
exactly the degree of the induced residue extension. -/
theorem finrank_eq_residueField (σ : D →+* D) [IsLocalHom σ] (hfin : σ.Finite)
    (hinj : Function.Injective σ) {π : D} (hπ : π ≠ 0) (hnu : ¬ IsUnit π) (hfix : σ π = π) :
    @finrank D D _ _ σ.toModule =
      @finrank (ResidueField D) (ResidueField D) _ _ (ResidueField.map σ).toModule := by
  have h := finrank_mul_length σ hfin hinj hπ
  rw [hfix] at h
  have hpos : length D (D ⧸ Ideal.span {π}) ≠ 0 := by
    rwa [Ne, length_eq_zero_iff, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
  have hlen := Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hπ)
  exact Nat.cast_injective (R := ℕ∞) ((ENat.mul_left_strictMono hpos hlen).injective h)

/-- The rank of a domain extension can equivalently be measured after passing
to the fraction fields with the scalar action induced by `σ`. -/
private theorem finrank_map {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K] [IsFractionRing B L]
    {σ : A →+* B} (hinj : Function.Injective σ) :
    @finrank K L _ _ (IsFractionRing.map hinj : K →+* L).toModule = @finrank A B _ _ σ.toModule := by
  let _ := σ.toAlgebra
  let _ := (IsFractionRing.map hinj : K →+* L).toAlgebra
  let _ := ((algebraMap B L).comp σ).toAlgebra
  have : IsScalarTower A B L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A K L := .of_algebraMap_eq fun x =>
    (IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σ hinj) x).symm
  exact IsFractionRing.finrank_eq A K B L

/-- Fraction-field degree equals residue-field degree for a finite injective
local endomorphism fixing a nonzero nonunit. -/
theorem fractionRing_finrank_eq_residueField (K : Type*) [Field K] [Algebra D K]
    [IsFractionRing D K] (σ : D →+* D) [IsLocalHom σ] (hfin : σ.Finite)
    (hinj : Function.Injective σ) {π : D} (hπ : π ≠ 0) (hnu : ¬ IsUnit π) (hfix : σ π = π) :
    @finrank K K _ _ (IsFractionRing.map hinj : K →+* K).toModule =
      @finrank (ResidueField D) (ResidueField D) _ _ (ResidueField.map σ).toModule :=
  (finrank_map hinj).trans (finrank_eq_residueField σ hfin hinj hπ hnu hfix)

end TorsionFields.Rigidity.VerticalRank
