import Research.Geometry.CMLieReduction
import Research.Geometry.Comparison
import Universal.Automorphisms
import Lib.ClassField.Places.DecompositionCompletion

noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField New IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- The arithmetic Frobenius congruence on every algebraic element of `V` at once.
No condition is imposed on the transcendental elements of `ℂ`. -/
def AbsoluteFrobAt (v : Place K) (V : ValuationSubring ℂ) (γ : Gal(ℂ/K)) : Prop :=
  ∀ x : V, IsAlgebraic ℚ (x : ℂ) →
    ∃ y : V, (y : ℂ) = γ x ∧ residue V y = (residue V x) ^ norm v

variable {v : Place K} {V : ValuationSubring ℂ}

/-- Pull the valuation back to an algebraic closure, take one arithmetic Frobenius
there, and extend its action to the ambient complex field. -/
theorem exists_absoluteFrobAt
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal) :
    ∃ γ : Gal(ℂ/K), AbsoluteFrobAt v V γ := by
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  have : IsGalois K Ω := {}
  let e := IsAlgClosure.equiv K Ω (algebraicClosure K ℂ)
  let j := (algebraicClosure K ℂ).val.comp e.toAlgHom
  let A := V.comap j.toRingHom
  have hA : IsPlaceOver A v := by
    intro x
    rw [← hv, RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, V.valuation_lt_one_iff]
    change (V.comap j.toRingHom).valuation (algebraMap K Ω x) < 1 ↔
      V.valuation (algebraMap K ℂ x) < 1
    rw [comap_apply_lt_one_iff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, j.commutes]
  obtain ⟨σ, hσ⟩ := hA.exists_isFrob Gal(Ω/K)
  obtain ⟨γ, hγ⟩ := exists_complex_aut_between j (j.comp σ.toAlgHom)
  refine ⟨γ, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := e.surjective ⟨x, mem_algebraicClosure_iff.mpr (hx.tower_top K)⟩
  have hj : j a = x := congrArg Subtype.val ha
  have haV : a ∈ A := show j a ∈ V from hj.symm ▸ x.property
  let y : V := ⟨j (σ a), (mem_decompGroup_iff.mp hσ.1 a).mpr haV⟩
  refine ⟨y, ?_, ?_⟩
  · rw [← hj]; exact (hγ a).symm
  · rw [← sub_eq_zero, ← map_pow, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]
    have h := comap_apply_lt_one_iff.mp
      (hσ.valuation_sub_pow_lt_one ((A.valuation_le_one_iff a).mpr haV))
    rw [map_sub, map_pow] at h
    change V.valuation (j (σ a) - (x : ℂ) ^ norm v) < 1
    rw [← hj]
    exact h

/-- The same automorphism gives arithmetic Frobenius at every finite Galois
subextension, with the prime specified by the chosen valuation. -/
theorem AbsoluteFrobAt.restrictNormal {γ : Gal(ℂ/K)} (hγ : AbsoluteFrobAt v V γ)
    {D : IntermediateField K ℂ} [NumberField D] [IsGalois K D] {W : Place D}
    (hW : W.asIdeal.LiesOver v.asIdeal)
    (hV : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap D ℂ))) = W.asIdeal) :
    FrobAt v W (γ.restrictNormal D) := by
  refine ⟨hW, fun z ↦ ?_⟩
  let i := integerEmbedding V (algebraMap D ℂ)
  have hz : IsAlgebraic ℚ (i z : ℂ) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z : D)).algHom (algebraMap D ℂ).toRatAlgHom
  obtain ⟨y, hy, hr⟩ := hγ (i z) hz
  have he : i (γ.restrictNormal D • z) = y :=
    Subtype.ext ((γ.restrictNormal_commutes D (z : D)).trans hy.symm)
  rw [← hV, RingHom.mem_ker, RingHom.comp_apply]
  change residue V (i _) = 0
  rw [map_sub, map_pow, he, map_sub, map_pow, hr, sub_self]

#print axioms exists_absoluteFrobAt
#print axioms AbsoluteFrobAt.restrictNormal

end TorsionFields.Geometry.CMModel
