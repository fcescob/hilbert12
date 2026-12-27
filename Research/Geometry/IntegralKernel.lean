import Research.Geometry.SplitComponents
import Research.Geometry.DiagonalKernel
import Research.Geometry.RowMonomials

/-! A missing integral generator is detected by idèles with identical images
in an arbitrary finite set. This works also for torsion in the quotient of
lattices; rational separation would be insufficient. -/
noncomputable section
namespace TorsionFields.Geometry
open TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] {T : Set (Row K)}

lemma weightNorm_eq_one_of_component {u : IdeleGroup K} {v : Place ℚ}
    (h : component K v u = 1) (n : Emb K → ℤ) : weightNorm n v u = 1 := by
  simp [weightNorm, h, character]

private lemma indicator_precomp (B : Row K) (g : Aut) :
    (fun τ => indicator B (g • τ)) = indicator (g⁻¹ • B) := by
  funext τ
  simp only [indicator,Set.mem_inv_smul_set_iff]

/-- The nonzero character can be made trivial on every row on the right, and
nontrivial on the left, while two representatives agree on arbitrary finite data. -/
theorem separate_integral_character {n : Emb K → ℤ} (hn : n ∉ rowLattice T)
    {D : Type*} [Finite D] (f : IdeleGroup K → D) :
    ∃ u v : IdeleGroup K, f u = f v ∧ (∀ B ∈ T, u⁻¹ * v ∈ diagonal (indicator B)) ∧
      u⁻¹ * v ∉ diagonal n := by
  obtain ⟨m,hm,a,ha,hne⟩ := exists_cyclic_character_of_notMem_span hn
  let P := {p : Place ℚ | ∀ b : Emb K → Multiplicative (ZMod m),
    ∃ t : IdeleGroup K, (∀ w : Place ℚ, w ≠ p → component K w t = 1) ∧
      ∀ r : Emb K → ℤ, weightNorm r p t = 1 ↔
        ∀ g : Aut, character b (fun τ => r (g • τ)) = 1}
  have hP : P.Infinite := infinite_split_components K m hm
  have : Infinite P := hP.to_subtype
  choose t ht he using fun p : P => p.property a
  have ho (p : P) (w : Place ℚ) (hw : w ≠ p.val) (r : Emb K → ℤ) : weightNorm r w (t p) = 1 :=
    weightNorm_eq_one_of_component (ht p w hw) _
  have hd (p : P) (B : Row K) (hB : B ∈ T) : t p ∈ diagonal (indicator B) := by
    refine ⟨1,fun w => ?_⟩
    rw [map_one]
    by_cases hw : w = p.val
    · rw [hw]
      apply (he p _).mpr
      intro g
      rw [indicator_precomp]
      exact ha _ ⟨B,hB,g⁻¹,rfl⟩
    exact ho p w hw _
  obtain ⟨p,q,hpq,hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun p : P => f (t p))
  refine ⟨t p,t q,hf,fun B hB => (diagonal _).mul_mem
    ((diagonal _).inv_mem (hd p B hB)) (hd q B hB),?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨w,_,hw⟩ := hP.exists_notMem_finite ((Set.finite_singleton q.val).insert p.val)
  have hw' : w ≠ p.val ∧ w ≠ q.val := by simpa using hw
  have hb' : b = 1 := by
    apply diag_injective w
    rw [← hb,map_mul,map_inv,ho p w hw'.1,ho q w hw'.2,inv_one,one_mul,map_one]
  have hq := hb q.val
  rw [map_mul,map_inv,ho p q.val (fun h => hpq (Subtype.ext h.symm)),inv_one,one_mul,
    hb',map_one] at hq
  exact hne (by simpa only [one_smul] using (he q n).mp hq 1)

#print axioms separate_integral_character
end TorsionFields.Geometry
