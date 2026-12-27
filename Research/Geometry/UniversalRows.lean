import Research.Geometry.Dimension
import Research.Geometry.WeightedUnits

/-! The integral lattice of all norm and half rows, and lifting relations on its generators. -/

noncomputable section
namespace TorsionFields.Geometry

open NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K]

lemma smul_mem_allRows {B : Row K} (hB : B ∈ allRows K) (g : Aut) : g • B ∈ allRows K := by
  rcases hB with rfl | hB
  · exact Or.inl Set.smul_set_univ
  · exact Or.inr (hB.smul g)

/-- On the maximal quotient where conjugation is central, either all embeddings are real
or all type indicators pull back to half rows. The type generators span integrally. -/
theorem mem_rowLattice_allRows_iff_allPairSums (n : Emb K → ℤ) :
    n ∈ rowLattice (allRows K) ↔ AllPairSums cc n := by
  constructor
  · intro hn g
    induction hn using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨B, hB, a, rfl⟩ := h
      rcases smul_mem_allRows hB a with he | h
      · rw [he]
        exact ⟨2, fun _ => by simp [indicator]⟩
      · exact ⟨1, (h g).pair⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, fun τ => (add_add_add_comm (x τ) (y τ) _ _).trans
        (congrArg₂ (· + ·) (hr τ) (hs τ))⟩
    | smul k x _ hx =>
      obtain ⟨r, hr⟩ := hx
      exact ⟨k • r, fun τ => by rw [Pi.smul_apply, Pi.smul_apply, ← smul_add, hr]⟩
  · intro hn
    rcases orbit_dichotomy (Ω := Emb K) cc_mul with hreal | hcm
    · obtain ⟨k, hk⟩ := (allPairSums_iff_constant cc_mul hreal).mp hn
      have he : n = k • indicator (Set.univ : Row K) := by
        funext τ
        simp [hk, indicator]
      rw [he]
      exact Submodule.smul_mem _ k (indicator_mem_rowLattice (Or.inl rfl))
    · refine (Submodule.span_le.mpr ?_) ((allPairSums_iff_mem_span cc_mul hcm).mp hn)
      rintro _ ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
      let B : Row K := orbitClass cc ⁻¹' Φ
      have hB : HalfRow B := by
        intro g τ
        change orbitClass cc (MulAut.conj g cc • τ) ∈ Φ ↔ orbitClass cc τ ∉ Φ
        rw [orbitClass_smul, conjugate_orbit_smul cc_mul]
        exact hΦ _
      have he : pullback (orbitClass cc) (indicator Φ) = indicator B := by
        funext τ
        change indicator Φ (orbitClass cc τ) = indicator B τ
        simp [indicator, B]
      rw [he]
      exact indicator_mem_rowLattice (Or.inr hB)

/-- All characters with torsion values on the global units, without saturation. -/
theorem mem_rowLattice_allRows_iff_isOfFinOrder (n : Emb K → ℤ) :
    n ∈ rowLattice (allRows K) ↔
      ∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ n τ) :=
  (mem_rowLattice_allRows_iff_allPairSums n).trans (allPairSums_iff_isOfFinOrder n)

/-- Cancel a nonzero common factor in the pair equations by comparing two embeddings. -/
theorem rowLattice_allRows_saturated {k : ℤ} (hk : k ≠ 0) {n : Emb K → ℤ}
    (hn : k • n ∈ rowLattice (allRows K)) : n ∈ rowLattice (allRows K) := by
  rw [mem_rowLattice_allRows_iff_allPairSums] at hn ⊢
  intro g
  obtain ⟨w, hw⟩ := hn g
  let i : Emb K := IsAlgClosed.lift
  refine ⟨n i + n (MulAut.conj g cc • i), fun τ => ?_⟩
  apply mul_left_cancel₀ hk
  rw [mul_add, mul_add]
  exact (hw τ).trans (hw i).symm

section Quotient
variable (K : Type) [Field K] [NumberField K]

theorem rowLattice_allRows_quotient_isTorsionFree :
    Module.IsTorsionFree ℤ ((Emb K → ℤ) ⧸ rowLattice (allRows K)) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro k q h
  by_cases hk : k = 0
  · exact Or.inl hk
  obtain ⟨n, rfl⟩ := (rowLattice (allRows K)).mkQ_surjective q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr (rowLattice_allRows_saturated hk h))

theorem rowLattice_allRows_quotient_free :
    Module.Free ℤ ((Emb K → ℤ) ⧸ rowLattice (allRows K)) :=
  Module.free_iff_isTorsionFree.mpr (rowLattice_allRows_quotient_isTorsionFree K)

theorem rowLattice_allRows_quotient_finrank_le :
    Module.finrank ℤ ((Emb K → ℤ) ⧸ rowLattice (allRows K)) ≤ Module.finrank ℚ K := by
  refine (rowLattice (allRows K)).finrank_quotient_le.trans_eq ?_
  rw [Module.finrank_pi, AlgHom.card]

end Quotient

/-- Lift the functional on the free quotient, then evaluate on the standard basis.
The row relations hold exactly over the integers and the reduction is prescribed. -/
theorem exists_lift_allRows {m : ℕ} (z : Emb K → ZMod m)
    (hz : ∀ B ∈ allRows K, ∑ τ, (indicator B τ : ZMod m) * z τ = 0) :
    ∃ t : Emb K → ℤ, (∀ τ, (t τ : ZMod m) = z τ) ∧
      ∀ B ∈ allRows K, ∑ τ, indicator B τ * t τ = 0 := by
  let L := rowLattice (allRows K)
  have hL : L ≤ (Fintype.linearCombination ℤ z).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B, hB, g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simpa only [zsmul_eq_mul] using hz _ (smul_mem_allRows hB g)
  have : Module.Free ℤ ((Emb K → ℤ) ⧸ L) := rowLattice_allRows_quotient_free K
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (Algebra.linearMap ℤ (ZMod m))
    (L.liftQ _ hL) ZMod.intCast_surjective
  refine ⟨fun τ => f (L.mkQ (Pi.basisFun ℤ (Emb K) τ)), ?_, ?_⟩
  · intro τ
    have he := LinearMap.congr_fun hf (L.mkQ (Pi.basisFun ℤ (Emb K) τ))
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply] at he
    refine he.trans ?_
    simp [Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply, ite_smul]
  · intro B hB
    have he : L.mkQ (indicator B) = 0 :=
      (Submodule.Quotient.mk_eq_zero L).mpr (indicator_mem_rowLattice hB)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, LinearMap.comp_apply, he, map_zero]
      using congrArg (f.comp L.mkQ) ((Pi.basisFun ℤ (Emb K)).sum_repr (indicator B))

#print axioms smul_mem_allRows
#print axioms mem_rowLattice_allRows_iff_allPairSums
#print axioms mem_rowLattice_allRows_iff_isOfFinOrder
#print axioms rowLattice_allRows_saturated
#print axioms rowLattice_allRows_quotient_isTorsionFree
#print axioms rowLattice_allRows_quotient_free
#print axioms rowLattice_allRows_quotient_finrank_le
#print axioms exists_lift_allRows

end TorsionFields.Geometry
