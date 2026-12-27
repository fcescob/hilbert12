import Research.Geometry.UniversalRows
import Research.Geometry.LocalProductsCriterion
import Research.Geometry.CMExhaustion

/-! The integral points of the unit torus in the character description.
Unlike `localKernel`, they have trivial infinite components. -/
noncomputable section
namespace TorsionFields.Geometry
open NumberField IntermediateField TorsionFields.Rigidity.CM
open GlobalClassFieldTheory.Reciprocity
open scoped Classical IsMulCommutative Pointwise

variable {K : Type} [Field K] [NumberField K]

/-- Finite unit idèles on the connected algebraic envelope of the global units. -/
def unitTorus (K : Type) [Field K] [NumberField K] : Subgroup (IdeleGroup K) where
  carrier := {u | u ∈ localKernel (allRows K) ∧ u.1 = 1}
  one_mem' := ⟨Subgroup.one_mem _,rfl⟩
  mul_mem' {u v} hu hv := ⟨Subgroup.mul_mem _ hu.1 hv.1,by rw [Prod.fst_mul,hu.2,hv.2,one_mul]⟩
  inv_mem' {u} hu := ⟨Subgroup.inv_mem _ hu.1,by rw [Prod.fst_inv,hu.2,inv_one]⟩

lemma localKernel_weight {u : IdeleGroup K} {S : Set (Row K)} (hu : u ∈ localKernel S)
    {n : Emb K → ℤ} (hn : n ∈ rowLattice S) (v : Place ℚ) : weightNorm n v u = 1 := by
  induction hn using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨B,hB,g,rfl⟩ := h
    rw [← tensorAut_weightNorm_indicator,hu.2 _ hB v,map_one]
  | zero => simp [weightNorm,character]
  | add m n _ _ h g => rw [weightNorm_add,h,g,mul_one]
  | smul k n _ h => rw [weightNorm_zsmul,h,one_zpow]

/-- Intrinsic test: no CM types or choices of coordinates on the quotient
lattice occur on the right. Torsion on units, not triviality, tests the
identity component. -/
theorem mem_unitTorus_iff {u : IdeleGroup K} : u ∈ unitTorus K ↔
    u.1 = 1 ∧ u ∈ IdeleGroup.integralAtFinitePlaces ∧ ∀ n : Emb K → ℤ,
      (∀ a : (𝓞 K)ˣ, IsOfFinOrder (∏ i : Emb K, i (a : K) ^ n i)) →
        ∀ v : Place ℚ, weightNorm n v u = 1 := by
  simp_rw [← mem_rowLattice_allRows_iff_isOfFinOrder]
  exact ⟨fun h => ⟨h.2,h.1.1,fun _ hn => localKernel_weight h.1 hn⟩,
    fun h => ⟨⟨h.2.1,fun _ hB => h.2.2 _ (indicator_mem_rowLattice hB)⟩,h.1⟩⟩

variable [Algebra K ℂ]

theorem unitTorus_norm {u : IdeleGroup K} (hu : u ∈ unitTorus K) :
    IdeleGroup.norm ℚ K u = 1 := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change IdeleGroup.infiniteComponent w (IdeleGroup.norm ℚ K u) = 1
    rw [IdeleGroup.infiniteComponent_norm_eq_prod]
    apply Finset.prod_eq_one
    intro x _
    have h : IdeleGroup.infiniteComponent x.val u = 1 := by
      rw [IdeleGroup.infiniteComponent_apply,hu.2]; rfl
    rw [h]
    exact map_one _
  · apply RestrictedProduct.ext
    intro v
    have he := hu.1.2 Set.univ (Or.inl rfl) v
    rw [weightNorm_univ,← map_one (localIdeleInclusion (L := ℂ) v)] at he
    apply Units.ext
    exact Algebra.TensorProduct.includeLeft_injective (R := ℚ) (S := ℚ)
      (A := v.adicCompletion ℚ) (algebraMap ℚ ℂ).injective (congrArg Units.val he)

attribute [local instance] cyclotomicRat cyclotomicRatAbelian

lemma unitTorus_fixes_roots {u : IdeleGroup K} (hu : u ∈ unitTorus K)
    (x : KAb K) (hx : IsOfFinOrder x) : recK K u x = x := by
  obtain ⟨n,hn,hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,hj⟩ := cyclotomic_layer K n
  have hz := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  obtain ⟨k,_,hk⟩ := (hz.map_of_injective j.injective).eq_pow_of_pow_eq_one hxn
  change (infiniteGlobalArtinMonoidHom K (KAb K) u).symm x = x
  have hx' := (map_pow j (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) k).trans hk
  rw [AlgEquiv.symm_apply_eq,← hx',hj,unitTorus_norm hu,map_one]
  rfl

/-- The arithmetic comparison field `B_K`. -/
def unitFixed (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : IntermediateField K ℂ :=
  lift (F := KAb K) (fixedField ((unitTorus K).map (recK K)))

lemma unitFixed_le_KAb : unitFixed K ≤ KAb K := lift_le _

lemma unitTorus_fixes {u : IdeleGroup K} (hu : u ∈ unitTorus K) :
    Fixes (recK K u) (unitFixed K) := by
  intro x hx
  exact (mem_fixedField_iff _ _).mp ((mem_lift x).mp hx) _ ⟨u,hu,rfl⟩

theorem rowFields_le_unitFixed : rowFields (allRows K) ≤ unitFixed K := by
  rw [rowFields_eq_lift_fixedField (S := allRows K) (fun _ h => h)]
  apply IntermediateField.map_mono
  apply fixedField_le
  apply Subgroup.map_mono
  exact fun _ h => localKernel_le_jointDiagonal _ h.1

theorem fullCyclotomic_le_unitFixed : fullCyclotomic K ≤ unitFixed K := by
  apply adjoin_le_iff.mpr
  intro z hz
  let x : KAb K := ⟨z,torsion_mem_KAb hz⟩
  have hx : IsOfFinOrder x := by
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
  apply (mem_lift x).mpr
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨u,hu,rfl⟩
  exact unitTorus_fixes_roots hu x hx

/-- Restoring the infinite components costs at most the finite sign image. -/
theorem finiteOver_allRows_iff_finite_unitTorus {L : IntermediateField K ℂ} (hL : L ≤ KAb K) :
    FiniteOver L (rowFields (allRows K)) ↔ Finite ((unitTorus K).map (recKOn hL)) := by
  rw [finiteOver_rowFields_iff_finite_localKernel (S := allRows K) hL (fun _ h => h)]
  constructor
  · intro h
    have hf : ((localKernel (allRows K)).map (recKOn hL) : Set Gal((restrict hL)/K)).Finite := h
    exact hf.subset
      (Subgroup.map_mono (show unitTorus K ≤ localKernel (allRows K) from fun _ hu => hu.1))
  · intro h
    let f := recKOn hL
    have hf : ((unitTorus K).map f : Set Gal((restrict hL)/K)).Finite := h
    change ((localKernel (allRows K)).map f : Set Gal((restrict hL)/K)).Finite
    apply ((finite_archimedean_image (continuous_recKOn hL)).mul hf).subset
    rintro _ ⟨u,hu,rfl⟩
    have he : (1,u.2) ∈ unitTorus K := by
      refine ⟨⟨hu.1,fun B hB v => ?_⟩,rfl⟩
      have hc : component K v (1,u.2) = component K v u := component_eq_of_finite_eq v rfl
      simpa only [weightNorm,MonoidHom.coe_mk,OneHom.coe_mk,hc] using hu.2 B hB v
    exact Set.mem_mul.mpr ⟨_,⟨u.1,rfl⟩,_,⟨_,he,rfl⟩,by
      change f (u.1,1) * f (1,u.2) = f u
      rw [← map_mul]; simp⟩

theorem unitFixed_finiteOver_allRows : FiniteOver (unitFixed K) (rowFields (allRows K)) := by
  rw [finiteOver_allRows_iff_finite_unitTorus unitFixed_le_KAb]
  refine (Set.finite_singleton 1).subset ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (recKOn_eq_one_iff _ _).mpr (unitTorus_fixes hu)

#print axioms mem_unitTorus_iff
#print axioms unitTorus_norm
#print axioms fullCyclotomic_le_unitFixed
#print axioms finiteOver_allRows_iff_finite_unitTorus
#print axioms unitFixed_finiteOver_allRows
end TorsionFields.Geometry
