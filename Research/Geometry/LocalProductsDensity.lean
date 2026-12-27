import Research.Geometry.LocalProducts

noncomputable section
namespace TorsionFields.Geometry
open Filter RayClass
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} {u : IdeleGroup K}

/-- Retain all the finite components over `v`, and no others. -/
def singleBlock (K : Type) [Field K] [NumberField K] (v : Place ℚ) :
    IdeleGroup K →* IdeleGroup K where
  toFun x := (1, ⟨fun w => if finitePlaceBelow (K := ℚ) w = v then x.2 w else 1, by
    refine x.2.property.mono fun w hw => ?_
    dsimp only
    split
    · exact hw
    · exact Subgroup.one_mem _⟩)
  map_one' := by
    apply Prod.ext
    · rfl
    apply RestrictedProduct.ext
    intro w
    change (if finitePlaceBelow (K := ℚ) w = v then (1 : IdeleGroup K).2 w else 1) = 1
    split <;> rfl
  map_mul' a b := by
    apply Prod.ext (one_mul _).symm
    apply RestrictedProduct.ext
    intro w
    change (if finitePlaceBelow (K := ℚ) w = v then a.2 w * b.2 w else 1) =
      (if finitePlaceBelow (K := ℚ) w = v then a.2 w else 1) *
      (if finitePlaceBelow (K := ℚ) w = v then b.2 w else 1)
    split <;> simp

lemma singleBlock_apply (v : Place ℚ) (u : IdeleGroup K) (w : Place K) :
    (singleBlock K v u).2 w = if finitePlaceBelow (K := ℚ) w = v then u.2 w else 1 := rfl

lemma component_singleBlock (v w : Place ℚ) (u : IdeleGroup K) :
    component K w (singleBlock K v u) = if w = v then component K w u else 1 := by
  split
  · rename_i h
    apply (component_eq_iff_above _).mpr
    intro t
    rw [singleBlock_apply, ite_eq_left (t.property.trans h)]
  · rename_i h
    apply (component_eq_one_iff_above _).mpr
    intro t
    rw [singleBlock_apply, t.property, ite_eq_right h]

lemma singleBlock_mem_blockKernel (hu : u ∈ localKernel S) (v : Place ℚ) :
    singleBlock K v u ∈ blockKernel S v := by
  have hoff (w : Place ℚ) (hw : w ≠ v) : component K w (singleBlock K v u) = 1 := by
    rw [component_singleBlock, ite_eq_right hw]
  refine ⟨⟨?_, ?_⟩, rfl, hoff⟩
  · apply (FiniteIdeleGroup.mem_integralSubgroup_iff (singleBlock K v u).2).mpr
    intro w
    rw [singleBlock_apply]
    split
    · exact (FiniteIdeleGroup.mem_integralSubgroup_iff u.2).mp hu.1 w
    · exact Subgroup.one_mem _
  · intro B hB w
    by_cases hw : w = v
    · have he : component K w (singleBlock K v u) = component K w u := by
        rw [component_singleBlock, ite_eq_left hw]
      simpa only [weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, he] using hu.2 B hB w
    · simp [weightNorm, hoff w hw, TorsionFields.Rigidity.CM.character]

lemma mem_finiteCongruence_of_eq_one_on_support {m : FiniteModulus K} {a : FiniteIdeleGroup K}
    (ha : a ∈ FiniteIdeleGroup.integralSubgroup) (hs : ∀ w ∈ m.support, a w = 1) :
    a ∈ finiteCongruenceSubgroup m := by
  intro w
  by_cases hw : w ∈ m.support
  · rw [hs w hw]
    exact Subgroup.one_mem _
  · rw [Finsupp.notMem_support_iff.mp hw, localHigherUnitGroup_zero]
    exact (FiniteIdeleGroup.mem_integralSubgroup_iff a).mp ha w

/-- Partial products converge to the given idèle when the infinite part is retained.
For a congruence neighbourhood it suffices to include the rational primes below
the support of its finite modulus. -/
theorem tendsto_prod_singleBlock (hu : u ∈ localKernel S) :
    Tendsto (fun s : Finset (Place ℚ) => (u.1, 1) * ∏ v ∈ s, singleBlock K v u) atTop (𝓝 u) := by
  apply tendsto_nhds.mpr
  intro U hU hmem
  let g : FiniteIdeleGroup K → IdeleGroup K := fun a => (u.1, u.2 / a)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.div' continuous_id)
  obtain ⟨m, hm⟩ := exists_finiteCongruenceSubgroup_subset (hU.preimage hg)
    (by change g 1 ∈ U; simpa only [g, div_one, Prod.mk.eta] using hmem)
  apply eventually_atTop.mpr
  refine ⟨m.support.image (finitePlaceBelow (K := ℚ)), fun s hs => ?_⟩
  let p := ∏ v ∈ s, singleBlock K v u
  have hp : p ∈ localKernel S := (localKernel S).prod_mem
    fun v _ => (singleBlock_mem_blockKernel hu v).1
  have hp₁ : p.1 = 1 := by
    change MonoidHom.fst _ _ (∏ v ∈ s, singleBlock K v u) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun _ _ => rfl
  have hc : u.2 / p.2 ∈ finiteCongruenceSubgroup m := by
    refine mem_finiteCongruence_of_eq_one_on_support
      (FiniteIdeleGroup.integralSubgroup.div_mem hu.1 hp.1) ?_
    intro w hw
    change u.2 w / IdeleGroup.finiteComponent w (∏ v ∈ s, singleBlock K v u) = 1
    rw [map_prod, Finset.prod_eq_single_of_mem (finitePlaceBelow (K := ℚ) w)
      (hs (Finset.mem_image_of_mem _ hw))]
    · change u.2 w / (singleBlock K _ u).2 w = 1
      rw [singleBlock_apply, ite_eq_left rfl, div_self']
    · intro v _ hv
      exact finite_eq_one_off_block (singleBlock_mem_blockKernel hu v) w (Ne.symm hv)
  have he : g (u.2 / p.2) = (u.1, 1) * p := by
    apply Prod.ext
    · change u.1 = u.1 * p.1
      rw [hp₁, mul_one]
    · change u.2 / (u.2 / p.2) = 1 * p.2
      rw [div_div_cancel, one_mul]
  change (u.1, 1) * p ∈ U
  rw [← he]
  exact hm hc

#print axioms singleBlock_mem_blockKernel
#print axioms tendsto_prod_singleBlock
end TorsionFields.Geometry
