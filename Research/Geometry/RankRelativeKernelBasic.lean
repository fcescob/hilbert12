import Research.Geometry.RankKernelBlocks

/-! Control of characters for the topology induced by an arbitrary group homomorphism. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Filter Topology

variable {A : Type*} [CommGroup A]

/-- Continuity at the identity suffices: for a net of kernel elements approaching
`d a` through `d`, their quotients into `a` approach the identity through `d`. -/
theorem eq_one_of_mem_closure_kernel {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [T2Space H]
    (d : A →* G) (f : A →* H) (hf : Tendsto f (comap d (𝓝 1)) (𝓝 1))
    {a : A} (ha : d a ∈ closure (Set.range (d.comp f.ker.subtype))) : f a = 1 := by
  let δ := d.comp f.ker.subtype
  let l := comap δ (𝓝 (d a))
  have : l.NeBot := comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp ha)
  have hδ : Tendsto δ l (𝓝 (d a)) := tendsto_comap
  have hdiv : Tendsto (fun z : f.ker => a / z.val) l (comap d (𝓝 1)) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, map_div, div_self', δ, MonoidHom.comp_apply,
      Subgroup.subtype_apply] using hδ.const_div' (d a)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.comp hdiv) ?_
  exact Eventually.of_forall fun z => by simp [MonoidHom.mem_ker.mp z.property]

/-- The images of additive number-field values under any additive map have finite
rational rank. The number field need not embed in the local base field. -/
theorem additive_image_block_relation {E F : Type*} [Field E] [NumberField E]
    [AddCommGroup F] (ρ : E →+ F) (f : A →* Multiplicative E)
    (x : Fin (Module.finrank ℚ E + 1) → A) :
    ∃ b : Fin (Module.finrank ℚ E + 1) → ℤ, b ≠ 0 ∧
      (∏ i, Multiplicative.ofAdd (ρ (f (x i)).toAdd) ^ b i) = 1 := by
  have h : ¬ LinearIndependent ℤ (fun i => (f (x i)).toAdd) := by
    intro hi
    have hcard := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hi).fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self _ hcard
  obtain ⟨b, hb, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨b, fun h0 => hi (congrFun h0 i), Multiplicative.toAdd.injective ?_⟩
  simpa only [map_sum, map_zsmul, map_zero, toAdd_prod, toAdd_zpow, toAdd_ofAdd, toAdd_one]
    using congrArg ρ hb

#print axioms eq_one_of_mem_closure_kernel
#print axioms additive_image_block_relation

end TorsionFields.Geometry.RankTest
