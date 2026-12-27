/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.Algebra.InfiniteSum.UniformOn. -/
module

public import Mathlib
public import TauCeti.Order.Filter.AtTopBot.Finset
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

public section

open Filter Finset Function Set Topology

open scoped BigOperators UniformConvergence

namespace MultipliableUniformlyOn

@[to_additive /-- **Uniform Cauchy vanishing.** If `f : ι → β → G` is uniformly summable on `s`
into a uniform additive commutative group `G`, then for every neighborhood `e ∈ 𝓝 0` there is a
finite set `t` such that every finite sum disjoint from `t` lands in `e` uniformly across
`x ∈ s`. -/]
theorem vanishing {ι β G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    {f : ι → β → G} {s : Set β} (hf : MultipliableUniformlyOn f s) {e : Set G}
    (he : e ∈ 𝓝 (1 : G)) :
    ∃ t : Finset ι, ∀ r : Finset ι, Disjoint r t → ∀ x ∈ s, (∏ i ∈ r, f i x) ∈ e := by
  have hdir : DirectedOn (· ⊆ ·) ({s} : Set (Set β)) := by simp [DirectedOn]
  have he' : {g : β →ᵤ[{s}] G | ∀ x ∈ s, UniformOnFun.toFun {s} g x ∈ e} ∈ 𝓝 (1 : β →ᵤ[{s}] G) :=
    (UniformOnFun.hasBasis_nhds_one_of_basis {s} (singleton_nonempty s) hdir
      (basis_sets _)).mem_iff.mpr ⟨(s, e), ⟨rfl, he⟩, fun _ hg ↦ hg⟩
  obtain ⟨t, ht⟩ := Multipliable.vanishing hf he'
  refine ⟨t, fun r hrt x hx ↦ ?_⟩
  simpa [← UniformOnFun.ofFun_prod, Finset.prod_apply] using ht r hrt x hx

end MultipliableUniformlyOn

/-- **Regrouping a uniformly convergent product along finite fibres.** If a family over a sigma
type with finite fibres has product `g` uniformly on `s`, then so does the family of its fibre
products. -/
@[to_additive /-- **Regrouping a uniformly convergent series along finite fibres.** If a family
over a sigma type with finite fibres sums to `g` uniformly on `s`, then so does the family of its
fibre sums. -/]
theorem HasProdUniformlyOn.sigma_of_finite {ι β α : Type*} {γ : ι → Type*}
    [CommMonoid α] [UniformSpace α] [∀ i, Fintype (γ i)]
    {f : (Σ i, γ i) → β → α} {g : β → α} {s : Set β}
    (h : HasProdUniformlyOn f g s) :
    HasProdUniformlyOn (fun i x ↦ ∏ c, f ⟨i, c⟩ x) g s := by
  classical
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at h ⊢
  simpa only [Function.comp_def, Finset.prod_sigma] using
    h.comp_tendsto TauCeti.tendsto_finset_sigma_univ_atTop
