/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.Frontier. -/
module

public import Mathlib

public section

namespace TauCeti

open Set

section Straddle

variable {X : Type*} [TopologicalSpace X] {S V : Set X}

/-- **A preconnected set missing the frontier lies in the interior or in the exterior.** If `S` is
preconnected and disjoint from `frontier V`, then `S ⊆ interior V` or `S ⊆ (closure V)ᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl_closure (hS : IsPreconnected S)
    (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ (closure V)ᶜ := by
  have hsub : S ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hxf => h.le_bot ⟨hx, hxf⟩
  rw [interior_compl] at hsub
  exact hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hsub

/-- **A preconnected set that meets both a set and its complement meets its frontier.** If `S` is
preconnected and contains a point of `V` and a point outside `V`, then `S` meets `frontier V`.

Nothing is assumed about `V`; a preconnected set missing the frontier is confined to the interior
or to the exterior of `V` and therefore cannot straddle `V`. -/
theorem _root_.IsPreconnected.inter_frontier_nonempty (hS : IsPreconnected S)
    (h₁ : (S ∩ V).Nonempty) (h₂ : (S \ V).Nonempty) : (S ∩ frontier V).Nonempty := by
  by_contra hcon
  rcases hS.subset_interior_or_subset_compl_closure
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hcon)) with h | h
  · obtain ⟨x, hxS, hxV⟩ := h₂
    exact hxV (interior_subset (h hxS))
  · obtain ⟨x, hxS, hxV⟩ := h₁
    exact h hxS (subset_closure hxV)

end Straddle

section OpenImage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
  {t : Set Y}

/-- **The frontier of an image lies on the image of the frontier, plus whatever the closure adds.**
For an open map `f` whose image closure satisfies `closure (f '' s) ⊆ f '' closure s ∪ t`,

> `frontier (f '' s) ⊆ f '' frontier s ∪ t`.

The extra set `t` absorbs whatever an unbounded direction of `s` escapes to: without it the
inclusion would say that the frontier of an image is the image of a frontier, which fails as soon
as `f` sends a divergent sequence somewhere convergent. A consumer supplies `t` together with the
closure hypothesis, typically from a compactness statement about the image; it is often a single
point, but nothing in the argument needs that.

Openness is what the argument uses: it keeps the image of the interior inside the interior of
the image, and it cannot be dropped, as the inclusion of `[0, 1]` into `ℝ` with `s = univ` and
`t = ∅` shows. No injectivity is needed, since a difference of images always lies in the image of
the difference. -/
theorem frontier_image_subset_of_closure_subset (hf : IsOpenMap f)
    (hcl : closure (f '' s) ⊆ f '' closure s ∪ t) :
    frontier (f '' s) ⊆ f '' frontier s ∪ t := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib]
  exact Set.union_subset_union (Set.subset_image_sdiff f _ _) Set.sdiff_subset

end OpenImage

end TauCeti
