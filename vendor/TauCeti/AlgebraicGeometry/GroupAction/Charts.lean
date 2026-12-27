/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks

/- Chart lemmas extracted from TauCeti/AlgebraicGeometry/{AffineScheme/Basic,
Scheme/Opens,Morphisms/OpenImmersion}.lean for Lean 4.35. -/
public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Pointwise form of `AlgebraicGeometry.IsAffineOpen.map_fromSpec`: for affine opens `V ≤ U`,
the point of `Spec Γ(X, U)` induced by restriction from a point `p` of `Spec Γ(X, V)` is the
same point of `X` as `p`. -/
theorem IsAffineOpen.map_fromSpec_apply {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) (p : Spec Γ(X, V)) :
    hU.fromSpec (Spec.map (X.presheaf.map f) p) = hV.fromSpec p := by
  rw [← Scheme.Hom.comp_apply, IsAffineOpen.map_fromSpec]

/-- For affine opens `V ≤ U`, restriction of sections induces an open immersion
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
theorem IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) :
    IsOpenImmersion (Spec.map (X.presheaf.map f)) := by
  have : IsOpenImmersion (Spec.map (X.presheaf.map f) ≫ hU.fromSpec) := by
    rw [IsAffineOpen.map_fromSpec _ hV]
    infer_instance
  exact IsOpenImmersion.of_comp _ hU.fromSpec

variable {X Y : Scheme.{u}} (f : X ⟶ Y) in
/-- Equal morphisms induce the same maps on sections `Γ(Y, U) ⟶ Γ(X, V)`. Unlike rewriting along
`f = g`, this applies when the proofs of `V ≤ f ⁻¹ᵁ U` and of `V ≤ g ⁻¹ᵁ U` are unrelated. -/
theorem Scheme.Hom.congr_appLE {g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens) (hf hg) :
    f.appLE U V hf = g.appLE U V hg := by
  subst e
  rfl

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- In a cartesian square, the preimage of an open immersion's range is the range of its
base change. -/
lemma preimage_opensRange_of_isPullback {P X Y S : Scheme.{u}}
    {c : P ⟶ X} {g' : P ⟶ Y} {g : X ⟶ S} {b : Y ⟶ S}
    [IsOpenImmersion g] [IsOpenImmersion g'] (h : IsPullback c g' g b) :
    b ⁻¹ᵁ g.opensRange = g'.opensRange := by
  simpa using (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h ⊤).symm

end AlgebraicGeometry.Scheme
