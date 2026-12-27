import Research.Geometry.StalkFrobenius
import Mathlib.NumberTheory.Padics.RingHoms

/-! Frobenius congruence between two affine charts. No stability of either
chart under the lift is required. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {O : Type} [CommRing O] {X : Scheme.{0}} {π : X ⟶ Spec (.of O)}
  {f : X ⟶ X} {V W : X.Opens} {r q : ℕ}

/-- Test on the quotient of the smaller chart by the full base ideal. The two
maps back to `V` agree there after applying the power map to the source. -/
theorem Reduces.appLE_congr (h : Reduces π f (r : O) q) (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (le : W ≤ V) (maps : W ≤ f ⁻¹ᵁ V) (t : Γ(X,V)) :
    (f.appLE V W maps).hom t - ((X.presheaf.map (homOfLE le).op).hom t) ^ q ∈
      Ideal.span {(r : Γ(X,W))} := by
  let j := (X.presheaf.map (homOfLE le).op).hom
  let ψ := (f.appLE V W maps).hom
  have hj : sp j ≫ hV.fromSpec = hW.fromSpec := hV.map_fromSpec hW _
  have hψ : sp ψ ≫ hV.fromSpec = hW.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hV hW maps
  let u := Ideal.Quotient.mk (Ideal.span {(r : Γ(X,W))})
  obtain ⟨i, hi⟩ := Spec.map_surjective (hW.fromSpec ≫ π)
  have hi' : sp i.hom = hW.fromSpec ≫ π := hi
  have hr : (u.comp i.hom) (r : O) = 0 := by
    rw [RingHom.comp_apply, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨F, hF, he⟩ := h.affine _ (u.comp i.hom) hr (sp u ≫ hW.fromSpec)
    (by rw [sp_comp, hi', Category.assoc])
  have he' : u.comp ψ = F.comp (u.comp j) := by
    apply sp_inj
    rw [← cancel_mono hV.fromSpec, sp_comp, sp_comp, sp_comp, Category.assoc, hψ,
      Category.assoc, Category.assoc, hj, ← Category.assoc, he]
  apply Ideal.Quotient.eq.mp
  exact (RingHom.congr_fun he' t).trans ((hF _).trans (map_pow u (j t) q).symm)

/-- Write the error in the Frobenius congruence as actual sections on `W`. -/
theorem Reduces.exists_appLE_error (h : Reduces π f (r : O) q) (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (le : W ≤ V) (maps : W ≤ f ⁻¹ᵁ V) {J : Type} (t : J → Γ(X,V)) :
    ∃ g : J → Γ(X,W), ∀ i, (f.appLE V W maps).hom (t i) =
      ((X.presheaf.map (homOfLE le).op).hom (t i)) ^ q + r * g i := by
  choose g hg using fun i ↦ Ideal.mem_span_singleton.mp (h.appLE_congr hV hW le maps (t i))
  exact ⟨g, fun i ↦ sub_eq_iff_eq_add'.mp (hg i)⟩

/-- Any affine neighborhood of the special point still meets the characteristic
`r` fiber. In particular its special fiber ring is not the zero ring. -/
theorem not_isUnit_natCast_of_mem {y : X} (hW : IsAffineOpen W) (hy : y ∈ W)
    (hr : (r : O) ∈ (π y).asIdeal) : ¬ IsUnit (r : Γ(X,W)) := by
  obtain ⟨z, hz⟩ := hW.range_fromSpec.ge hy
  obtain ⟨i, hi⟩ := Spec.map_surjective (hW.fromSpec ≫ π)
  have he : Spec.map i z = π y := by rw [hi, Scheme.Hom.comp_apply, hz]
  rw [← he] at hr
  change i.hom (r : O) ∈ z.asIdeal at hr
  rw [map_natCast] at hr
  exact fun hu ↦ z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem hr hu)

/-- Coefficients of an arbitrary characteristic-`p` point are the canonical
composite through the prime field. No continuity of the homomorphism is needed. -/
theorem padicInt_eq_toZMod {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [CharP k p]
    (e : ℤ_[p] →+* k) : e = (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod := by
  apply RingHom.ext
  intro a
  let n := (PadicInt.toZMod a).val
  have h : a - n ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  have he := congrArg e hb
  rw [map_sub, map_natCast, map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul, sub_eq_zero] at he
  exact he.trans (ZMod.natCast_val (R := k) (PadicInt.toZMod a))

#print axioms Reduces.appLE_congr
#print axioms Reduces.exists_appLE_error
#print axioms not_isUnit_natCast_of_mem
#print axioms padicInt_eq_toZMod
end TorsionFields.Geometry.Disk
