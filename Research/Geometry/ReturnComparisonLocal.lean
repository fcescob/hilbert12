import Research.Geometry.ReturnComparisonRing
import Mathlib.AlgebraicGeometry.Stalk

noncomputable section
namespace TorsionFields.Geometry.ReturnComparison
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

variable {A D R : Type} [CommRing A] [CommRing D] [CommRing R]

abbrev sp (f : A →+* D) := Spec.map (CommRingCat.ofHom f)

lemma sp_comp (f : A →+* D) (g : D →+* R) : sp (g.comp f) = sp g ≫ sp f := by
  unfold sp
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

lemma sp_inj {f g : A →+* D} (h : sp f = sp g) : f = g :=
  CommRingCat.hom_ext_iff.mp (Spec.map_injective h)

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

private lemma factor_stalk [IsLocalRing D] (P : Spec (CommRingCat.of D) ⟶ X)
    (x : X) (hx : P (closedPoint D) = x) :
    ∃ f : X.presheaf.stalk x →+* D, sp f ≫ X.fromSpecStalk x = P := by
  subst x
  exact ⟨(Scheme.stalkClosedPointTo P).hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P⟩

/-- Test the Frobenius identity on the quotient of a stalk by the *base*
prime. The stalk inclusion being mono lets us recover equality of ring maps. -/
private lemma stalk_frobenius {π : X ⟶ Base K} {s : X ⟶ X} {v : Place K}
    (hs : FrobeniusAt π s v) (e : Spec (CommRingCat.of A) ⟶ X) [Mono e]
    (i : 𝓞 K →+* A) (hi : e ≫ π = sp i) (φ : A →+* A) (hφ : sp φ ≫ e = e ≫ s) :
    ∀ x, φ x - x ^ norm v ∈ v.asIdeal.map i := by
  let r := Ideal.Quotient.mk (v.asIdeal.map i)
  have hv : v.asIdeal ≤ RingHom.ker (r.comp i) := fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx)
  obtain ⟨F, hF⟩ := exists_frobenius v _ hv
  have h := hs _ _ hv F hF (sp r ≫ e) (by rw [Category.assoc, hi, ← sp_comp])
  have he : r.comp φ = F.comp r := by
    apply sp_inj
    rw [← cancel_mono e, sp_comp, sp_comp, Category.assoc, hφ, Category.assoc]
    rwa [Category.assoc] at h
  intro x
  apply Ideal.Quotient.eq.mp
  exact (RingHom.congr_fun he x).trans ((hF _).trans (map_pow r x _).symm)

private lemma ring_return {e : Spec (CommRingCat.of A) ⟶ X} [Mono e]
    {s t : X ⟶ X} {φ β : A →+* A} (hφ : sp φ ≫ e = e ≫ s) (hβ : sp β ≫ e = e ≫ t)
    {P : Spec (CommRingCat.of D) ⟶ X} {f : A →+* D} (hf : sp f ≫ e = P)
    (hp : P ≫ s ≫ t = P) : ∀ x, f (φ (β x)) = f x := by
  have h : (f.comp φ).comp β = f := by
    apply sp_inj
    rw [← cancel_mono e, sp_comp, sp_comp, Category.assoc, hβ, Category.assoc,
      ← Category.assoc (sp φ), hφ, Category.assoc, ← Category.assoc, hf, hp]
  exact RingHom.congr_fun h

private lemma factor_end (s : X ⟶ X) (x y : X) (h : s x = y) :
    ∃ φ : X.presheaf.stalk y →+* X.presheaf.stalk x,
      sp φ ≫ X.fromSpecStalk y = X.fromSpecStalk x ≫ s := by
  subst y
  exact ⟨(s.stalkMap x).hom, Scheme.SpecMap_stalkMap_fromSpecStalk s⟩

variable [IsLocalRing D] [IsNoetherianRing D]

set_option backward.isDefEq.respectTransparency false in
/-- Local uniqueness on the residue disk. The return is written as `s` followed
by `t`, where `s` is the Frobenius lift. -/
lemma equal_lifts {π : X ⟶ Base K} {s t : X ⟶ X} {v : Place K}
    (hs : FrobeniusAt π s v) (j : 𝓞 K →+* D) (hv : ∀ z ∈ v.asIdeal, j z ∈ maximalIdeal D)
    (P Q : Spec (CommRingCat.of D) ⟶ X) (hP : P ≫ π = sp j) (hQ : Q ≫ π = sp j)
    (hr : sp (residue D) ≫ P = sp (residue D) ≫ Q)
    (hfix : s (P (closedPoint D)) = P (closedPoint D))
    (hp : P ≫ s ≫ t = P) (hq : Q ≫ s ≫ t = Q) : P = Q := by
  let x := P (closedPoint D)
  let e := X.fromSpecStalk x
  have hQx : Q (closedPoint D) = x := by
    have h := congrArg (fun a : Spec (CommRingCat.of (ResidueField D)) ⟶ X =>
      a (closedPoint (ResidueField D))) hr.symm
    change Q (sp (residue D) _) = P (sp (residue D) _) at h
    rwa [show sp (residue D) (closedPoint (ResidueField D)) = closedPoint D from
      comap_closedPoint (residue D)] at h
  have htx : t x = x := by
    have h := congrArg (fun a : Spec (CommRingCat.of D) ⟶ X => a (closedPoint D)) hp
    change t (s (P (closedPoint D))) = P (closedPoint D) at h
    rwa [hfix] at h
  obtain ⟨f, hf⟩ := factor_stalk P x rfl
  obtain ⟨g, hg⟩ := factor_stalk Q x hQx
  obtain ⟨φ, hφ⟩ := factor_end s x x hfix
  obtain ⟨β, hβ⟩ := factor_end t x x htx
  obtain ⟨i, hi⟩ := Spec.map_surjective (e ≫ π)
  have hi' : e ≫ π = sp i.hom := hi.symm
  have hf' : f.comp i.hom = j := by
    apply sp_inj
    rw [sp_comp, ← hi', ← Category.assoc, hf, hP]
  have hg' : g.comp i.hom = j := by
    apply sp_inj
    rw [sp_comp, ← hi', ← Category.assoc, hg, hQ]
  have hr' : (residue D).comp f = (residue D).comp g := by
    apply sp_inj
    rw [← cancel_mono e, sp_comp, sp_comp, Category.assoc, Category.assoc, hf, hg, hr]
  have he : f = g := by
    refine eq_of_return v.asIdeal i.hom (norm v) (norm_mem v) φ β
      (stalk_frobenius hs e i.hom hi' φ hφ) f g (RingHom.congr_fun (hf'.trans hg'.symm))
      ?_ ?_ (ring_return hφ hβ hf hp) (ring_return hφ hβ hg hq)
    · intro z hz
      exact (RingHom.congr_fun hf' z).symm ▸ hv z hz
    · intro z
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact RingHom.congr_fun hr' z
  rw [← hf, ← hg, he]

end TorsionFields.Geometry.ReturnComparison
