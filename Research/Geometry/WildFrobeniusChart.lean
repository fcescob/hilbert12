import Research.Geometry.ReturnComparisonLocal

/-! Scheme-theoretic detection on affine charts. Taking the closed equalizer
on the full special fibre avoids assuming the opens are Frobenius-stable. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Wild
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField ReturnComparison

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
variable {X : Scheme.{0}} {ψ : X ⟶ X} {K : Type} [Field K] [NumberField K]

/-- The two values have a common affine neighbourhood and the indicated
integral congruence holds on its coordinates. This is a test at a single
lift, not an equality of morphisms on the special fibre. -/
def Evaluates (ψ : X ⟶ X) (n : ℕ) (I : Ideal D) (P : Spec (CommRingCat.of D) ⟶ X) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (u : Spec (CommRingCat.of C) ⟶ X), IsOpenImmersion u ∧
    ∃ a b : C →+* D, sp a ≫ u = P ∧ sp b ≫ u = P ≫ ψ ∧ ∀ x, b x - (a x) ^ n ∈ I

lemma Evaluates.reduce {n : ℕ} {I : Ideal D} {P : Spec (CommRingCat.of D) ⟶ X}
    (h : Evaluates ψ n I P) (F : D ⧸ I →+* D ⧸ I) (hF : ∀ x, F x = x ^ n) :
    sp (Ideal.Quotient.mk I) ≫ P ≫ ψ = sp F ≫ sp (Ideal.Quotient.mk I) ≫ P := by
  obtain ⟨C, _, u, _, a, b, ha, hb, h⟩ := h
  let r := Ideal.Quotient.mk I
  have he : r.comp b = F.comp (r.comp a) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hF, ← map_pow]
    exact Ideal.Quotient.eq.mpr (h x)
  rw [← hb, ← ha, ← Category.assoc, ← sp_comp, he, sp_comp, sp_comp, Category.assoc,
    Category.assoc]

private lemma power_natural (e : A →+* D) (F : A →+* A) (G : D →+* D) {n : ℕ}
    (hF : ∀ a, F a = a ^ n) (hG : ∀ b, G b = b ^ n) : sp e ≫ sp F = sp G ≫ sp e := by
  rw [← sp_comp, ← sp_comp]
  congr 1
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, hF, hG, map_pow]

/-- A family of ring maps with trivial common kernel is jointly epimorphic
against separated schemes, even on a nonreduced source. -/
lemma eq_of_detect [X.IsSeparated] {f g : Spec (CommRingCat.of A) ⟶ X}
    (detect : ∀ a : A, (∀ (D : Type) [CommRing D] (e : A →+* D),
      sp e ≫ f = sp e ≫ g → e a = 0) → a = 0) : f = g := by
  let j := equalizer.ι f g
  have hj : IsIso j := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    change Function.Injective j.appTop.hom
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro b hb
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
    rw [map_zero]
    apply detect
    intro D _ e he
    let k := equalizer.lift (sp e) he
    have hk : k ≫ j = Spec.map (CommRingCat.ofHom e) := equalizer.lift_ι ..
    have he' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e)
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom e).hom b = 0
    rw [← he', ← hk, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp,
      RingHom.comp_apply, RingHom.comp_apply, hb, map_zero, map_zero]
  exact (cancel_epi j).mp (equalizer.condition _ _)

/-- The integral evaluation tests on the chart detect divisibility by `v`. -/
def Detects (v : Place K) (ψ : X ⟶ X) (i : 𝓞 K →+* A)
    (u : Spec (CommRingCat.of A) ⟶ X) : Prop :=
  ∀ a : A, (∀ (D : Type) [CommRing D] (e : A →+* D),
    Evaluates ψ (norm v) (v.asIdeal.map (e.comp i)) (sp e ≫ u) →
    e a ∈ v.asIdeal.map (e.comp i)) → a ∈ v.asIdeal.map i

private lemma Detects.reduction [X.IsSeparated] {v : Place K} {i : 𝓞 K →+* A}
    {u : Spec (CommRingCat.of A) ⟶ X} (hd : Detects v ψ i u)
    (F : A ⧸ v.asIdeal.map i →+* A ⧸ v.asIdeal.map i) (hF : ∀ x, F x = x ^ norm v) :
    sp (Ideal.Quotient.mk (v.asIdeal.map i)) ≫ u ≫ ψ =
      sp F ≫ sp (Ideal.Quotient.mk (v.asIdeal.map i)) ≫ u := by
  let I := v.asIdeal.map i
  let r := Ideal.Quotient.mk I
  apply eq_of_detect
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hd
  intro D _ e he
  let J := v.asIdeal.map (e.comp i)
  let s := Ideal.Quotient.mk J
  have hm : I ≤ Ideal.comap e J := Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_map])
  let t := Ideal.Quotient.lift I (s.comp e) fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hm ha)
  have ht : sp t ≫ sp r = sp s ≫ sp e := by
    rw [← sp_comp, ← sp_comp, Ideal.Quotient.lift_comp_mk]
  obtain ⟨G, hG⟩ := exists_frobenius v (s.comp (e.comp i)) fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change t (r a) = 0
  apply hx _ t
  change sp t ≫ sp r ≫ u ≫ ψ = sp t ≫ sp F ≫ sp r ≫ u
  rw [← Category.assoc, ht, ← Category.assoc (sp t), power_natural t F G hF hG,
    Category.assoc (sp G), ← Category.assoc (sp t), ht]
  simpa only [Category.assoc] using he.reduce G hG

lemma Detects.test [X.IsSeparated] {v : Place K} {i : 𝓞 K →+* A}
    {u : Spec (CommRingCat.of A) ⟶ X} (hd : Detects v ψ i u)
    (e : A →+* D) (he : v.asIdeal ≤ RingHom.ker (e.comp i)) (F : D →+* D)
    (hF : ∀ x, F x = x ^ norm v) : sp e ≫ u ≫ ψ = sp F ≫ sp e ≫ u := by
  let I := v.asIdeal.map i
  let r := Ideal.Quotient.mk I
  have hm : I ≤ RingHom.ker e := Ideal.map_le_iff_le_comap.mpr he
  let t := Ideal.Quotient.lift I e (fun _ h ↦ hm h)
  have ht : sp t ≫ sp r = sp e := by
    rw [← sp_comp]
    exact congrArg sp (Ideal.Quotient.lift_comp_mk I e _)
  obtain ⟨G, hG⟩ := exists_frobenius v (r.comp i) fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  rw [← ht, Category.assoc, hd.reduction G hG, ← Category.assoc, power_natural t G F hG hF,
    Category.assoc, Category.assoc (sp t)]

/-- Check on a covering family of affine opens, without any stability
condition on that family under the given endomorphism. -/
theorem frobeniusAt_of_charts (π : X ⟶ Base K) [IsSeparated π] (ψ : X ⟶ X) (v : Place K)
    (hc : ∀ x : X, ∃ (A : Type) (_ : CommRing A) (u : Spec (CommRingCat.of A) ⟶ X),
      IsOpenImmersion u ∧ x ∈ Set.range u ∧ ∃ i : 𝓞 K →+* A, u ≫ π = sp i ∧ Detects v ψ i u) :
    FrobeniusAt π ψ v := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from π]
    infer_instance
  intro R _ j hj F hF P hP
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨A, _, u, hu, hx, i, hi, hd⟩ := hc (P x)
  obtain ⟨V, hV, hxV, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ P ⁻¹ᵁ u.opensRange from hx)
  refine ⟨V, hxV, (cancel_epi hV.isoSpec.inv).mp ?_⟩
  rw [← Category.assoc, ← Category.assoc hV.isoSpec.inv, hV.isoSpec_inv_ι]
  change hV.fromSpec ≫ P ≫ ψ = hV.fromSpec ≫ sp F ≫ P
  have hr : Set.range (hV.fromSpec ≫ P) ⊆ Set.range u := by
    rintro _ ⟨y, rfl⟩
    apply hsub
    exact hV.range_fromSpec.le (Set.mem_range_self y)
  obtain ⟨e, he⟩ := Spec.map_surjective (IsOpenImmersion.lift u (hV.fromSpec ≫ P) hr)
  have he' : sp e.hom ≫ u = hV.fromSpec ≫ P := by
    change Spec.map e ≫ u = _
    rw [he, IsOpenImmersion.lift_fac]
  obtain ⟨d, hd'⟩ := Spec.map_surjective hV.fromSpec
  have hd'' : sp d.hom = hV.fromSpec := hd'
  have hi' : e.hom.comp i = d.hom.comp j := by
    apply sp_inj
    rw [sp_comp, sp_comp, hd'', ← hi, ← Category.assoc, he', Category.assoc, hP]
  have hker : v.asIdeal ≤ RingHom.ker (e.hom.comp i) := by
    rw [hi']
    intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, show j a = 0 from hj ha, map_zero]
  obtain ⟨G, hG⟩ := exists_frobenius v _ hker
  rw [← Category.assoc, ← he', Category.assoc, hd.test e.hom hker G hG, he',
    ← Category.assoc hV.fromSpec, ← hd'', power_natural d.hom F G hF hG, Category.assoc]

#print axioms frobeniusAt_of_charts
end TorsionFields.Geometry.CMModel.Wild
