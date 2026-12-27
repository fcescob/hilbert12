import Research.Geometry.BranchSpecialWeight

/-! On special points, a restriction of a Frobenius lift between two closed
subschemes acts on the common ambient residue field by the same power. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open CoprimeLifting Disk VerticalDegree

private lemma residue_bijective {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (u : A →+* B) [IsLocalHom u]
    (hu : Function.Surjective u) : Function.Bijective (ResidueField.map u) := by
  refine ⟨(ResidueField.map u).injective, fun b ↦ ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective b
  obtain ⟨a, rfl⟩ := hu b
  exact ⟨residue A a, ResidueField.map_residue u a⟩

private lemma fieldDegree_one {K L : Type} [Field K] [Field L] (u : K →+* L)
    (hu : Function.Bijective u) : fieldDegree u = 1 := by
  let := u.toAlgebra
  exact Module.finrank_of_bijective_algebraMap hu

/-- The power map can be computed on any isomorphic copy of the field.
Only the copy used to measure transcendence degree needs a coefficient map. -/
private lemma fieldDegree_pow_iso (k : Type) {K L : Type} [Field k] [Field K] [Field L]
    [Algebra k L] [Algebra.EssFiniteType k L] (F : K →+* K) (u : K →+* L)
    (hu : Function.Bijective u) {Q : ℕ} (hF : ∀ a, F a = a ^ Q) (hk : ∀ a : k, a ^ Q = a) :
    fieldDegree F = Q ^ (Algebra.trdeg k L).toNat := by
  let e := RingEquiv.ofBijective u hu
  let G := u.comp (F.comp e.symm.toRingHom)
  have he : fieldDegree G = fieldDegree F := by
    rw [show G = u.comp (F.comp e.symm.toRingHom) from rfl, fieldDegree_comp,
      fieldDegree_comp, fieldDegree_one u hu, fieldDegree_one _ e.symm.bijective, one_mul, mul_one]
  have hG (x : L) : G x = x ^ Q := by
    change u (F (e.symm x)) = _
    rw [hF, map_pow]
    exact congrArg (· ^ Q) (e.apply_symm_apply x)
  rw [← he]
  exact fieldDegree_pow k G hG fun a ↦ by rw [hG, ← map_pow, hk]

variable {O : Type} [CommRing O] {D E X : Scheme.{0}} {i : D ⟶ X} {j : E ⟶ X}
  {π : X ⟶ Spec (CommRingCat.of O)} {f : X ⟶ X} {g : D ⟶ E} {p : O} {Q : ℕ} {y : D}

lemma residueDegree_of_surjectiveOnStalks (i : D ⟶ X) [SurjectiveOnStalks i] (y : D) :
    i.residueDegree y = 1 :=
  fieldDegree_one _ (residue_bijective (i.stalkMap y).hom (i.stalkMap_surjective y))

/-- Identify the two copies of the stalk at a fixed point before taking residues. -/
lemma residueDegree_loop (f : X ⟶ X) (x : X) (hx : f x = x) :
    f.residueDegree x = fieldDegree (ResidueField.map (loop f x hx)) := by
  let u := (X.presheaf.stalkCongr (show Inseparable x (f x) from congrArg nhds hx.symm)).hom
  have hu : Function.Surjective u.hom := (ConcreteCategory.bijective_of_isIso u).2
  change _ = fieldDegree (ResidueField.map ((f.stalkMap x).hom.comp u.hom))
  rw [ResidueField.map_comp, fieldDegree_comp, fieldDegree_one _ (residue_bijective u.hom hu),
    one_mul]
  rfl

lemma residueDegree_restrict [SurjectiveOnStalks i] [SurjectiveOnStalks j]
    (sq : g ≫ j = i ≫ f) (y : D) : g.residueDegree y = f.residueDegree (i y) := by
  have he := congrArg (fun u : D ⟶ X ↦ u.residueDegree y) sq
  simpa only [residueDegree_comp, residueDegree_of_surjectiveOnStalks i,
    residueDegree_of_surjectiveOnStalks j, one_mul, mul_one] using he

lemma restriction_over (h : Reduces π f p Q) (sq : g ≫ j = i ≫ f) :
    g ≫ j ≫ π = i ≫ π := by
  rw [← Category.assoc, sq, Category.assoc, h.over]

section Fiber
variable [IsLocalRing O]

private lemma mem_closed {x : X} (hp : maximalIdeal O = Ideal.span {p})
    (hx : π x = closedPoint O) : p ∈ (π x).asIdeal := by
  rw [hx]
  change p ∈ maximalIdeal O
  rw [hp]
  exact Ideal.subset_span rfl

/-- At every special point, the two residue degrees of the immersions are one and
Frobenius on the ambient residue field fixes the residue field of the base. -/
lemma residueDegree_special [SurjectiveOnStalks i] [SurjectiveOnStalks j]
    [LocallyOfFiniteType (i ≫ π)] (h : Reduces π f p Q) (sq : g ≫ j = i ≫ f)
    (hp : maximalIdeal O = Ideal.span {p}) (hy : (i ≫ π) y = closedPoint O) :
    g.residueDegree y = Q ^ residueTrdeg (i ≫ π) y hy := by
  obtain ⟨hf, -, hm, hfix, hpow⟩ := h.special (mem_closed hp (show π (i y) = closedPoint O from hy))
  rw [residueDegree_restrict sq, residueDegree_loop f (i y) hf]
  have hF (a : ResidueField (X.presheaf.stalk (i y))) :
      ResidueField.map (loop f (i y) hf) a = a ^ Q := by
    obtain ⟨a, rfl⟩ := residue_surjective a
    rw [ResidueField.map_residue, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hm (hpow a)
  have : IsLocalHom (stalkBase π (i y)) := stalkBase_isLocalHom hy
  have hk (a : ResidueField O) : a ^ Q = a := by
    apply (ResidueField.map (stalkBase π (i y))).injective
    rw [map_pow, ← hF]
    obtain ⟨a, rfl⟩ := residue_surjective a
    rw [ResidueField.map_residue, ResidueField.map_residue, hfix]
  have : IsLocalHom (stalkBase (i ≫ π) y) := stalkBase_isLocalHom hy
  let := (ResidueField.map (stalkBase (i ≫ π) y)).toAlgebra
  have : Algebra.EssFiniteType (ResidueField O) (ResidueField (D.presheaf.stalk y)) :=
    (stalkBase_essFiniteType (i ≫ π) y).residueFieldMap
  exact fieldDegree_pow_iso (ResidueField O) _ _
    (residue_bijective (i.stalkMap y).hom (i.stalkMap_surjective y)) hF hk

lemma restriction_special_apply (h : Reduces π f p Q) (sq : g ≫ j = i ≫ f)
    (hp : maximalIdeal O = Ideal.span {p}) (hy : (i ≫ π) y = closedPoint O) :
    j (g y) = i y := by
  rw [← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply]
  exact h.apply_eq (mem_closed hp hy)

lemma restriction_special_singleton [IsClosedImmersion i] (h : Reduces π f p Q)
    (sq : g ≫ j = i ≫ f) (hp : maximalIdeal O = Ideal.span {p})
    (hy : (i ≫ π) y = closedPoint O) : g ⁻¹' {g y} = {y} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ i.injective ?_, congrArg g⟩
  change i z ∈ ({i y} : Set X)
  rw [← h.preimage_singleton (mem_closed hp (show π (i y) = closedPoint O from hy))]
  change f (i z) = i y
  rw [← Scheme.Hom.comp_apply, ← sq, Scheme.Hom.comp_apply, hz]
  exact restriction_special_apply h sq hp hy

/-- The two closed subschemes have the same underlying special locus in the
ambient scheme. In particular genericity transfers in both directions. -/
lemma specialGeneric_restrict_iff [IsClosedImmersion i] [IsFinite g] [IsDominant g]
    (h : Reduces π f p Q) (sq : g ≫ j = i ≫ f) (hp : maximalIdeal O = Ideal.span {p}) :
    SpecialGeneric (j ≫ π) (g y) ↔ SpecialGeneric (i ≫ π) y := by
  have he (z : D) : (j ≫ π) (g z) = (i ≫ π) z := by
    rw [← Scheme.Hom.comp_apply, restriction_over h sq]
  rw [specialGeneric_iff, specialGeneric_iff, he]
  refine and_congr_right fun hy ↦ ⟨fun H z hz hs ↦ ?_, fun H z hz hs ↦ ?_⟩
  · change z ∈ ({y} : Set D)
    rw [← restriction_special_singleton h sq hp hy]
    exact H _ ((he z).trans hz) (hs.map g.continuous)
  · obtain ⟨u, rfl⟩ := g.surjective z
    rw [he] at hz
    have hs' := hs.map j.continuous
    rw [restriction_special_apply h sq hp hz, restriction_special_apply h sq hp hy] at hs'
    exact congrArg g (H u hz (i.isEmbedding.isInducing.specializes_iff.mp hs'))

end Fiber

variable [IsDomain O] [IsDiscreteValuationRing O] [IsIntegral D] [IsIntegral E]
  [IsClosedImmersion i] [IsClosedImmersion j] [LocallyOfFiniteType π]
  [Flat (i ≫ π)] [Flat (j ≫ π)] [IsFinite g] [IsDominant g]

/-- Local comparison of vertical multiplicities. Only the restriction `g` has to
be finite and dominant; there is no such hypothesis on the ambient lift. -/
theorem degree_mul_specialLength (h : Reduces π f p Q) (sq : g ≫ j = i ≫ f)
    (hp : maximalIdeal O = Ideal.span {p}) (hy : SpecialGeneric (i ≫ π) y) :
    degree g * specialLength (j ≫ π) p (g y) =
      Q ^ genericDimension (i ≫ π) * specialLength (i ≫ π) p y := by
  rw [degree_mul_specialLength_of_singleton g (restriction_over h sq) hp
    ((specialGeneric_restrict_iff h sq hp).mpr hy) (restriction_special_singleton h sq hp hy.over),
    residueDegree_special h sq hp hy.over, hy.residueTrdeg_eq hp]

#print axioms residueDegree_special
#print axioms specialGeneric_restrict_iff
#print axioms degree_mul_specialLength
end TorsionFields.Geometry.VerticalBranch
