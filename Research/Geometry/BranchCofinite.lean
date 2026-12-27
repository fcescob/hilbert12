import Research.Geometry.VerticalBranch
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! The unramified locus and finiteness of the set of branch divisors in
characteristic zero. Neither scheme needs to be normal. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting TopologicalSpace

variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharZero k]

private lemma local_criterion {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [CharZero (ResidueField R)]
    (f : R →+* S) [IsLocalHom f] (hf : f.EssFiniteType) (hq : f.QuasiFinite) :
    (maximalIdeal R).map f = maximalIdeal S ↔ f.FormallyUnramified := by
  let := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Algebra.EssFiniteType R S := hf
  have : Algebra.QuasiFinite R S := hq
  have : Algebra.QuasiFinite R (ResidueField S) := Algebra.QuasiFinite.trans R S _
  have : Algebra.QuasiFinite (ResidueField R) (ResidueField S) := .of_restrictScalars R _ _
  have : Module.Finite (ResidueField R) (ResidueField S) := .of_quasiFinite
  exact (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.trans (and_iff_right inferInstance)).symm

/-- At every point, including nonclosed ones, the residue extension is finite
separable, so extending the maximal ideal detects formal unramifiedness. -/
lemma clear_iff_formallyUnramified (π : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f] (x : X) :
    Clear f x ↔ (f.stalkMap x).hom.FormallyUnramified := by
  obtain ⟨i, -⟩ := Spec.map_surjective (Y.fromSpecResidueField (f x) ≫ π)
  let r : k →+* ResidueField (Y.presheaf.stalk (f x)) := i.hom
  have := charZero_of_injective_ringHom r.injective
  exact local_criterion _ (LocallyOfFiniteType.stalkMap f x) (f.quasiFiniteAt x)

lemma formallyUnramified_iff_forall_clear (π : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    FormallyUnramified f ↔ ∀ x : X, Clear f x := by
  simp only [clear_iff_formallyUnramified π]
  exact ⟨fun _ ↦ FormallyUnramified.stalkMap f,
    HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime⟩

private lemma localRingHom_iff {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap f) :
    (Localization.localRingHom p q f h).FormallyUnramified ↔
    letI := f.toAlgebra
    Algebra.IsUnramifiedAt R q := by
  let := f.toAlgebra
  have he : (Localization.localRingHom p q f h).comp (algebraMap R (Localization.AtPrime p)) =
      algebraMap R (Localization.AtPrime q) := by
    ext x
    rw [RingHom.comp_apply, Localization.localRingHom_to_map,
      IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
    rfl
  rw [Algebra.IsUnramifiedAt, ← RingHom.formallyUnramified_algebraMap, ← he]
  exact ⟨fun h ↦ .comp (RingHom.formallyUnramified_algebraMap.mpr inferInstance) h, .of_comp⟩

/-- On an affine chart the stalk condition is membership in the complement
of the support of the relative Kähler differentials. -/
lemma formallyUnramified_stalkMap_iff_isUnramifiedAt (f : X ⟶ Y) {x : X}
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.stalkMap x).hom.FormallyUnramified ↔
    letI := (f.appLE U V e).hom.toAlgebra
    Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV e hx)]
  exact localRingHom_iff _ _ _ congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e hx).1).symm

lemma isOpen_formallyUnramified (f : X ⟶ Y) [LocallyOfFiniteType f] :
    IsOpen {x : X | (f.stalkMap x).hom.FormallyUnramified} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, hfx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e : V ≤ f ⁻¹ᵁ U⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hfx)
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  let W := hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)
  have hW : IsOpen W := Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  refine ⟨Subtype.val '' W, ?_, V.isOpen.isOpenMap_subtype_val W hW, ⟨⟨x, hxV⟩, ?_, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (formallyUnramified_stalkMap_iff_isUnramifiedAt f hU hV e y.property).mpr hy
  · exact (formallyUnramified_stalkMap_iff_isUnramifiedAt f hU hV e hxV).mp hx

lemma isOpen_clear (π : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] : IsOpen {x : X | Clear f x} := by
  simp only [clear_iff_formallyUnramified π]
  exact isOpen_formallyUnramified f

/-- A finite map is closed, so simultaneous unramifiedness at all points of
a fiber is open on the target. -/
lemma isOpen_clear_fiber (π : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y) [IsFinite f] :
    IsOpen {y : Y | ∀ x : X, f x = y → Clear f x} := by
  have he : {y : Y | ∀ x : X, f x = y → Clear f x} = (f '' {x : X | Clear f x}ᶜ)ᶜ := by
    ext y
    change (∀ x, f x = y → Clear f x) ↔ ¬ ∃ x, ¬ Clear f x ∧ f x = y
    exact ⟨fun h ⟨x, hn, e⟩ ↦ hn (h x e), fun h x e ↦ Classical.byContradiction
      fun hn ↦ h ⟨x, hn, e⟩⟩
  rw [he]
  exact (f.isClosedMap _ (isOpen_clear π f).isClosed_compl).isOpen_compl

variable [IsIntegral X] [IsIntegral Y]

private lemma maximalIdeal_of_generic {x : X} (hx : x = genericPoint X) :
    maximalIdeal (X.presheaf.stalk x) = ⊥ := by
  subst x
  exact isField_iff_maximalIdeal_eq.mp (Field.toIsField X.functionField)

lemma clear_of_map_eq_generic (f : X ⟶ Y) [LocallyQuasiFinite f] [IsDominant f]
    {x : X} (hx : f x = genericPoint Y) : Clear f x := by
  have he : genericPoint X = x := (f.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
    ((genericPoint_spec X).specializes trivial) (map_generic f) hx
  rw [Clear, maximalIdeal_of_generic hx, Ideal.map_bot, maximalIdeal_of_generic he.symm]

/-- An open neighborhood of the generic point avoiding every branch value. -/
theorem exists_open_clear (π : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y)
    [IsFinite f] [IsDominant f] :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ ∀ x : X, f x ∈ U → Clear f x :=
  ⟨⟨_, isOpen_clear_fiber π f⟩, fun _ ↦ clear_of_map_eq_generic f, fun x h ↦ h x rfl⟩

/-- In a proper closed subset every height-one point is generic for one of
its finitely many irreducible components. -/
lemma finite_heightOne_inter_closed [NoetherianSpace Y] {s : Set Y}
    (hs : IsClosed s) (hη : genericPoint Y ∉ s) : {y : Y | HeightOne y ∧ y ∈ s}.Finite := by
  obtain ⟨S, hS, hC, hI, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  have := hS.to_subtype
  refine (Set.finite_range fun t : S ↦ (hI _ t.property).genericPoint).subset ?_
  rintro y ⟨hy, t, ht, hyt⟩
  have hg := (hI t ht).isGenericPoint_genericPoint (hC t ht)
  refine ⟨⟨t, ht⟩, (hy.2 _ (hg.specializes hyt)).resolve_left ?_⟩
  exact fun e ↦ hη ⟨t, ht, e ▸ hg.mem⟩

theorem finite_branch_of_noetherian [NoetherianSpace Y] (π : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] : (branch f).Finite := by
  obtain ⟨U, hη, hU⟩ := exists_open_clear π f
  refine (finite_heightOne_inter_closed U.isOpen.isClosed_compl (not_not.mpr hη)).subset ?_
  rintro y ⟨hy, x, rfl, hx⟩
  exact ⟨hy, fun h ↦ hx (hU x h)⟩

/-- Finiteness of the branch divisors of a finite dominant map of integral
varieties over a field of characteristic zero. Only the target needs a
specified structure map to the field. -/
theorem finite_branch (π : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] : (branch f).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian Y := .mk
  exact finite_branch_of_noetherian π f

end TorsionFields.Geometry.VerticalBranch

#print axioms TorsionFields.Geometry.VerticalBranch.clear_iff_formallyUnramified
#print axioms TorsionFields.Geometry.VerticalBranch.formallyUnramified_iff_forall_clear
#print axioms TorsionFields.Geometry.VerticalBranch.exists_open_clear
#print axioms TorsionFields.Geometry.VerticalBranch.finite_branch
