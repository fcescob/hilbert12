import Research.Geometry.CofiniteComparisonLocal

/-! Comparison on a finite orbit. We spread to the individual local rings. To distinguish
reductions, cover the target by finitely many affine opens. If two reductions coincide,
their common closed point lies in one chart, which then contains both local sections.
In that chart one scalar separates any two distinct generic points. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace PlaceLocal

abbrev Sp (A : Type) [CommRing A] := Spec (CommRingCat.of A)

abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

lemma sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (g : A →+* B) : sp (f.comp g) = sp f ≫ sp g :=
  Spec.map_comp _ _

lemma sp_injective {A B : Type} [CommRing A] [CommRing B] : Function.Injective (@sp A B _ _) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable {X : Scheme.{0}} {B : CommRingCat.{0}}

lemma factor_chart {R : Type} [CommRing R] [IsLocalRing R]
    (j : Spec B ⟶ X) [IsOpenImmersion j] (P : Sp R ⟶ X)
    (h : P (closedPoint R) ∈ Set.range j) : ∃ f : B →+* R, sp f ≫ j = P := by
  have hr : Set.range P ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    change x ∈ P ⁻¹ᵁ j.opensRange
    rw [Scheme.preimage_eq_top_of_closedPoint_mem P h]
    trivial
  let g := IsOpenImmersion.lift j P hr
  refine ⟨(Spec.preimage g).hom, ?_⟩
  change Spec.map (Spec.preimage g) ≫ j = P
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac j P hr

private lemma eventually_chart (j : Spec B ⟶ X) [IsOpenImmersion j] (P Q : Sp L ⟶ X) :
    ∀ᶠ w : Place L in cofinite, ∀ s t : B →+* Local w,
      sp ((incl w).comp s) ≫ j = P → sp ((incl w).comp t) ≫ j = Q →
      (red w).comp s = (red w).comp t → P = Q := by
  by_cases h : ∃ f g : B →+* L, sp f ≫ j = P ∧ sp g ≫ j = Q
  · obtain ⟨f, g, rfl, rfl⟩ := h
    filter_upwards [eventually_detect f g] with w hw s t hs ht he
    have hfg := hw s t (sp_injective ((cancel_mono j).mp hs))
      (sp_injective ((cancel_mono j).mp ht)) he
    rw [hfg]
  · exact .of_forall fun _ _ _ hs ht _ => (h ⟨_, _, hs, ht⟩).elim

private lemma same_closed_point {w : Place L} (S T : Sp (Local w) ⟶ X)
    (h : sp (red w) ≫ S = sp (red w) ≫ T) :
    S (closedPoint (Local w)) = T (closedPoint (Local w)) := by
  have := IsLocalHom.of_surjective (red w) (red_surjective w)
  have := IsLocalRing.of_surjective' (red w) (red_surjective w)
  have hc : sp (red w) (closedPoint (Residue w)) = closedPoint (Local w) :=
    Spec_closedPoint (f := CommRingCat.ofHom (red w))
  rw [← hc]
  exact congrArg (fun f : Sp (Residue w) ⟶ X => f (closedPoint (Residue w))) h

/-- Outside a finite set of places, equality after reduction forces equality of the two
fixed field-valued points. This works for arbitrary choices of extensions. -/
theorem eventually_distinguish [CompactSpace X] (P Q : Sp L ⟶ X) :
    ∀ᶠ w : Place L in cofinite, ∀ S T : Sp (Local w) ⟶ X,
      sp (incl w) ≫ S = P → sp (incl w) ≫ T = Q →
      sp (red w) ≫ S = sp (red w) ≫ T → P = Q := by
  let U := X.affineOpenCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => Set.range (U.f i))
    (fun i => IsOpenImmersion.isOpen_range (U.f i))
    (fun x _ => Set.mem_iUnion.mpr ⟨U.idx x, U.covers x⟩)
  have he : ∀ᶠ w : Place L in cofinite, ∀ i ∈ (↑t : Set U.I₀), ∀ s r : U.X i →+* Local w,
      sp ((incl w).comp s) ≫ U.f i = P → sp ((incl w).comp r) ≫ U.f i = Q →
      (red w).comp s = (red w).comp r → P = Q :=
    (eventually_all_finite t.finite_toSet).mpr fun i _ => eventually_chart (U.f i) P Q
  filter_upwards [he] with w hw S T hS hT hred
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (S (closedPoint (Local w)))))
  obtain ⟨s, hs⟩ := factor_chart (U.f i) S hx
  obtain ⟨r, hr⟩ := factor_chart (U.f i) T (by rw [← same_closed_point S T hred]; exact hx)
  apply hw i hi s r
  · rw [sp_comp, Category.assoc, hs, hS]
  · rw [sp_comp, Category.assoc, hr, hT]
  · apply sp_injective
    apply (cancel_mono (U.f i)).mp
    rw [sp_comp, sp_comp, Category.assoc, Category.assoc, hs, hr, hred]

end PlaceLocal

namespace Model
open PlaceLocal
variable (Y : Model K)

/-- An arbitrary field-valued point spreads to the local rings at all but finitely many
places of `L`, with its prescribed structural morphism. -/
theorem eventually_spreads (P : Y.Pt L) :
    ∀ᶠ w : Place L in cofinite, ∃ S : Sp (Local w) ⟶ Y.X,
      sp (incl w) ≫ S = P.val ∧ S ≫ Y.π = sp (base K w) := by
  let x := P.val (closedPoint L)
  let U := Y.X.affineOpenCover
  let j := U.f (U.idx x)
  obtain ⟨f, hf⟩ := factor_chart j P.val (U.covers x)
  let i := (Spec.preimage (j ≫ Y.π)).hom
  have hi : sp i = j ≫ Y.π := Spec.map_preimage _
  have hft : i.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom i)).mp
    rw [show Spec.map (CommRingCat.ofHom i) = j ≫ Y.π from hi]
    infer_instance
  have hover : f.comp i = (algebraMap K L).comp (algebraMap (𝓞 K) K) := by
    apply sp_injective
    rw [sp_comp, hi, ← Category.assoc, hf]
    exact P.property
  filter_upwards [eventually_lift i hft f hover] with w hw
  obtain ⟨s, hs, hsi⟩ := hw
  refine ⟨sp s ≫ j, ?_, ?_⟩
  · rw [← Category.assoc, ← sp_comp, hs, hf]
  · rw [Category.assoc, ← hi, ← sp_comp, hsi]

/-- On every integral section, the action of `ψ_v` and the Galois action admit
extensions with equal reductions at `w`. No avoidance of ramification is needed. -/
theorem compare_reductions (P : Y.Pt L) {v : Place K} {w : Place L} {σ : Gal(L/K)}
    (h : FrobAt v w σ) (S : Sp (Local w) ⟶ Y.X)
    (hS : sp (incl w) ≫ S = P.val) (hπ : S ≫ Y.π = sp (base K w)) :
    ∃ T : Sp (Local w) ⟶ Y.X,
      sp (incl w) ≫ T = (Y.change σ.toAlgHom P).val ∧
      sp (red w) ≫ (S ≫ Y.ψ (primeId v)) = sp (red w) ≫ T := by
  obtain ⟨τ, F, hτ, hr, hF, hk⟩ := frobenius_diagram h
  refine ⟨sp τ ≫ S, ?_, ?_⟩
  · rw [← Category.assoc, ← sp_comp, hτ, sp_comp, Category.assoc, hS]
    rfl
  · have hf := Y.frobenius v (Residue w) _ hk F hF (sp (red w) ≫ S)
      (by rw [Category.assoc, hπ, ← sp_comp])
    rw [← Category.assoc, hf, ← Category.assoc (sp (red w)) (sp τ), ← sp_comp, hr,
      sp_comp, Category.assoc]

/-- Arithmetic Frobenius comparison on a finite joint orbit, even without properness.
The exceptional places lie downstairs and work for every prolongation and every lift. -/
theorem eventually_compares (P : Y.Pt L) (hfin : (Set.range fun a => Y.act a P).Finite) :
    ∀ᶠ v in cofinite, Y.Compares P v := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have he : ∀ᶠ w : Place L in cofinite, ∀ Q ∈ Set.range (fun a => Y.act a P),
      ∀ σ : Gal(L/K), ∀ S T : Sp (Local w) ⟶ Y.X,
      sp (incl w) ≫ S = Q.val → sp (incl w) ≫ T = (Y.change σ.toAlgHom P).val →
      sp (red w) ≫ S = sp (red w) ≫ T → Q.val = (Y.change σ.toAlgHom P).val :=
    (eventually_all_finite hfin).mpr fun Q _ => eventually_all.mpr fun σ =>
      eventually_distinguish Q.val (Y.change σ.toAlgHom P).val
  filter_upwards [eventually_all_above (K := K) ((Y.eventually_spreads P).and he)] with v hv
  intro w σ h
  obtain ⟨⟨S, hS, hπ⟩, hw⟩ := hv w h.1
  obtain ⟨T, hT, hr⟩ := Y.compare_reductions P h S hS hπ
  apply Subtype.ext
  apply hw (Y.act (primeId v) P) ⟨primeId v, rfl⟩ σ (S ≫ Y.ψ (primeId v)) T _ hT hr
  rw [← Category.assoc, hS]
  rfl

end Model
end TorsionFields.Geometry

#print axioms TorsionFields.Geometry.Model.eventually_compares
