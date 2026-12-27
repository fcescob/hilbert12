import Research.Geometry.Line
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion

noncomputable section
namespace TorsionFields.Geometry.Line
open AlgebraicGeometry CategoryTheory Polynomial

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] (L : Line A)

private lemma of_charts (P : MorphismProperty Scheme.{0})
    {Q : {R S : Type} → [CommRing R] → [CommRing S] → (R →+* S) → Prop}
    [HasRingHomProperty P Q] (h : Q (C : A →+* A[X])) : P L.π := by
  have hC : P (Spec.map (CommRingCat.ofHom (C : A →+* A[X]))) :=
    HasRingHomProperty.Spec_iff.mpr h
  let 𝒰 : L.X.OpenCover.{0} := Scheme.Cover.mkOfCovers Bool (fun _ => affine A[X])
    (fun b => bif b then L.l else L.r) (by
      intro x
      rcases Set.eq_univ_iff_forall.mp L.cover x with hx | hx
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩) (by
      rintro (_ | _)
      · exact L.ropen
      · exact L.lopen)
  apply IsZariskiLocalAtSource.of_openCover 𝒰
  rintro (_ | _)
  · change P (L.r ≫ L.π)
    rwa [L.right]
  · change P (L.l ≫ L.π)
    rwa [L.left]

instance flat : Flat L.π := by
  apply L.of_charts @Flat
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A A[X])

instance locallyOfFiniteType : LocallyOfFiniteType L.π := by
  apply L.of_charts @LocallyOfFiniteType
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A A[X])

private lemma chart_over (g : affine A[X] ⟶ L.X)
    (hg : g ≫ L.π = Spec.map (CommRingCat.ofHom C)) (i : A →+* R) (x : R) :
    (polyPoint i x ≫ g) ≫ L.π = Spec.map (CommRingCat.ofHom i) := by
  rw [Category.assoc, hg, polyPoint, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (eval₂RingHom_comp_C i x))

private lemma exists_coord [IsLocalRing R] (g : affine A[X] ⟶ L.X) [IsOpenImmersion g]
    (hg : g ≫ L.π = Spec.map (CommRingCat.ofHom C)) (i : A →+* R) (P : affine R ⟶ L.X)
    (hP : P ≫ L.π = Spec.map (CommRingCat.ofHom i))
    (hx : P (IsLocalRing.closedPoint R) ∈ Set.range g) : ∃ x, P = polyPoint i x ≫ g := by
  have hr : Set.range P ⊆ Set.range g := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint (R := R) y).map P.continuous).mem_open
      g.isOpenEmbedding.isOpen_range hx
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift g P hr)
  have he := (congrArg (· ≫ g) hφ).trans (IsOpenImmersion.lift_fac g P hr)
  have hc : φ.hom.comp C = i := by
    rw [← he, Category.assoc, hg, ← Spec.map_comp] at hP
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective hP)
  refine ⟨φ.hom Polynomial.X, he.symm.trans ?_⟩
  apply congrArg (· ≫ g)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact Polynomial.ringHom_ext' (hc.trans (eval₂RingHom_comp_C i _).symm) (eval₂_X i _).symm

/-- Over a local ring the chart containing the closed point contains the whole point. -/
theorem exists_chart [IsLocalRing R] (i : A →+* R) (P : affine R ⟶ L.X)
    (hP : P ≫ L.π = Spec.map (CommRingCat.ofHom i)) :
    (∃ x, P = L.leftPt i x) ∨ ∃ x, P = L.rightPt i x := by
  rcases Set.eq_univ_iff_forall.mp L.cover (P (IsLocalRing.closedPoint R)) with hx | hx
  · exact .inl (L.exists_coord L.l L.left i P hP hx)
  · exact .inr (L.exists_coord L.r L.right i P hP hx)

private lemma map_poly (i : A →+* R) (j : R →+* B) (x : R) :
    Spec.map (CommRingCat.ofHom j) ≫ polyPoint i x = polyPoint (j.comp i) (j x) := by
  rw [polyPoint, polyPoint, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p => hom_eval₂ p i j x))

private lemma coord_eq {Y : Scheme.{0}} {g : affine A[X] ⟶ Y} [Mono g]
    {i : A →+* R} {x y : R} (e : polyPoint i x ≫ g = polyPoint i y ≫ g) : x = y := by
  have he : eval₂RingHom i x = eval₂RingHom i y :=
    CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono g).mp e))
  exact (eval₂_X i x).symm.trans ((RingHom.congr_fun he Polynomial.X).trans (eval₂_X i y))

private lemma eq_of_map [IsLocalRing R] (i : A →+* R) (j : R →+* B) (hj : Function.Injective j)
    {P Q : affine R ⟶ L.X} (hP : P ≫ L.π = Spec.map (CommRingCat.ofHom i))
    (hQ : Q ≫ L.π = Spec.map (CommRingCat.ofHom i))
    (e : Spec.map (CommRingCat.ofHom j) ≫ P = Spec.map (CommRingCat.ofHom j) ≫ Q) : P = Q := by
  rcases L.exists_chart i P hP with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases L.exists_chart i Q hQ with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [leftPt, rightPt, ← Category.assoc, map_poly] at e
  · rw [hj (coord_eq e)]
  · apply (L.cross R i x y).mpr
    apply hj
    rw [map_mul, map_one]
    exact (L.cross B _ _ _).mp e
  · symm
    apply (L.cross R i y x).mpr
    apply hj
    rw [map_mul, map_one]
    exact (L.cross B _ _ _).mp e.symm
  · rw [hj (coord_eq e)]

private lemma valuation_cases [IsDomain R] [ValuationRing R] {K : Type} [Field K]
    [Algebra R K] [IsFractionRing R K] (x : K) :
    (∃ y : R, algebraMap R K y = x) ∨ ∃ y : R, x * algebraMap R K y = 1 := by
  by_cases hx : x = 0
  · exact .inl ⟨0, (map_zero _).trans hx.symm⟩
  rcases ValuationRing.isInteger_or_isInteger R x with h | ⟨y, hy⟩
  · exact .inl h
  · exact .inr ⟨y, by rw [hy, mul_inv_cancel₀ hx]⟩

/-- A fraction in either chart extends in that chart or, by inversion, in the other one. -/
theorem valuativeCriterion : ValuativeCriterion L.π := by
  intro S
  let i : A →+* S.R := (Spec.preimage S.i₂).hom
  have hi : Spec.map (CommRingCat.ofHom i) = S.i₂ := Spec.map_preimage S.i₂
  let j := algebraMap S.R S.K
  refine (unique_iff_subsingleton_and_nonempty _).mpr ⟨⟨fun P Q => ?_⟩, ?_⟩
  · exact CommSq.LiftStruct.ext (L.eq_of_map i j (IsFractionRing.injective S.R S.K)
      (P.fac_right.trans hi.symm) (Q.fac_right.trans hi.symm) (P.fac_left.trans Q.fac_left.symm))
  have hP : S.i₁ ≫ L.π = Spec.map (CommRingCat.ofHom (j.comp i)) := by
    rw [S.commSq.w, CommRingCat.ofHom_comp, Spec.map_comp, hi]
  have hl (x : S.R) := (L.chart_over L.l L.left i x).trans hi
  have hr (x : S.R) := (L.chart_over L.r L.right i x).trans hi
  rcases L.exists_chart (j.comp i) S.i₁ hP with ⟨x, hx⟩ | ⟨x, hx⟩
  · rcases valuation_cases (R := S.R) x with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨⟨L.leftPt i y, ?_, hl y⟩⟩
      rw [hx, leftPt, leftPt, ← Category.assoc, map_poly, hy]
    · refine ⟨⟨L.rightPt i y, ?_, hr y⟩⟩
      rw [hx, rightPt, ← Category.assoc, map_poly]
      exact ((L.cross S.K (j.comp i) x _).mpr hy).symm
  · rcases valuation_cases (R := S.R) x with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨⟨L.rightPt i y, ?_, hr y⟩⟩
      rw [hx, rightPt, rightPt, ← Category.assoc, map_poly, hy]
    · refine ⟨⟨L.leftPt i y, ?_, hl y⟩⟩
      rw [hx, leftPt, ← Category.assoc, map_poly]
      exact (L.cross S.K (j.comp i) _ x).mpr ((mul_comm _ _).trans hy)

instance isProper [IsNoetherianRing A] : IsProper L.π := by
  have : CompactSpace L.X := ⟨by
    rw [← L.cover]
    exact (isCompact_range L.l.continuous).union (isCompact_range L.r.continuous)⟩
  have : IsLocallyNoetherian L.X := LocallyOfFiniteType.isLocallyNoetherian L.π
  exact IsProper.of_valuativeCriterion L.π L.valuativeCriterion

#print axioms exists_chart
#print axioms flat
#print axioms locallyOfFiniteType
#print axioms valuativeCriterion
#print axioms isProper

end TorsionFields.Geometry.Line
