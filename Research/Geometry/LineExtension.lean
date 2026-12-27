import Research.Geometry.Line

noncomputable section
namespace TorsionFields.Geometry.Line
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

section Gluing

variable {U V Z Y : Scheme.{0}} (i : U ⟶ Z) (j : V ⟶ Z)
  [IsOpenImmersion i] [IsOpenImmersion j] (cover : Set.range i ∪ Set.range j = Set.univ)

private def pairCover : Z.OpenCover.{0} where
  I₀ := Bool
  X b := Bool.rec U V b
  f b := by cases b; exact i; exact j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      have hz : z ∈ Set.range i ∪ Set.range j := by rw [cover]; trivial
      rcases hz with hz | hz
      · exact ⟨false, hz⟩
      · exact ⟨true, hz⟩
    · intro b
      cases b
      · exact ‹IsOpenImmersion i›
      · exact ‹IsOpenImmersion j›

include cover in
private lemma pair_ext {f g : Z ⟶ Y} (hi : i ≫ f = i ≫ g) (hj : j ≫ f = j ≫ g) : f = g := by
  refine Scheme.Cover.hom_ext (pairCover i j cover) _ _ fun b => ?_
  change Bool at b
  cases b
  · exact hi
  · exact hj

include cover in
/-- Compatibility on affine tests suffices on the full scheme-theoretic overlap. -/
private lemma glue_pair (u : U ⟶ Y) (v : V ⟶ Y)
    (h : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ U) (b : Spec R ⟶ V),
      a ≫ i = b ≫ j → a ≫ u = b ≫ v) : ∃ f : Z ⟶ Y, i ≫ f = u ∧ j ≫ f = v := by
  have agree (W : Scheme.{0}) (a : W ⟶ U) (b : W ⟶ V) (hab : a ≫ i = b ≫ j) :
      a ≫ u = b ≫ v := by
    refine Scheme.Cover.hom_ext W.affineOpenCover.openCover _ _ fun k => ?_
    rw [← Category.assoc, ← Category.assoc]
    exact h (W.affineOpenCover.X k) (W.affineOpenCover.f k ≫ a) (W.affineOpenCover.f k ≫ b)
      (by rw [Category.assoc, Category.assoc, hab])
  let 𝒰 := pairCover i j cover
  let maps : ∀ b : 𝒰.I₀, 𝒰.X b ⟶ Y := by
    intro b
    change Bool at b
    cases b
    · exact u
    · exact v
  have compatible : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ maps x =
      pullback.snd _ _ ≫ maps y := by
    intro x y
    change Bool at x y
    cases x <;> cases y
    · exact congrArg (· ≫ u) ((cancel_mono i).mp (pullback.condition (f := i) (g := i)))
    · exact agree _ (pullback.fst i j) (pullback.snd i j) pullback.condition
    · exact (agree _ (pullback.snd j i) (pullback.fst j i) pullback.condition.symm).symm
    · exact congrArg (· ≫ v) ((cancel_mono j).mp (pullback.condition (f := j) (g := j)))
  exact ⟨𝒰.glueMorphisms maps compatible, 𝒰.ι_glueMorphisms maps compatible false,
    𝒰.ι_glueMorphisms maps compatible true⟩

end Gluing

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

private abbrev specMap (φ : A →+* R) : affine R ⟶ affine A := Spec.map (CommRingCat.ofHom φ)

private lemma specMap_comp (φ : R →+* S) (ψ : A →+* R) :
    specMap φ ≫ specMap ψ = specMap (φ.comp ψ) := by
  rw [specMap, specMap, specMap, CommRingCat.ofHom_comp, Spec.map_comp]

private lemma as_eval (φ : A[X] →+* R) :
    φ = eval₂RingHom (φ.comp C) (φ Polynomial.X) := by
  apply Polynomial.ringHom_ext <;> simp [coe_eval₂RingHom]

private lemma specMap_polyPoint (φ : R →+* S) (i : A →+* R) (s : R) :
    specMap φ ≫ polyPoint i s = polyPoint (φ.comp i) (φ s) := by
  change specMap φ ≫ specMap (eval₂RingHom i s) = specMap _
  rw [specMap_comp]
  exact congrArg specMap (RingHom.ext fun p => p.hom_eval₂ i φ s)

private lemma polyPoint_base (i : A →+* R) (s : R) :
    polyPoint i s ≫ specMap C = specMap i := by
  change specMap (eval₂RingHom i s) ≫ specMap C = _
  rw [specMap_comp, eval₂RingHom_comp_C]

variable (L : Line A)

private lemma left_base (i : A →+* R) (s : R) : L.leftPt i s ≫ L.π = specMap i := by
  rw [leftPt, Category.assoc, L.left]
  exact polyPoint_base i s

private lemma right_base (i : A →+* R) (s : R) : L.rightPt i s ≫ L.π = specMap i := by
  rw [rightPt, Category.assoc, L.right]
  exact polyPoint_base i s

private abbrev loc (Q : A[X]) := algebraMap A[X] (Localization.Away Q)

private lemma punctured : ∃ a : affine (Localization.Away (Polynomial.X : A[X])) ⟶ affine A[X],
    specMap (loc (Polynomial.X : A[X])) ≫ L.r = a ≫ L.l := by
  let φ := loc (Polynomial.X : A[X])
  refine ⟨polyPoint (φ.comp C) (IsLocalization.Away.invSelf (Polynomial.X : A[X])), ?_⟩
  have he : specMap φ = polyPoint (φ.comp C) (φ Polynomial.X) := congrArg specMap (as_eval φ)
  rw [he]
  refine ((L.cross _ _ _ _).mpr ?_).symm
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (Polynomial.X : A[X])

/-- The left chart determines a morphism over the base: on the right chart we
can cancel restriction to the dominant localization away from the coordinate. -/
theorem hom_ext [IsDomain A] [IsSeparated L.π] {f g : L.X ⟶ L.X}
    (hf : f ≫ L.π = L.π) (hg : g ≫ L.π = L.π) (hl : L.l ≫ f = L.l ≫ g) : f = g := by
  refine pair_ext L.l L.r L.cover hl ?_
  let φ := loc (Polynomial.X : A[X])
  have hinj : Function.Injective φ := IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have : IsDominant (specMap φ) := by
    apply (isDominant_iff _).mpr
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).mpr
    rw [(RingHom.injective_iff_ker_eq_bot φ).mp hinj]
    exact bot_le
  refine ext_of_isDominant_of_isSeparated L.π (by rw [Category.assoc, Category.assoc, hf, hg])
    (specMap φ) ?_
  obtain ⟨a, ha⟩ := punctured L
  rw [← Category.assoc, ← Category.assoc, ha, Category.assoc, Category.assoc, hl]

private lemma mem_range_loc (Q : A[X]) (y : PrimeSpectrum A[X]) (hy : Q ∉ y.asIdeal) :
    y ∈ Set.range (specMap (loc Q)) := by
  change y ∈ Set.range (PrimeSpectrum.comap (loc Q))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away Q) Q]
  exact hy

/-- At every prime containing the coordinate, the reverse polynomial is `1`
modulo that prime, so the second open still contains infinity. -/
private lemma extension_cover (P : A[X]) (h : P.Monic) :
    Set.range L.l ∪ Set.range (specMap (loc P.reverse) ≫ L.r) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x ∈ Set.range L.l ∪ Set.range L.r := by rw [L.cover]; trivial
  rcases hx with hx | ⟨y, rfl⟩
  · exact Or.inl hx
  change PrimeSpectrum A[X] at y
  by_cases hX : Polynomial.X ∈ y.asIdeal
  · have hy : P.reverse ∉ y.asIdeal := by
      intro hy
      have hd : (Polynomial.X : A[X]) ∣ 1 - P.reverse := by
        rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_zero_reverse, h.leadingCoeff, sub_self]
      have h1 := y.asIdeal.add_mem (y.asIdeal.mem_of_dvd hd hX) hy
      rw [sub_add_cancel] at h1
      exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    obtain ⟨z, rfl⟩ := mem_range_loc P.reverse y hy
    exact Or.inr ⟨z, rfl⟩
  · obtain ⟨z, rfl⟩ := mem_range_loc Polynomial.X y hX
    obtain ⟨a, ha⟩ := punctured L
    exact Or.inl ⟨a z, congrArg (fun f => f z) ha.symm⟩

private lemma apply_left (P : A[X]) (i : A →+* R) (s : R) :
    polyPoint i s ≫ L.leftPt C P = L.leftPt i (P.eval₂ i s) := by
  change specMap (eval₂RingHom i s) ≫ polyPoint C P ≫ L.l = _
  rw [← Category.assoc, specMap_polyPoint, eval₂RingHom_comp_C]
  rfl

private def infinityCoord (P : A[X]) : Localization.Away P.reverse :=
  loc P.reverse Polynomial.X ^ P.natDegree * IsLocalization.Away.invSelf P.reverse

private lemma infinityCoord_mul (P : A[X]) :
    infinityCoord P * loc P.reverse P.reverse = loc P.reverse Polynomial.X ^ P.natDegree := by
  rw [infinityCoord, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, mul_one]

private abbrev atInfinity (P : A[X]) :=
  L.rightPt ((loc P.reverse).comp C) (infinityCoord P)

private lemma apply_right (P : A[X]) (ψ : Localization.Away P.reverse →+* R)
    (i : A →+* R) (s : R) (e : ψ.comp (loc P.reverse) = eval₂RingHom i s) :
    specMap ψ ≫ specMap (loc P.reverse) ≫ L.r = L.rightPt i s ∧
    specMap ψ ≫ atInfinity L P = L.rightPt i (ψ (infinityCoord P)) ∧
    ψ (infinityCoord P) * P.reverse.eval₂ i s = s ^ P.natDegree := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, specMap_comp, e]
    rfl
  · rw [atInfinity, rightPt, ← Category.assoc, specMap_polyPoint, ← RingHom.comp_assoc,
      e, eval₂RingHom_comp_C]
  · have hm := congrArg ψ (infinityCoord_mul P)
    rw [map_mul, map_pow, ← RingHom.comp_apply, ← RingHom.comp_apply, e,
      coe_eval₂RingHom, eval₂_X] at hm
    exact hm

private lemma reciprocal (P : A[X]) (i : A →+* R) (s t u : R)
    (hst : s * t = 1) (hu : u * P.reverse.eval₂ i t = t ^ P.natDegree) :
    P.eval₂ i s * u = 1 := by
  let := invertibleOfRightInverse s t hst
  rw [← eval₂_reverse_mul_pow i s P, invOf_eq_right_inv hst, mul_right_comm,
    mul_comm _ u, hu, ← mul_pow, mul_comm t, hst, one_pow]

private lemma overlap (P : A[X]) (R : CommRingCat.{0}) (a : Spec R ⟶ affine A[X])
    (b : Spec R ⟶ affine (Localization.Away P.reverse))
    (hab : a ≫ L.l = b ≫ specMap (loc P.reverse) ≫ L.r) :
    a ≫ L.leftPt C P = b ≫ atInfinity L P := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
  let i := φ.hom.comp (C : A →+* A[X])
  let s := φ.hom Polynomial.X
  let β := ψ.hom.comp (loc P.reverse)
  let j := β.comp C
  let t := β Polynomial.X
  have ha : Spec.map φ = polyPoint i s := congrArg specMap (as_eval φ.hom)
  obtain ⟨hb, hb', hu⟩ := apply_right L P ψ.hom j t (as_eval β)
  have hψ : Spec.map ψ = specMap ψ.hom := rfl
  rw [ha, hψ, hb] at hab
  change L.leftPt i s = L.rightPt j t at hab
  have hij : i = j := by
    have he := congrArg (· ≫ L.π) hab
    rw [left_base, right_base] at he
    exact CommRingCat.hom_ext_iff.mp (Spec.map_injective he)
  rw [ha, apply_left, hψ, hb', hij]
  rw [hij] at hab
  exact (L.cross _ j _ _).mpr (reciprocal P j s t _ ((L.cross _ j s t).mp hab) hu)

/-- Glue polynomial evaluation to the reciprocal formula near infinity.
The construction also works for the degree-zero monic polynomial. -/
theorem extend [IsProper L.π] (P : A[X]) (h : P.Monic) (_hn : 0 < P.natDegree) :
    ∃ f, L.Extends P P.natDegree f := by
  obtain ⟨f, hl, hr⟩ := glue_pair L.l (specMap (loc P.reverse) ≫ L.r)
    (extension_cover L P h) (L.leftPt C P) (atInfinity L P) (overlap L P)
  refine ⟨f, ?_, ?_, ?_⟩
  · refine pair_ext L.l (specMap (loc P.reverse) ≫ L.r) (extension_cover L P h) ?_ ?_
    · rw [← Category.assoc, hl, left_base, L.left]
    · rw [← Category.assoc, hr, atInfinity, right_base, Category.assoc, L.right]
      exact (specMap_comp _ _).symm
  · intro R _ i s
    rw [leftPt, Category.assoc, hl, apply_left]
  · intro R _ i s t hu ht
    let ψ : Localization.Away P.reverse →+* R :=
      IsLocalization.Away.lift P.reverse (g := eval₂RingHom i s) hu
    obtain ⟨ha, hb, hm⟩ := apply_right L P ψ i s
      (IsLocalization.Away.lift_comp P.reverse (g := eval₂RingHom i s) hu)
    have he := hu.mul_right_cancel (hm.trans ht.symm)
    rw [← ha, Category.assoc, hr, hb, he]

#print axioms hom_ext
#print axioms extend

end TorsionFields.Geometry.Line
