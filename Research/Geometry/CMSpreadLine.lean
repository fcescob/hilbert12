import Lib.Shimura.AbelianScheme.ParallelogramModelCoefficients
import Lib.Shimura.AbelianScheme.GlobalGoodReduction
import Lib.Shimura.AbelianScheme.CMPrincipalLocalization
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Projective parallelogram lines on the special fibres of a prescribed abelian scheme. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory Limits New New.ModelDescent NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 1500000

section Coefficients
open MonoidalCategory CartesianMonoidalCategory
variable {D C O ι : Type} [CommRing D] [IsNoetherianRing D] [CommRing C] [Algebra D C]
  [CommRing O] [Finite ι]

-- The square and frame argument of ERH's ParallelogramModelCoefficients, now relative
-- to a fixed integral group, keeping both maps of the marked projective spread.
private def diagonals {S : Scheme.{0}} {A : Over S} [AddObj A] (N : LineBundle A.left ι) :=
  ((N.pull (fst A A + snd A A).left).mul (N.pull (fst A A - snd A A).left)).mul
    ((N.pull (0 : A ⊗ A ⟶ A).left).pow 2)

private def sides {S : Scheme.{0}} {A : Over S} [AddObj A] (N : LineBundle A.left ι) :=
  ((N.pull (fst A A).left).mul (N.pull (snd A A).left)).pow 2

omit [Finite ι] in
private theorem square_eq {S : Scheme.{0}} {A Y : Over S} [AddObj A]
    (N : LineBundle A.left ι) (t : Y ⟶ A ⊗ A) :
    ((diagonals N).pull t.left).picClass = ((sides N).pull t.left).picClass ↔
      let x := t ≫ fst A A
      let y := t ≫ snd A A
      N.picClass.atPoint (x + y) + N.picClass.atPoint (x - y) + 2 • N.picClass.atPoint (0 : Y ⟶ A) =
        2 • (N.picClass.atPoint x + N.picClass.atPoint y) := by
  simp only [← Pic.pull_picClass, diagonals, sides, LineBundle.picClass_mul, LineBundle.picClass_pow,
    map_add, map_nsmul, ← Pic.pull_comp, Pic.atPoint, ← Over.comp_left, comp_add,
    AddGrpObj.comp_sub, AddMonObj.comp_zero]

private theorem spread_law (A : Over (Spec (.of D))) [IsAbelianScheme A] [ModuleObj O A]
    {X : Over (Spec (.of C))} [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap D C))).obj X ⟶ A}
    (hπ : IsGroupBaseChange (R := O) _ π) (N : LineBundle A.left ι)
    (par : (N.pull π.left).picClass.ParallelogramLaw (A := X)) :
    ∃ (R : Subalgebra D C) (_ : R.FG),
      let δ := specMap (algebraMap D R)
      (N.pull (pullback.fst A.hom δ)).picClass.ParallelogramLaw (A := (Over.pullback δ).obj A) := by
  let _ := Fintype.ofFinite ι
  let Q := A ⊗ A
  let b := specMap (algebraMap D C)
  let Y := (Over.pullback b).obj Q
  let t := (Over.mapPullbackAdj b).counit.app Q
  have eval {W : Over (Spec (.of C))} (z : W ⟶ X) :
      (N.pull π.left).picClass.atPoint (A := X) z = N.picClass.atPoint (A := A) (hπ.pointEquiv z) :=
    (Pic.pull_comp π.left z.left N.picClass).symm
  have compare (x y : (Over.map b).obj Y ⟶ A) :
      N.picClass.atPoint (x + y) + N.picClass.atPoint (x - y) +
        2 • N.picClass.atPoint (0 : (Over.map b).obj Y ⟶ A) =
        2 • (N.picClass.atPoint x + N.picClass.atPoint y) := by
    obtain ⟨x, rfl⟩ := hπ.pointEquiv.surjective x
    obtain ⟨y, rfl⟩ := hπ.pointEquiv.surjective y
    simpa only [eval, map_add, map_sub, map_zero] using par x y
  obtain ⟨f, hf⟩ := LineBundle.picClass_eq_iff.mp ((square_eq N t).mpr (compare _ _))
  have : LocallyOfFiniteType Q.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst A.hom A.hom ≫ A.hom))
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
  have : IsNoetherian Q.left := {}
  have : Flat Q.hom := inferInstanceAs (Flat (pullback.fst A.hom A.hom ≫ A.hom))
  obtain ⟨R, fg, g, frame, _⟩ := exists_frame_coefficients Q.hom ((diagonals N).mul (sides N).inv)
    Y.hom t.left (IsPullback.of_hasPullback Q.hom b) f hf
  let δ := specMap (algebraMap D R)
  let B := (Over.pullback δ).obj A
  have hq := Variety.isGroupBaseChange_counit (O := O) (A := A) δ
  refine ⟨R, fg, ?_⟩
  change (N.pull (pullback.fst A.hom δ)).picClass.ParallelogramLaw (A := B)
  intro W x y
  let w := lift (hq.pointEquiv x) (hq.pointEquiv y)
  let l := pullback.lift w.left W.hom (show w.left ≫ Q.hom = W.hom ≫ δ from w.w)
  have proj : l ≫ pullback.fst Q.hom δ = w.left := pullback.lift_fst ..
  have eqn : ((diagonals N).pull (pullback.fst Q.hom δ)).picClass =
      ((sides N).pull (pullback.fst Q.hom δ)).picClass := LineBundle.picClass_eq_iff.mpr ⟨g, frame⟩
  have onW := congrArg (Pic.pull l) eqn
  simp only [← Pic.pull_picClass, ← Pic.pull_comp, proj] at onW
  have vals := (square_eq N w).mp onW
  have ev (z : W ⟶ B) : (N.pull (pullback.fst A.hom δ)).picClass.atPoint (A := B) z =
      N.picClass.atPoint (A := A) (hq.pointEquiv z) := (Pic.pull_comp _ z.left N.picClass).symm
  simpa only [ev, map_add, map_sub, map_zero, w, lift_fst, lift_snd] using vals

/-- The projective coordinates and their parallelogram identity spread together.
The comparison back to the original model is the *given* marking `π`. -/
theorem exists_marked_parallelogram_spread
    (A : Over (Spec (.of D))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of C))) [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap D C))).obj X ⟶ A}
    (hπ : IsGroupBaseChange (R := O) _ π) (M : LineBundle X.left ι)
    (emb : M.IsProjEmbedding X.hom) (par : M.picClass.ParallelogramLaw) :
    ∃ (S : Subalgebra D C) (_ : Algebra.FiniteType D S) (Y : Over (Spec (.of S)))
      (_ : IsAbelianScheme Y) (_ : ModuleObj O Y)
      (p : (Over.map (specMap S.val.toRingHom)).obj X ⟶ Y)
      (q : (Over.map (specMap (algebraMap D S))).obj Y ⟶ A) (N : LineBundle Y.left ι),
      IsGroupBaseChange (R := O) _ p ∧ IsGroupBaseChange (R := O) _ q ∧
      p.left ≫ q.left = π.left ∧ N.IsProjEmbedding Y.hom ∧ N.pull p.left = M ∧
      N.picClass.ParallelogramLaw := by
  obtain ⟨R, _, B, _, _, u, v, H, hu, hv, comm, he, rfl⟩ :=
    exists_marked_projective_order_spread A X hπ M emb
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing D R
  obtain ⟨S, fg, law⟩ := spread_law B hu H par
  have : Algebra.FiniteType D S := (inferInstance : Algebra.FiniteType D R).trans
    ((Subalgebra.fg_iff_finiteType S).mp fg)
  let δ := specMap (algebraMap R S)
  let Y := (Over.pullback δ).obj B
  let ab : IsAbelianScheme Y := inferInstanceAs (IsAbelianScheme ((Over.pullback δ).obj B))
  let act : ModuleObj O Y := inferInstanceAs (ModuleObj O ((Over.pullback δ).obj B))
  have hc := Variety.isGroupBaseChange_counit (O := O) (A := B) δ
  obtain ⟨p, hp, fac⟩ := factor_linear_base_change (specMap S.val.toRingHom) δ
    (spMap_comp_eq S.val.comp_algebraMap) hu
  obtain ⟨q, hq, eq⟩ := compose_linear_base_changes
    (spMap_comp_eq (IsScalarTower.algebraMap_eq D R S).symm) hc hv
  refine ⟨S.restrictScalars D, inferInstanceAs (Algebra.FiniteType D S), Y, ab, act,
    p, q, H.pull (pullback.fst B.hom δ), hp, hq, ?_,
    he.of_isPullback hc.isPullback, ?_, law⟩
  · rw [eq, ← Category.assoc]
    exact (congrArg (· ≫ v.left) fac).trans comm
  · rw [← LineBundle.pull_comp, fac]

end Coefficients

section Specialization
variable {S T U : Scheme.{0}} {O ι : Type} [Ring O]

/-- Specialize on any marked fibre of the same model, not just on a chosen pullback. -/
theorem projective_parallelogram_of_factorization
    {b : S ⟶ T} {c : T ⟶ U} {d : S ⟶ U} (eq : b ≫ c = d)
    {A : Over U} [AddObj A] [ModuleObj O A]
    {Y : Over T} [AddObj Y] [ModuleObj O Y] {q : (Over.map c).obj Y ⟶ A}
    (hq : IsGroupBaseChange (R := O) _ q) (N : LineBundle Y.left ι)
    (emb : N.IsProjEmbedding Y.hom) (par : N.picClass.ParallelogramLaw)
    {Z : Over S} [AddObj Z] [ModuleObj O Z] {r : (Over.map d).obj Z ⟶ A}
    (hr : IsGroupBaseChange (R := O) _ r) :
    ∃ M : LineBundle Z.left ι, M.IsProjEmbedding Z.hom ∧ M.picClass.ParallelogramLaw := by
  have : IsLinear (R := O) (Iso.refl A).hom :=
    show IsLinear (R := O) (𝟙 A) from ⟨fun _ => Category.comp_id _⟩
  obtain ⟨e, _, _⟩ := (Variety.isGroupBaseChange_counit (O := O) (A := A) c).exists_linearIso hq
    (Iso.refl A)
  obtain ⟨u, hu, _⟩ := factor_linear_base_change b c eq hr
  have h := transport_linear_base_change hu e
  exact ⟨N.pull (u ≫ e.hom).left, emb.of_isPullback h.isPullback, parallelogram_base_change h par⟩

end Specialization

section Arithmetic
variable {L O ι : Type} [Field L] [NumberField L] [CommRing O] [Finite ι]

/-- A single denominator works for every specialization, including nonstandard
choices of cartesian square and further extensions of the residue fields. -/
theorem exists_projective_parallelogram_open
    (A : Over (Spec (.of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of L))) [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap (𝓞 L) L))).obj X ⟶ A}
    (hπ : IsGroupBaseChange (R := O) _ π) (M : LineBundle X.left ι)
    (emb : M.IsProjEmbedding X.hom) (par : M.picClass.ParallelogramLaw) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ {k : Type} [CommRing k] (ρ : 𝓞 L →+* k), IsUnit (ρ d) →
      ∀ {Z : Over (Spec (.of k))} [AddObj Z] [ModuleObj O Z]
        {r : (Over.map (specMap ρ)).obj Z ⟶ A}, IsGroupBaseChange (R := O) _ r →
        ∃ N : LineBundle Z.left ι, N.IsProjEmbedding Z.hom ∧ N.picClass.ParallelogramLaw := by
  obtain ⟨S, _, Y, _, _, _, _, N, _, hq, _, he, _, hp⟩ :=
    exists_marked_parallelogram_spread A X hπ M emb par
  have : Algebra.FiniteType ℤ S := (inferInstance : Algebra.FiniteType ℤ (𝓞 L)).trans inferInstance
  obtain ⟨d, hd, U, _, _, le⟩ := ERH.CMReduction.exists_principal_localization_containing
    (𝓞 L) L S.toSubring
  refine ⟨d, hd, ?_⟩
  intro k _ ρ hρ Z _ _ r hr
  let f := (IsLocalization.Away.lift (S := U) d hρ).comp (Subalgebra.inclusion (S := S) (T := U) le).toRingHom
  have eq : f.comp (algebraMap (𝓞 L) S) = ρ :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq (S := U) d hρ x
  exact projective_parallelogram_of_factorization (spMap_comp_eq eq) hq N he hp hr

/-- The finite set of primes excluded by a chosen denominator. -/
def lineExceptional (d : 𝓞 L) (hd : d ≠ 0) : Finset (HeightOneSpectrum (𝓞 L)) :=
  (Ideal.finite_factors (I := Ideal.span {d}) (Ideal.span_singleton_eq_bot.not.mpr hd)).toFinset

@[simp] theorem mem_lineExceptional {d : 𝓞 L} {hd : d ≠ 0} (v : HeightOneSpectrum (𝓞 L)) :
    v ∈ lineExceptional d hd ↔ d ∈ v.asIdeal := by
  simp only [lineExceptional, Set.Finite.mem_toFinset, Set.mem_ofPred, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem]

/-- A line over the actual finite residue field, with its projective embedding and
parallelogram law on every geometric fibre obtained by pulling back this same line. -/
theorem exists_residue_projective_parallelogram
    (A : Over (Spec (.of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj O A]
    (X : Over (Spec (.of L))) [IsAbelianScheme X] [ModuleObj O X]
    {π : (Over.map (specMap (algebraMap (𝓞 L) L))).obj X ⟶ A}
    (hπ : IsGroupBaseChange (R := O) _ π) (M : LineBundle X.left ι)
    (emb : M.IsProjEmbedding X.hom) (par : M.picClass.ParallelogramLaw) :
    ∃ (d : 𝓞 L) (hd : d ≠ 0), ∀ v : HeightOneSpectrum (𝓞 L), v ∉ lineExceptional d hd →
      let B := (Over.pullback (specMap (Ideal.Quotient.mk v.asIdeal))).obj A
      ∃ N : LineBundle B.left ι, N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw ∧
        ∀ {k : Type} [Field k] (i : (𝓞 L ⧸ v.asIdeal) →+* k)
          {Z : Over (Spec (.of k))} [AddObj Z] [ModuleObj O Z]
          {r : (Over.map (specMap i)).obj Z ⟶ B}, IsGroupBaseChange (R := O) _ r →
          (N.pull r.left).IsProjEmbedding Z.hom ∧
          (N.pull r.left).picClass.ParallelogramLaw (A := Z) := by
  obtain ⟨d, hd, h⟩ := exists_projective_parallelogram_open A X hπ M emb par
  refine ⟨d, hd, fun v hv => ?_⟩
  let _ := Ideal.Quotient.field v.asIdeal
  have hu : IsUnit (Ideal.Quotient.mk v.asIdeal d) :=
    isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr ((mem_lineExceptional v).not.mp hv))
  obtain ⟨N, he, hp⟩ := h _ hu (Variety.isGroupBaseChange_counit (O := O) (A := A) _)
  refine ⟨N, he, hp, ?_⟩
  intro k _ i Z _ _ r hr
  exact ⟨he.of_isPullback hr.isPullback, parallelogram_base_change hr hp⟩

end Arithmetic

#print axioms exists_marked_parallelogram_spread
#print axioms projective_parallelogram_of_factorization
#print axioms exists_projective_parallelogram_open
#print axioms exists_residue_projective_parallelogram
end TorsionFields.Geometry.CMModel
