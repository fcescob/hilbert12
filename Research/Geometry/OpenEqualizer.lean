import Research.Geometry.InverseEvaluationDescent

/-! Preperiodic equalizers near a special fiber. The ambient model need not be
proper: only those generic points specializing to that fiber are counted. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

variable {K : Type} [Field K] [NumberField K]

namespace Model
variable (Y : Model K)

abbrev preperiodicEqualizer (v : Place K) (i a : ℕ) :=
  equalizer (Y.ψ (primeId v ^ (i + a))) (Y.ψ (primeId v ^ i))

abbrev preperiodicMap (v : Place K) (i a : ℕ) : Y.preperiodicEqualizer v i a ⟶ Base K :=
  equalizer.ι (Y.ψ (primeId v ^ (i + a))) (Y.ψ (primeId v ^ i)) ≫ Y.π

/-- On the residue field one can cancel each initial Frobenius even when the
field is imperfect: the map on spectra is faithfully flat. -/
private theorem finite_preperiodic_fiber (v : Place K) (i : ℕ) {a : ℕ} (ha : 0 < a) :
    (Y.preperiodicMap v i a ⁻¹' {⟨v.asIdeal, inferInstance⟩}).Finite := by
  have : Y.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from Y.π]
    infer_instance
  let E := Y.preperiodicEqualizer v i a
  let j : E ⟶ Y.X := equalizer.ι (Y.ψ (primeId v ^ (i + a))) (Y.ψ (primeId v ^ i))
  refine finite_special_fiber (j ≫ Y.π) v fun x hx ↦ ?_
  let P := E.fromSpecResidueField x ≫ j
  obtain ⟨r, hr⟩ := Spec.map_surjective (P ≫ Y.π)
  let s : Spec (E.residueField x) := ⟨⊥, inferInstance⟩
  have he : Spec.map r s = ⟨v.asIdeal, inferInstance⟩ := by
    rw [hr, show P = _ from rfl, Category.assoc, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply, hx]
  have hv : v.asIdeal ≤ RingHom.ker r.hom := (congrArg PrimeSpectrum.asIdeal he).ge
  obtain ⟨F, hF⟩ := ReturnComparison.exists_frobenius v r.hom hv
  have hφ := Y.frobenius v _ r.hom hv F hF P hr.symm
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom F))
  have cancel (n : ℕ) (e : P ≫ Y.ψ (primeId v ^ (n + a)) = P ≫ Y.ψ (primeId v ^ n)) :
      P ≫ Y.ψ (primeId v ^ a) = P := by
    induction n with
    | zero => simpa [Y.one] using e
    | succ n ih =>
      rw [Nat.succ_add, pow_succ' _ (n + a), pow_succ' _ n, Y.mul, Y.mul,
        ← Category.assoc, ← Category.assoc, hφ, Category.assoc, Category.assoc] at e
      exact ih ((cancel_epi _).mp e)
  refine Y.finite_residue_of_fixed v ha r.hom hv P hr.symm (cancel i ?_)
  unfold P
  rw [Category.assoc, Category.assoc]
  exact congrArg (E.fromSpecResidueField x ≫ ·) (equalizer.condition _ _)

/-- The quasi-finite locus of the preperiodic equalizer contains the entire
special fiber, including when there is a nonzero preperiod. -/
theorem exists_preperiodic_open (v : Place K) (i : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ U : (Y.preperiodicEqualizer v i a).Opens,
      Y.preperiodicMap v i a ⁻¹' {⟨v.asIdeal, inferInstance⟩} ⊆ U ∧
      LocallyQuasiFinite (U.ι ≫ Y.preperiodicMap v i a) := by
  let f := Y.preperiodicMap v i a
  refine ⟨f.quasiFiniteLocus, fun x (hx : f x = ⟨v.asIdeal, inferInstance⟩) ↦ ?_, inferInstance⟩
  have : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr (by
    rw [hx]; exact Y.finite_preperiodic_fiber v i ha)
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

variable {F : Type} [Field F] [Algebra K F]

/-- The image of the field-valued point specializes to a point over `v`.
For points of a closed subscheme this can equivalently be tested there. -/
def SpecializesAt (v : Place K) (P : Y.Pt F) : Prop :=
  ∃ y : Y.X, P.val ⟨⊥, inferInstance⟩ ⤳ y ∧ Y.π y = ⟨v.asIdeal, inferInstance⟩

variable {v : Place K} {P : Y.Pt F} {i a : ℕ}

/-- In particular, testing specialization in the ambient model is equivalent
to testing it on the preperiodic equalizer. -/
lemma specializesAt_iff_of_closedImmersion {T : Scheme.{0}} (j : T ⟶ Y.X) [IsClosedImmersion j]
    (e : Spec (CommRingCat.of F) ⟶ T) (he : e ≫ j = P.val) :
    Y.SpecializesAt v P ↔ ∃ z : T, e ⟨⊥, inferInstance⟩ ⤳ z ∧
      (j ≫ Y.π) z = ⟨v.asIdeal, inferInstance⟩ := by
  let s : Spec (CommRingCat.of F) := ⟨⊥, inferInstance⟩
  constructor
  · rintro ⟨y, hy, hv⟩
    have hsp : j (e s) ⤳ y := by rw [← Scheme.Hom.comp_apply, he]; exact hy
    obtain ⟨z, hz, hzy⟩ := j.isClosedMap.specializingMap hsp
    exact ⟨z, hz, (congrArg Y.π hzy).trans hv⟩
  · rintro ⟨z, hz, hv⟩
    refine ⟨j z, ?_, hv⟩
    rw [← he]
    exact hz.map j.continuous

lemma specializesAt_act (hs : Y.SpecializesAt v P) (b : Id K) :
    Y.SpecializesAt v (Y.act b P) := by
  obtain ⟨y, hy, hv⟩ := hs
  refine ⟨Y.ψ b y, hy.map (Y.ψ b).continuous, ?_⟩
  rw [← Scheme.Hom.comp_apply, Y.over, hv]

lemma specializesAt_of_local {R : Type} [CommRing R] [IsLocalRing R] (j : R →+* F)
    (Q : Spec (CommRingCat.of R) ⟶ Y.X) (hQ : Spec.map (CommRingCat.ofHom j) ≫ Q = P.val)
    (hv : (Q ≫ Y.π) (IsLocalRing.closedPoint R) = ⟨v.asIdeal, inferInstance⟩) :
    Y.SpecializesAt v P := by
  refine ⟨Q (IsLocalRing.closedPoint R), ?_, hv⟩
  rw [← hQ]
  exact (IsLocalRing.specializes_closedPoint
    (Spec.map (CommRingCat.ofHom j) ⟨⊥, inferInstance⟩)).map Q.continuous

/-- One finite generic scheme works simultaneously for every field of points. -/
private theorem preperiodic_finite_factor (v : Place K) (i : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ (T : Scheme.{0}) (π : T ⟶ Spec (CommRingCat.of K)), IsFinite π ∧
      ∃ g : T ⟶ Y.X, ∀ {L : Type} [Field L] [Algebra K L] (P : Y.Pt L),
        Y.act (primeId v ^ (i + a)) P = Y.act (primeId v ^ i) P → Y.SpecializesAt v P →
        ∃ Q : Spec (CommRingCat.of L) ⟶ T,
          Q ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧ Q ≫ g = P.val := by
  have : Y.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from Y.π]
    infer_instance
  obtain ⟨U, hU, hq⟩ := Y.exists_preperiodic_open v i ha
  let j := equalizer.ι (Y.ψ (primeId v ^ (i + a))) (Y.ψ (primeId v ^ i))
  have : IsLocallyNoetherian (Y.preperiodicEqualizer v i a) :=
    LocallyOfFiniteType.isLocallyNoetherian (j ≫ Y.π)
  let f := U.ι ≫ Y.preperiodicMap v i a
  let π := pullback.snd f (genericMap K K)
  refine ⟨_, π, IsFinite.of_locallyQuasiFinite π,
    pullback.fst f (genericMap K K) ≫ U.ι ≫ j, ?_⟩
  intro L _ _ P he hs
  let e := equalizer.lift P.val (congrArg Subtype.val he)
  have hej : e ≫ j = P.val := equalizer.lift_ι _ _
  obtain ⟨z, hz, hv⟩ := (Y.specializesAt_iff_of_closedImmersion j e hej).mp hs
  let s : Spec (CommRingCat.of L) := ⟨⊥, inferInstance⟩
  have hr : Set.range e ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t s]
    exact hz.mem_open U.isOpen (hU hv)
  let l := IsOpenImmersion.lift U.ι e hr
  have hl : l ≫ U.ι ≫ j = P.val := by rw [← Category.assoc, IsOpenImmersion.lift_fac, hej]
  let r := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hlf : l ≫ f = r ≫ genericMap K K := by
    change l ≫ U.ι ≫ j ≫ Y.π = _
    rw [← Category.assoc U.ι, ← Category.assoc l, hl, P.property]
    unfold r genericMap
    rw [← Spec.map_comp]
    rfl
  refine ⟨pullback.lift l r hlf, pullback.lift_snd _ _ _, ?_⟩
  rw [pullback.lift_fst_assoc, hl]

/-- Finiteness of a prescribed preperiod and period on points specializing at `v`. -/
theorem finite_preperiodic_specializing (v : Place K) (i : ℕ) {a : ℕ} (ha : 0 < a) :
    {P : Y.Pt F | Y.act (primeId v ^ (i + a)) P = Y.act (primeId v ^ i) P ∧
      Y.SpecializesAt v P}.Finite := by
  obtain ⟨T, π, hπ, g, hg⟩ := Y.preperiodic_finite_factor v i ha
  let S := {P : Y.Pt F | Y.act (primeId v ^ (i + a)) P = Y.act (primeId v ^ i) P ∧
    Y.SpecializesAt v P}
  let r := Spec.map (CommRingCat.ofHom (algebraMap K F))
  have := finite_point_fiber π r
  choose Q hQ he using fun P : S ↦ hg P.val P.property.1 P.property.2
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun P : S ↦ (⟨Q P, hQ P⟩ :
    {R : Spec (CommRingCat.of F) ⟶ T // R ≫ π = r})) ?_
  intro P P' e
  exact Subtype.ext (Subtype.ext ((he P).symm.trans
    ((congrArg (· ≫ g) (congrArg Subtype.val e)).trans (he P'))))

/-- All ideal translates specialize too. Thus the same finite scheme controls
the entire orbit and gives a field of definition inside the original field. -/
theorem preperiodic_specializing (ha : 0 < a)
    (he : Y.act (primeId v ^ (i + a)) P = Y.act (primeId v ^ i) P) (hs : Y.SpecializesAt v P) :
    (Set.range fun b ↦ Y.act b P).Finite ∧
      ∃ L : IntermediateField K F, FiniteDimensional K L ∧ ∃ Q : Y.Pt L, Y.change L.val Q = P := by
  constructor
  · refine (Y.finite_preperiodic_specializing v i ha).subset ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨?_, Y.specializesAt_act hs b⟩
    rw [Y.act_comm b, Y.act_comm b, he]
  obtain ⟨T, π, hπ, g, hg⟩ := Y.preperiodic_finite_factor v i ha
  obtain ⟨R, hR, hRg⟩ := hg P he hs
  obtain ⟨L, hL, Q, hQ⟩ := Disk.descend_finite_point π R hR
  let t := Spec.map (CommRingCat.ofHom L.val.toRingHom)
  have hq : t ≫ Q ≫ g = P.val := by rw [← Category.assoc, hQ, hRg]
  have := Flat.epi_of_flat_of_surjective t
  refine ⟨L, hL, ⟨Q ≫ g, (cancel_epi t).mp ?_⟩, Subtype.ext hq⟩
  rw [← Category.assoc, hq, P.property]
  unfold t genericMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ (L.val.commutes _).symm))

/-- An integral preperiodic point has finite joint orbit and descends. Neither
completeness of the local ring nor a bound on the ambient field is needed. -/
theorem preperiodic_of_local {R : Type} [CommRing R] [IsLocalRing R] (j : R →+* F)
    (Q : Spec (CommRingCat.of R) ⟶ Y.X) (hQ : Spec.map (CommRingCat.ofHom j) ≫ Q = P.val)
    (hv : (Q ≫ Y.π) (IsLocalRing.closedPoint R) = ⟨v.asIdeal, inferInstance⟩) (ha : 0 < a)
    (he : Y.act (primeId v ^ (i + a)) P = Y.act (primeId v ^ i) P) :
    (Set.range fun b ↦ Y.act b P).Finite ∧
      ∃ L : IntermediateField K F, FiniteDimensional K L ∧ ∃ Q : Y.Pt L, Y.change L.val Q = P :=
  Y.preperiodic_specializing ha he (Y.specializesAt_of_local j Q hQ hv)

#print axioms exists_preperiodic_open
#print axioms specializesAt_iff_of_closedImmersion
#print axioms specializesAt_act
#print axioms specializesAt_of_local
#print axioms finite_preperiodic_specializing
#print axioms preperiodic_specializing
#print axioms preperiodic_of_local
end Model
end TorsionFields.Geometry
