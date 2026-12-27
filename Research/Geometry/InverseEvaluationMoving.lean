import Research.Geometry.InverseEvaluation
import Research.Geometry.InverseEvaluationDescent

/-! Moving ideals on a subscheme of a base changed proper model. The projection
need not be injective: the point's map to the new base is kept fixed separately. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {O : Type} [CommRing O] {X : Scheme.{0}} {Y : Model K} [IsProper Y.π]
  {g : Spec (CommRingCat.of O) ⟶ Base K} {j : X ⟶ pullback Y.π g} [Mono j]
  {f : X ⟶ X} {a : Id K} {z : Spec (CommRingCat.of O) ⟶ X}
  [Algebra K ℂ] {u : IdeleGroup K} {U : Level K → (X ⟶ X)}

/-- Fixing the finite-orbit field gives equality on points of a base change,
even when their residue fields cannot be embedded into `ℂ`. -/
theorem eventually_fix_baseEnd_of_inverse (M : MovingIdeals u)
    (hfix : Fixes (recK K u) Y.finiteField) {Z : Y.Pt F}
    (hZ : (Set.range fun b => Y.act b Z).Finite) {L : Type} [Field L]
    (i : F →+* L) (Q : Spec (CommRingCat.of L) ⟶ pullback Y.π g)
    (hQ : (Q ≫ pullback.fst Y.π g) ≫ Y.ψ a = sp i ≫ Z.val) :
    ∀ᶠ m in atTop, Q ≫ Y.baseEnd g (M.a m) = Q := by
  let : Algebra K L := (i.comp (algebraMap K F)).toAlgebra
  let e : F →ₐ[K] L := ⟨i, fun _ => rfl⟩
  have hπ : (Q ≫ pullback.fst Y.π g) ≫ Y.π = genericMap K L := by
    refine Eq.trans ?_ (Y.change e Z).property
    change _ = (sp i ≫ Z.val) ≫ Y.π
    rw [← hQ, Category.assoc (Q ≫ _), Y.over]
  let P : Y.Pt L := ⟨_, hπ⟩
  have he : Y.act a P = Y.change e Z := Subtype.ext hQ
  have hp : (Set.range fun b => Y.act b P).Finite := by
    apply finiteOrbit_of_act Y (a := a)
    rw [he]
    exact (Y.finite_orbit_change e Z).mpr hZ
  refine (eventually_act_of_finiteOrbit Y M hfix hp).mono fun m hm => ?_
  apply pullback.hom_ext
  · rw [Category.assoc, Y.baseEnd_fst, ← Category.assoc]
    exact congrArg Subtype.val hm
  · rw [Category.assoc, Y.baseEnd_snd]

omit [IsProper Y.π] [Mono j] [Algebra K ℂ] in
private lemma restrict_pow (hf : f ≫ j = j ≫ Y.baseEnd g a) (n : ℕ) :
    (End.of f ^ n) ≫ j = j ≫ Y.baseEnd g (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, End.one_def, Category.id_comp, pow_zero, Y.baseEnd_one, Category.comp_id]
  | succ n ih =>
    rw [pow_succ', End.mul_def, Category.assoc, hf, ← Category.assoc, ih,
      Category.assoc, pow_succ, Y.baseEnd_mul]

variable [Algebra O F]

/-- Each inverse point of a section projecting to a finite joint orbit is fixed
pointwise on a tail. The restrictions of the moving operators are only needed
eventually; neither global invariance of the subscheme nor finiteness of `f` is needed. -/
theorem eventually_fix_inverse_of_moving (M : MovingIdeals u)
    (hfix : Fixes (recK K u) Y.finiteField) (hf : f ≫ j = j ≫ Y.baseEnd g a)
    (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
    {Z : Y.Pt F} (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = Z.val)
    (hZ : (Set.range fun b => Y.act b Z).Finite) {L : Type} [Field L]
    (i : F →+* L) (Q : Spec (CommRingCat.of L) ⟶ X) (n : ℕ)
    (hn : Q ≫ End.of f ^ n = sp i ≫ sp (algebraMap O F) ≫ z) :
    ∀ᶠ m in atTop, Q ≫ U m = Q := by
  have hQ : ((Q ≫ j) ≫ pullback.fst Y.π g) ≫ Y.ψ (a ^ n) = sp i ≫ Z.val := by
    rw [Category.assoc, ← Y.baseEnd_fst, ← Category.assoc, Category.assoc Q j,
      ← restrict_pow hf, ← Category.assoc, hn, ← hzZ]
    simp only [Category.assoc]
  filter_upwards [hU, eventually_fix_baseEnd_of_inverse M hfix hZ i _ hQ] with m hm he
  apply (cancel_mono j).mp
  rw [Category.assoc, hm, ← Category.assoc, he]

variable [IsDomain O] [IsFractionRing O F]

/-- Fixation also holds integrally on the section itself, by separatedness of the
original model. In particular its reduction is eventually fixed. -/
theorem eventually_fix_section_of_moving (M : MovingIdeals u)
    (hfix : Fixes (recK K u) Y.finiteField)
    (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
    {Z : Y.Pt F} (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = Z.val)
    (hZ : (Set.range fun b => Y.act b Z).Finite) :
    ∀ᶠ m in atTop, z ≫ U m = z := by
  have : IsDominant (sp (algebraMap O F)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap O F)).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F)]
      exact bot_le)⟩
  filter_upwards [hU, eventually_act_of_finiteOrbit Y M hfix hZ] with m hm he
  apply (cancel_mono j).mp
  rw [Category.assoc, hm]
  apply pullback.hom_ext
  · simp only [Category.assoc, Y.baseEnd_fst]
    refine ext_of_isDominant_of_isSeparated Y.π ?_ (sp (algebraMap O F)) ?_
    · simp only [Category.assoc, Y.over]
    · simp only [← Category.assoc] at hzZ ⊢
      rw [hzZ]
      exact congrArg Subtype.val he
  · simp only [Category.assoc, Y.baseEnd_snd]

variable [IsLocalRing O] {y : X}

/-- The pointwise hypothesis of inverse-jet comparison on the original stalk,
for restrictions of a moving family to a subscheme of a base change. -/
theorem eventually_loop_of_moving (M : MovingIdeals u)
    (hfix : Fixes (recK K u) Y.finiteField) (hf : f ≫ j = j ≫ Y.baseEnd g a)
    (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
    {Z : Y.Pt F} (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = Z.val)
    (hZ : (Set.range fun b => Y.act b Z).Finite)
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hy : z (closedPoint O) = y)
    (hfy : f y = y) (hUy : ∀ m, U m y = y)
    (P : PrimeSpectrum (X.presheaf.stalk y)) (hP : P ∈ inverseOrbit (loop f y hfy) (sectionPrime z y hy)) :
    ∀ᶠ m in atTop, ∀ b, loop (U m) y (hUy m) b - b ∈ P.asIdeal := by
  refine eventually_loop_of_fixing_inverse F hz hy ?_ hfy hUy ?_ P hP
  · rw [← Category.assoc, hf, Category.assoc, Y.baseEnd_snd]
  · intro L _ i Q _ n hn
    exact eventually_fix_inverse_of_moving M hfix hf hU hzZ hZ i Q n hn

/-- For a positive iterate at a prime the finite-orbit condition is automatic:
all joint translates of the section lie in the same finite return locus. -/
theorem eventually_loop_of_moving_prime (F : Type) [Field F] [Algebra K F] [Algebra O F]
    [IsFractionRing O F] (hg : sp (algebraMap O F) ≫ g = genericMap K F)
    (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    {v : Place K} {r : ℕ} (hr : 0 < r) (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
    (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
    (hfy : f y = y) (hUy : ∀ m, U m y = y)
    (P : PrimeSpectrum (X.presheaf.stalk y)) (hP : P ∈ inverseOrbit (loop f y hfy) (sectionPrime z y hy)) :
    ∀ᶠ m in atTop, ∀ b, loop (U m) y (hUy m) b - b ∈ P.asIdeal := by
  let Z : Y.Pt F := ⟨sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g, by
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc j, ← Category.assoc z, hz, Category.id_comp, hg]⟩
  have he : Y.act (primeId v ^ r) Z = Z := by
    apply Subtype.ext
    change (sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g) ≫ Y.ψ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, ← Y.baseEnd_fst,
      ← Category.assoc j, ← hf, Category.assoc f, ← Category.assoc z, hzf]
  have hZ : (Set.range fun b => Y.act b Z).Finite := by
    refine (Y.finite_return_points v hr).subset ?_
    rintro _ ⟨b, rfl⟩
    exact (Y.act_comm _ _ _).trans (congrArg (Y.act b) he)
  exact eventually_loop_of_moving M hfix hf hU rfl hZ hz hy hfy hUy P hP

#print axioms eventually_fix_baseEnd_of_inverse
#print axioms eventually_fix_inverse_of_moving
#print axioms eventually_fix_section_of_moving
#print axioms eventually_loop_of_moving
#print axioms eventually_loop_of_moving_prime
end TorsionFields.Geometry.Disk
