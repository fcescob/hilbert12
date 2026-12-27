import Research.Geometry.CMConjugate
import Research.Geometry.CMGoodModel
import Research.Geometry.CMReflex
import Research.Geometry.CMSpreadLine

/-! Stabilization of the reflex CM type and ideal periods on arbitrary marked fibres. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical Pointwise nonZeroDivisors
set_option maxHeartbeats 2000000

/-- A row stabilizer permutes the actual embeddings selected by its CM type. -/
theorem permutes_Φ_of_stabilizer {E : Type} [Field E] [NumberField E] [IsCMField E]
    {B : Row E} (hB : HalfRow B) (σ : Aut) (hσ : σ ∈ MulAction.stabilizer Aut B) :
    letI := cmTypeOfHalfRow hB
    ∃ e : InfinitePlace E ≃ InfinitePlace E, ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w) := by
  let := cmTypeOfHalfRow hB
  let ρ (w : InfinitePlace E) := (Φ w).toRatAlgHom
  have range : Set.range ρ = B := range_Φ_cmTypeOfHalfRow hB
  have perm (w : InfinitePlace E) : ∃ v : InfinitePlace E, σ.toRingHom.comp (Φ w) = Φ v := by
    have hw : ρ w ∈ B := range ▸ Set.mem_range_self w
    have hw' : σ • ρ w ∈ Set.range ρ := by
      rw [range, ← MulAction.mem_stabilizer_iff.mp hσ]
      exact Set.smul_mem_smul_set hw
    obtain ⟨v, hv⟩ := hw'
    exact ⟨v, RingHom.ext fun x ↦ DFunLike.congr_fun hv.symm x⟩
  choose p hp using perm
  have inj : Function.Injective p := by
    intro w v hwv
    have he : σ.toRingHom.comp (Φ w) = σ.toRingHom.comp (Φ v) := by rw [hp, hp, hwv]
    have eq : Φ w = Φ v := RingHom.ext fun x ↦ σ.injective (DFunLike.congr_fun he x)
    exact (mk_Φ w).symm.trans ((congrArg InfinitePlace.mk eq).trans (mk_Φ v))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), hp⟩

/-- The inverse type on the reflex field of a half row is preserved over the
original field, with no normality assumption on either field. -/
theorem permutes_Φ_reflex {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {B : Row K} (hB : HalfRow B) (σ : Gal(ℂ/K)) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (CMReflex.typeRow_halfRow B hB)
    ∃ e : InfinitePlace (CMReflex.field B) ≃ InfinitePlace (CMReflex.field B),
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w) := by
  let := CMReflex.isCMField hB
  exact permutes_Φ_of_stabilizer (CMReflex.typeRow_halfRow B hB) (σ.restrictScalars ℚ)
    (CMReflex.stabilizes_typeRow B σ)

/-- Postcompose a uniformisation by an additive isomorphism. The cover and period
lattice are unchanged; the inverse gives the universal property. -/
def transport_uniformisation {A X : Over (Spec (.of ℂ))} [AddObj A] [AddObj X]
    {W : Type} [FinComplexSpace W] (v : Uniformisation A W) (e : A ≅ X)
    [IsAdditive e.hom] [IsAdditive e.inv] : Uniformisation X W where
  expMap := (IsAddMonHom.addMonoidHom e.hom _).comp v.expMap
  lattice := v.lattice
  surjective := by
    intro x
    obtain ⟨z, hz⟩ := v.surjective (x ≫ e.inv)
    refine ⟨z, ?_⟩
    change v.expMap z ≫ e.hom = x
    rw [hz, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  eq_zero_iff := by
    intro z
    change z ∈ v.lattice ↔ v.expMap z ≫ e.hom = 0
    rw [v.eq_zero_iff, ← cancel_mono e.hom, AddMonObj.zero_comp]
  immersive := by
    intro z
    have sq : IsPullback e.hom.left A.hom X.hom (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
    simpa only [atGeneric_eq] using! v.isHolomorphicImmersionAt_of_isPullback sq z
  universal := by
    intro Y _ γ hγ
    obtain ⟨F, hF⟩ := v.universal ((IsAddMonHom.addMonoidHom e.inv _).comp γ)
      (by simpa only [atGeneric_eq] using! hγ.comp_hom e.inv.left)
    refine ⟨F, fun z ↦ ?_⟩
    change v.expMap (F z) ≫ e.hom = γ z
    rw [hF, AddMonoidHom.comp_apply, IsAddMonHom.addMonoidHom_apply,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On a noncanonical cartesian fibre the given group law is itself abelian-scheme
structure. In particular integer multiplication is a base change of multiplication. -/
@[instance_reducible]
private def markedAbelianScheme {S T : Scheme.{0}} {O : Type} [Ring O] {b : T ⟶ S}
    {A : Over S} [IsAbelianScheme A] [ModuleObj O A] {X : Over T} [AddObj X] [ModuleObj O X]
    {p : (Over.map b).obj X ⟶ A} (hp : IsGroupBaseChange (R := O) b p) : IsAbelianScheme X where
  toAddObj := inferInstance
  toSmooth := MorphismProperty.of_isPullback (P := @Smooth) hp.isPullback inferInstance
  toIsProper := MorphismProperty.of_isPullback (P := @IsProper) hp.isPullback inferInstance
  nsmul_surjective m hm := by
    have sq : IsPullback (m • 𝟙 X).left p.left p.left (m • 𝟙 A).left := by
      refine IsPullback.of_right ?_ (hp.nsmul_id_comp m) hp.isPullback.flip
      rw [Over.w, Over.w]
      exact hp.isPullback.flip
    exact MorphismProperty.of_isPullback (P := @Surjective) sq.flip
      (IsAbelianScheme.nsmul_surjective m hm)

variable {E : Type} [Field E] [CMType E]
local notation "V" => (InfinitePlace E × Unit → ℂ)
local notation "Frac" => FractionalIdeal (𝓞 E)⁰ E

/-- The marked action is faithful: equality of scheme maps gives equality of the
linear lifts, and just one coordinate of these determines the algebraic integer. -/
theorem orderScalar_injective_of_uniformisation {X : Over (Spec (.of ℂ))}
    [AddObj X] [ModuleObj (𝓞 E) X] (u : Uniformisation X V)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z) :
    Function.Injective (fun a : 𝓞 E ↦ a • 𝟙 X) := by
  intro a b hab
  change a • 𝟙 X = b • 𝟙 X at hab
  let D (c : 𝓞 E) : V →L[ℂ] V :=
    ContinuousLinearMap.pi fun w ↦ Φ w.1 (c : E) • ContinuousLinearMap.proj w
  have lift (c : 𝓞 E) (z : V) : u.expMap (D c z) = u.expMap z ≫ (c • 𝟙 X) := by
    rw [ModuleObj.comp_smul, Category.comp_id]
    exact act c z
  have eq : D a = D b := u.linear_ext fun z ↦ by rw [lift, lift, hab]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have he : Φ w (a : E) * 1 = Φ w (b : E) * 1 :=
    congrFun (DFunLike.congr_fun eq (fun _ ↦ 1)) (w, ())
  rw [mul_one, mul_one] at he
  exact Subtype.ext ((Φ w).injective he)

variable {L : Type} [Field L] [NumberField L] {η τ : L →+* ℂ}
  (G : GoodModel E L η) (σ : ℂ ≃+* ℂ)
  (hσ : ∃ e : InfinitePlace E ≃ InfinitePlace E, ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w))
  {X : Over (Spec (.of ℂ))} [AddObj X] [ModuleObj (𝓞 E) X]
  {p : (Over.map (complexPoint τ)).obj X ⟶ G.A}
  (hp : IsGroupBaseChange (R := 𝓞 E) (complexPoint τ) p)

include hσ hp in
/-- The fibre may be marked by any cartesian comparison, not necessarily the
chosen pullback. The conjugate exponential transfers along the linear comparison. -/
theorem GoodModel.exists_conjugate_ideal_uniformisation (hτ : σ.toRingHom.comp η = τ := by rfl) :
    ∃ (M : LineBundle X.left G.ι) (I : Fracˣ) (u : Uniformisation X V),
      M.IsProjEmbedding X.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom ∧
      (∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z) ∧
      ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a := by
  have eq : specMap σ.toRingHom ≫ complexPoint η = complexPoint τ :=
    ModelDescent.spMap_comp_eq (RingHom.ext fun a ↦ DFunLike.congr_fun hτ a.val)
  obtain ⟨M, emb, par⟩ := projective_parallelogram_of_factorization eq G.cartesian G.N G.emb G.par hp
  obtain ⟨_, _, _, I, v, act, lat⟩ := CMModel.exists_conjugate_ideal_uniformisation
    G.u G.emb G.par G.action σ hσ
  obtain ⟨_, hy, _⟩ := ModelDescent.compose_linear_base_changes eq
    (Variety.isGroupBaseChange_counit (A := G.X) (O := 𝓞 E) _) G.cartesian
  have : IsLinear (R := 𝓞 E) (Iso.refl G.A).hom :=
    show IsLinear (R := 𝓞 E) (𝟙 G.A) from ⟨fun _ ↦ Category.comp_id _⟩
  obtain ⟨e, _, _⟩ := hy.exists_linearIso hp (Iso.refl G.A)
  refine ⟨M, I, transport_uniformisation v e, emb, par,
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hp.isPullback G.dim, ?_, lat⟩
  intro a z
  change v.expMap _ ≫ e.hom = a • (v.expMap z ≫ e.hom)
  rw [act, IsLinear.smul_comp]

include hσ hp in
/-- The order-linear endomorphisms of a marked conjugate fibre are precisely the
order scalars, uniquely, without a change of the order or its action. -/
theorem GoodModel.conjugate_isLinear_iff (t : X ⟶ X) (hτ : σ.toRingHom.comp η = τ := by rfl) :
    IsLinear (R := 𝓞 E) t ↔ ∃! a : 𝓞 E, t = a • 𝟙 X := by
  constructor
  · intro ht
    obtain ⟨_, I, u, _, _, _, act, lat⟩ := G.exists_conjugate_ideal_uniformisation σ hσ hp hτ
    let := markedAbelianScheme hp
    obtain ⟨a, ha⟩ := exists_scalar_of_ideal_periods u act I lat t
    exact ⟨a, ha, fun _ hb ↦ orderScalar_injective_of_uniformisation u act (hb.symm.trans ha)⟩
  · rintro ⟨a, rfl, _⟩
    exact ⟨fun b ↦ by rw [ModuleObj.comp_smul, Category.comp_id, smul_comm]⟩

#print axioms permutes_Φ_of_stabilizer
#print axioms permutes_Φ_reflex
#print axioms transport_uniformisation
#print axioms orderScalar_injective_of_uniformisation
#print axioms GoodModel.exists_conjugate_ideal_uniformisation
#print axioms GoodModel.conjugate_isLinear_iff
end TorsionFields.Geometry.CMModel
