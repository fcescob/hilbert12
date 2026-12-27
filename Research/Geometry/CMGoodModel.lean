import Research.Geometry.CMIdempotent
import Research.Geometry.CMThetaTorus
import Research.Geometry.CMSeed
import Research.Geometry.CMWeak
import New.Derivatives.Vacuum.NumberFieldCMPeriods
import Lib.Shimura.AbelianScheme.CMSpreadLieChart
import Lib.Shimura.AbelianScheme.ParallelogramModelCoefficients
import Lib.Shimura.AbelianScheme.DenseLinearComparison

/-! Projective complex multiplication of arbitrary type, with maximal order,
ideal periods, and a single abelian scheme with everywhere good reduction.
The base-change argument is adapted from AxiomMath/erh-totally-real,
`BottomCMModelConstruction.lean`; no restrictions on a defining discriminant,
auxiliary totally real field, or polarization type enter the result. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 2000000

/-- The projective uniformisation has the full integer lattice, before descent. -/
theorem exists_complex_model (E : Type) [Field E] [CMType E] :
    ∃ (B : Over (Spec (.of ℂ))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B)
      (ι : Type) (_ : Finite ι) (M : LineBundle B.left ι)
      (v : Uniformisation B (InfinitePlace E × Unit → ℂ)),
      M.IsProjEmbedding B.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) B.hom ∧
      (∀ (a : 𝓞 E) z, v.expMap (fun w => Φ w.1 (a : E) * z w) = a • v.expMap z) ∧
      ∀ z, z ∈ v.lattice ↔ ∃ a : 𝓞 E, z = fun w => Φ w.1 (a : E) := by
  obtain ⟨F,_,_,_,_,β,hβ,h⟩ := exists_extension E
  obtain ⟨A,_,_,ι,_,N,u,emb,par,_,act,lat⟩ := exists_rank_one_model F β hβ
  obtain ⟨B,hB,hO,M,v,hv⟩ := exists_integer_uniformisation_of_extension E F h A N emb par u act lat
  exact ⟨B,hB,hO,ι,inferInstance,M,v,hv⟩

variable (E : Type) [Field E] [CMType E]

abbrev complexPoint {L : Type} [Field L] [NumberField L] (η : L →+* ℂ) :=
  specMap (η.comp (algebraMap (𝓞 L) L))

/-- The isomorphism to the complex fibre preserves the given group structure
and the entire order action, not just the isogeny class. -/
structure GoodModel (L : Type) [Field L] [NumberField L] (η : L →+* ℂ) where
  A : Over (Spec (.of (𝓞 L)))
  [abelian : IsAbelianScheme A]
  [order : ModuleObj (𝓞 E) A]
  dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom
  X : Over (Spec (.of ℂ))
  [complexAbelian : IsAbelianScheme X]
  [complexOrder : ModuleObj (𝓞 E) X]
  q : (Over.map (complexPoint η)).obj X ⟶ A
  cartesian : IsGroupBaseChange (R := 𝓞 E) (complexPoint η) q
  ι : Type
  [finite : Finite ι]
  N : LineBundle X.left ι
  emb : N.IsProjEmbedding X.hom
  par : N.picClass.ParallelogramLaw
  I : (FractionalIdeal (𝓞 E)⁰ E)ˣ
  u : Uniformisation X (InfinitePlace E × Unit → ℂ)
  action : ∀ (a : 𝓞 E) z, u.expMap (fun w => Φ w.1 (a : E) * z w) = a • u.expMap z
  lattice : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), z = fun w => Φ w.1 a

attribute [instance] GoodModel.abelian GoodModel.order GoodModel.complexAbelian
  GoodModel.complexOrder GoodModel.finite

/-- Everywhere-good reduction after one number-field extension for each CM type. -/
theorem exists_good_model : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (η : L →+* ℂ), Nonempty (GoodModel E L η) := by
  obtain ⟨B,_,_,ι,_,M,u,emb,par,dim,action,_⟩ := exists_complex_model E
  obtain ⟨K,_,X,_,_,N,hN,hpar,hd,I,v,hv,hl⟩ :=
    ERH.CMReduction.exists_numberField_ideal_uniformisation B M emb par dim u action
  obtain ⟨L,_,_,_,_,A,_,_,e,he⟩ := ModelDescent.exists_global_model_of_completed_models X
    (completedModel_of_ideal_uniformisation X N hN hd I v hv hl)
  let η : L →ₐ[K] ℂ := IsAlgClosed.lift
  have hp := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := X) (specMap K.val.toRingHom)
  obtain ⟨q₀,hq₀,-⟩ := ModelDescent.factor_linear_base_change (specMap η.toRingHom)
    (specMap (algebraMap K L)) (ModelDescent.spMap_comp_eq η.comp_algebraMap) hp
  have : IsLinear (R := 𝓞 E) e.symm.hom := {
    toIsAddMonHom := inferInstanceAs (IsAdditive e.inv)
    smul_id_comp := fun a => by
      change (a • 𝟙 _) ≫ e.inv = a • e.inv
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        IsLinear.smul_comp, Iso.inv_hom_id] }
  have c := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := A) (specMap (algebraMap (𝓞 L) L))
  obtain ⟨q,hq,-⟩ := ModelDescent.compose_linear_base_changes (d := complexPoint η.toRingHom)
    (ModelDescent.spMap_comp_eq rfl) (ModelDescent.transport_linear_base_change hq₀ e.symm) c
  have hi : Function.Injective (η.toRingHom.comp (algebraMap (𝓞 L) L)) :=
    fun _ _ h => Subtype.ext (η.injective h)
  have : IsSchemeTheoreticallyDominant (complexPoint η.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi
  have hd' := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hp.isPullback hd
  exact ⟨L,inferInstance,inferInstance,η.toRingHom,⟨{
    A := A, dim := ModelDescent.relativeDimension_of_complex_fibre A hq.isPullback hd'
    X := _, q := q, cartesian := hq, ι := ι, N := N.pull (Limits.pullback.fst X.hom _)
    emb := hN.of_isPullback hp.isPullback
    par := ModelDescent.parallelogram_base_change hp hpar
    I := I, u := v, action := hv, lattice := hl }⟩⟩

variable {E} {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
  {η : L →+* ℂ} {τ : F →+* ℂ}

/-- One may enlarge the coefficient field while keeping the same marked complex fibre. -/
def GoodModel.extend (G : GoodModel E L η) (j : L →+* F) (e : τ.comp j = η) : GoodModel E F τ := by
  let b := specMap (RingOfIntegers.mapRingHom j)
  have h : complexPoint τ ≫ b = complexPoint η := by
    apply ModelDescent.spMap_comp_eq
    exact RingHom.ext fun x => DFunLike.congr_fun e x.val
  let r := ModelDescent.factor_linear_base_change (complexPoint τ) b h G.cartesian
  exact { A := (Over.pullback b).obj G.A
          dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
            (IsPullback.of_hasPullback G.A.hom b) G.dim
          X := G.X, q := r.choose, cartesian := r.choose_spec.1
          ι := G.ι, N := G.N, emb := G.emb, par := G.par, I := G.I
          u := G.u, action := G.action, lattice := G.lattice }

#print axioms exists_complex_model
#print axioms exists_good_model
#print axioms GoodModel.extend
end TorsionFields.Geometry.CMModel
