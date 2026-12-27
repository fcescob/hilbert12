import Research.Geometry.CMConjugateIsogeny
import New.Derivatives.Vacuum.NumberFieldCMPeriods
import Lib.Shimura.AbelianScheme.FiniteMultiplication

/-! Conjugating a complex abelian scheme by a field automorphism stabilizing its CM type.
Only the algebraic tangent matrices are conjugated; no continuity of the automorphism is used. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New ERH.CMReduction
open scoped Classical nonZeroDivisors Matrix
set_option maxHeartbeats 2000000

variable {A : Over (Spec (.of ℂ))} [IsAbelianScheme A]

/-- Read the relative dimension off the given exponential, without a dimension hypothesis. -/
theorem relativeDimension_of_uniformisation {X : Type} [FinComplexSpace X]
    (u : Uniformisation A X) : SmoothOfRelativeDimension (Module.finrank ℂ X) A.hom := by
  let x := (u.expMap 0).left (IsLocalRing.closedPoint ℂ)
  obtain ⟨_, hU, W, hW, hx, e, hs⟩ := Smooth.exists_isStandardSmooth A.hom x
  obtain ⟨d, hd⟩ := exists_isStandardSmoothOfRelativeDimension hs
  have dim : SmoothOfRelativeDimension d A.hom :=
    AddObj.property_of_isOpenImmersion A.hom (inferInstanceAs (AddObj A)) hW.fromSpec
      ⟨hW.isoSpec.hom ⟨x, hx⟩⟩ (smoothOfRelativeDimension_fromSpec_comp hU hW e hd)
  rwa [u.finrank_eq_relativeDimension dim]

private theorem identity_base_change {O : Type} [Ring O] [ModuleObj O A] :
    IsGroupBaseChange (A := A) (B := A) (R := O) (𝟙 _) ((Over.mapId _).hom.app A) := by
  refine ⟨IsPullback.of_id_fst, ?_⟩
  intro U
  have h (x : U ⟶ A) : (Over.map (𝟙 _)).map x ≫ (Over.mapId _).hom.app A =
      (Over.mapId _).hom.app U ≫ x := (Over.mapId _).hom.naturality x
  constructor
  · intro x y
    rw [h, h, h, comp_add]
  · intro a x
    rw [h, h, ModuleObj.comp_smul]

variable {E : Type} [Field E] [CMType E] [ModuleObj (𝓞 E) A]
local notation "g" => Fintype.card (InfinitePlace E)
local notation "V" => (InfinitePlace E × Unit → ℂ)
local notation "Frac" => FractionalIdeal (𝓞 E)⁰ E

/-- The simultaneous eigenbasis on the original exponential is ordered by the *images*
of the embeddings. Its conjugate therefore has the original ordered CM characters. -/
theorem exists_conjugate_tangent_matrices (u : Uniformisation A V)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (σ : ℂ ≃+* ℂ) (hσ : ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w)) :
    SmoothOfRelativeDimension g A.hom ∧
    ∃ (W : A.left.Opens) (z : Fin g → Γ(A.left,W)) (m : 𝓞 E → Matrix (Fin g) (Fin g) ℂ)
      (Q : Matrix (Fin g) (Fin g) ℂ), IsLieChart A (specMap σ.toRingHom) W z m ∧
      IsUnit Q ∧ ∀ a, m a * Q = Q * cmTypeMatrix E a := by
  obtain ⟨e, he⟩ := hσ
  have dim : SmoothOfRelativeDimension g A.hom := by simpa using relativeDimension_of_uniformisation u
  obtain ⟨W, z, m, chart⟩ := exists_isLieChart (O := 𝓞 E) dim (𝟙 _)
  have hc : IsLieChart A (𝟙 _) W z m := chart (φ := 𝟙 _) (by simp)
  let F (a : 𝓞 E) : V →L[ℂ] V :=
    ContinuousLinearMap.pi fun w ↦ Φ w.1 (a : E) • ContinuousLinearMap.proj w
  obtain ⟨T, _, intertwine⟩ := u.exists_lieChartDerivative (F := F) act hc
    (identity_base_change (A := A) (O := 𝓞 E)) (by simp)
  let ord := Fintype.equivFin (InfinitePlace E)
  let idx : (InfinitePlace E × Unit) ≃ Fin g := (Equiv.prodPUnit _).trans (e.trans ord)
  let change := (LinearEquiv.funCongrLeft ℂ ℂ idx).trans T
  let U := LinearMap.toMatrix' change.toLinearMap
  have hU : IsUnit U := LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr change.bijective)
  let chars (a : 𝓞 E) (i : Fin g) := Φ (e.symm (ord.symm i)) (a : E)
  have cmp (a : 𝓞 E) : m a * U = U * Matrix.diagonal (chars a) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec, U, LinearMap.toMatrix'_mulVec]
    change m a *ᵥ T (v ∘ idx) = T ((Matrix.diagonal (chars a) *ᵥ v) ∘ idx)
    rw [← intertwine]
    apply congrArg T
    funext w
    change Φ w.1 (a : E) * v (ord (e w.1)) = (Matrix.diagonal (chars a) *ᵥ v) (ord (e w.1))
    simp [Matrix.mulVec_diagonal, chars]
  refine ⟨dim, W, z, fun a ↦ (m a).map σ.toRingHom, U.map σ.toRingHom,
    chart (φ := CommRingCat.ofHom σ.toRingHom) (Category.comp_id _),
    hU.map σ.toRingHom.mapMatrix, fun a ↦ ?_⟩
  rw [← Matrix.map_mul, cmp]
  ext i j
  have h (w : InfinitePlace E) : σ.toRingHom (Φ w (a : E)) = Φ (e w) (a : E) :=
    DFunLike.congr_fun (he w) (a : E)
  simp only [cmTypeMatrix, Matrix.map_apply, Matrix.mul_diagonal, map_mul, chars, h,
    Equiv.apply_symm_apply, ord]

/-- Normalize the periods of an ordered CM exponential by one nonzero period.
This is the ideal construction of `NumberFieldCMPeriods`, on the given variety. -/
theorem exists_ideal_uniformisation_of_ordered_action
    (v : Uniformisation A (Fin g → ℂ))
    (hv : ∀ (a : 𝓞 E) z,
      v.expMap (fun i ↦ Φ ((Fintype.equivFin (InfinitePlace E)).symm i) (a : E) * z i) =
        a • v.expMap z) :
    ∃ (I : Fracˣ) (u : Uniformisation A V),
      (∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z) ∧
      ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a := by
  let ord := Fintype.equivFin (InfinitePlace E)
  let φ (i : Fin g) := Φ (ord.symm i)
  have degree : Module.finrank ℚ E = 2 * Fintype.card (Fin g) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have stable (a : 𝓞 E) (y : v.lattice) : (fun i ↦ φ i (a : E) * y.val i) ∈ v.lattice := by
    rw [v.eq_zero_iff, hv, (v.eq_zero_iff _).mp y.property, smul_zero]
  have rank : Module.finrank ℤ v.lattice = Module.finrank ℚ E := by
    rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, degree]
  have : Nontrivial v.lattice := Module.nontrivial_of_finrank_pos (R := ℤ)
    (rank.symm ▸ Module.finrank_pos (R := ℚ) (M := E))
  obtain ⟨x, hx⟩ := exists_ne (0 : v.lattice)
  obtain ⟨nz, I, _, period⟩ := Periods.exists_periodIdeal φ degree v.lattice stable x hx
  let idx : Fin g ≃ InfinitePlace E × Unit := ord.symm.trans (Equiv.prodPUnit _).symm
  let scale := LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ (x.val i) (nz i))
  let T := ((LinearEquiv.funCongrLeft ℂ ℂ idx).trans scale).toContinuousLinearEquiv
  refine ⟨I, v.ofLinearEquiv T, ?_, ?_⟩
  · intro a w
    change v.expMap (T _) = a • v.expMap (T w)
    rw [← hv]
    apply congrArg v.expMap
    funext i
    exact mul_left_comm (x.val i) (φ i (a : E)) (w (idx i))
  · intro w
    rw [Uniformisation.mem_lattice_ofLinearEquiv, period]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · funext j
      obtain ⟨i, rfl⟩ := idx.surjective j
      exact mul_left_cancel₀ (nz i) ((congrFun h i).trans (mul_comm ..))
    · subst w
      exact funext fun i ↦ mul_comm _ _

variable {ι : Type} [Finite ι] {N : LineBundle A.left ι}

/-- The actual pullback along `σ` has the same type, with some invertible ideal as
periods. Its projective line bundle is the pullback of the specified one. -/
theorem exists_conjugate_ideal_uniformisation (u : Uniformisation A V)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (σ : ℂ ≃+* ℂ) (hσ : ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w)) :
    let b := specMap σ.toRingHom
    let B := (Over.pullback b).obj A
    let M : LineBundle B.left ι := N.pull (Limits.pullback.fst A.hom b)
    M.IsProjEmbedding B.hom ∧ M.picClass.ParallelogramLaw ∧ SmoothOfRelativeDimension g B.hom ∧
    ∃ (J : Fracˣ) (v : Uniformisation B V),
      (∀ (a : 𝓞 E) z, v.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • v.expMap z) ∧
      ∀ z, z ∈ v.lattice ↔ ∃ a ∈ (J : Frac), z = fun w ↦ Φ w.1 a := by
  intro b B M
  obtain ⟨dim, W, z, m, Q, chart, unit, eqn⟩ := exists_conjugate_tangent_matrices u act σ hσ
  have hp := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := A) b
  obtain ⟨v, hv⟩ := exists_uniformisation_of_tangent_matrices σ.toRingHom A emb dim chart
    (fun a i ↦ Φ ((Fintype.equivFin (InfinitePlace E)).symm i) (a : E)) Q unit eqn
  exact ⟨emb.of_isPullback hp.isPullback, ModelDescent.parallelogram_base_change hp par,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hp.isPullback dim,
    exists_ideal_uniformisation_of_ordered_action v hv⟩

/-- The two factorisations of multiplication give quasi-finiteness and surjectivity,
respectively; flatness follows from the isogeny criterion over a local base. -/
theorem isIsogeny_of_mul_composites {R : Type} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (.of R))} [IsAbelianScheme X] [IsAbelianScheme Y]
    {m : ℕ} (hm : 0 < m) {f : X ⟶ Y} [IsAdditive f] {r : Y ⟶ X}
    (hf : f ≫ r = m • 𝟙 X) (hr : r ≫ f = m • 𝟙 Y) : IsIsogeny f := by
  have := Variety.isFinite_nsmul_id X hm.ne'
  have finite : LocallyQuasiFinite (m • 𝟙 X).left := inferInstance
  have onto : Surjective (m • 𝟙 Y).left := IsAbelianScheme.nsmul_surjective m hm.ne'
  rw [← hf, Over.comp_left] at finite
  rw [← hr, Over.comp_left] at onto
  exact Variety.isIsogeny_of_locallyQuasiFinite f (.of_comp _ r.left) (.of_comp r.left _)

/-- An automorphism preserving the CM type gives order-linear isogenies in both
directions, with the same positive integer as both composites. -/
theorem exists_conjugate_isogenies (u : Uniformisation A V)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun w ↦ Φ w.1 (a : E) * z w) = a • u.expMap z)
    (I : Fracˣ) (lat : ∀ z, z ∈ u.lattice ↔ ∃ a ∈ (I : Frac), z = fun w ↦ Φ w.1 a)
    (σ : ℂ ≃+* ℂ) (hσ : ∃ e : InfinitePlace E ≃ InfinitePlace E,
      ∀ w, σ.toRingHom.comp (Φ w) = Φ (e w)) :
    let B := (Over.pullback (specMap σ.toRingHom)).obj A
    ∃ (m : ℕ) (f : B ⟶ A) (r : A ⟶ B), 0 < m ∧ IsLinear (R := 𝓞 E) f ∧
      IsLinear (R := 𝓞 E) r ∧ f ≫ r = m • 𝟙 B ∧ r ≫ f = m • 𝟙 A ∧ IsIsogeny f ∧ IsIsogeny r := by
  intro B
  obtain ⟨emb', par', _, J, v, act', lat'⟩ := exists_conjugate_ideal_uniformisation u emb par act σ hσ
  obtain ⟨m, f, r, hm, hf, hr, hfr, hrf⟩ :=
    exists_order_isogenies_of_ideal_periods v u emb' par' emb par act' act J I lat' lat
  exact ⟨m, f, r, hm, hf, hr, hfr, hrf, isIsogeny_of_mul_composites hm hfr hrf,
    isIsogeny_of_mul_composites hm hrf hfr⟩

#print axioms relativeDimension_of_uniformisation
#print axioms exists_conjugate_tangent_matrices
#print axioms exists_ideal_uniformisation_of_ordered_action
#print axioms exists_conjugate_ideal_uniformisation
#print axioms isIsogeny_of_mul_composites
#print axioms exists_conjugate_isogenies
end TorsionFields.Geometry.CMModel
