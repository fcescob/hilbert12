import Research.Geometry.ChartTangentPoint

/-! Comparison of the generic tangent representation with the integral
Jacobian in a split chart. The columns are determined by actual dual-number
points, not by a similarity criterion for commuting matrices. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Disk Rigidity.Chart TangentMatrix
open scoped Classical Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] (C : Y.SplitChart P ι v J)

local notation "κ" => (PadicInt.Coe.ringHom (p := p))

abbrev Test : Type := Y.X.presheaf.stalk (C.projection C.y)

lemma specializes : Y.tangentPoint P ⤳ C.projection C.y := by
  have he := congrArg (fun f : Spec (.of ℚ_[p]) ⟶ Y.X => f (closedPoint ℚ_[p])) C.generic_eq
  change C.projection (C.z (sp κ _)) = P.val (sp ι _) at he
  rw [show sp ι (closedPoint ℚ_[p]) = closedPoint D from comap_closedPoint ι] at he
  rw [show Y.tangentPoint P = _ from he.symm]
  exact ((specializes_closedPoint _).map C.z.continuous).map C.projection.continuous

/-- Read the same germ using either the original scheme or the first jet. -/
lemma read_germ {w : Y.X} (h : w ⤳ C.projection C.y)
    (t : Y.X.presheaf.stalk w →+* DualNumber ℚ_[p]) {x : J → ℚ_[p]}
    (he : C.genericJet x = sp t ≫ Y.X.fromSpecStalk w) (r : C.Test) :
    C.jetEval x ((C.projection.stalkMap C.y).hom r) =
      t ((Y.X.presheaf.stalkSpecializes h).hom r) := by
  suffices (C.jetEval x).comp (C.projection.stalkMap C.y).hom =
      t.comp (Y.X.presheaf.stalkSpecializes h).hom from RingHom.congr_fun this r
  have hq : sp (C.projection.stalkMap C.y).hom ≫ Y.X.fromSpecStalk (C.projection C.y) =
      C.source.fromSpecStalk C.y ≫ C.projection := Scheme.SpecMap_stalkMap_fromSpecStalk _
  have hs : sp (Y.X.presheaf.stalkSpecializes h).hom ≫ Y.X.fromSpecStalk (C.projection C.y) =
      Y.X.fromSpecStalk w := Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  apply sp_inj
  rw [← cancel_mono (Y.X.fromSpecStalk (C.projection C.y)), sp_comp, sp_comp, Category.assoc,
    Category.assoc, hq, hs, ← Category.assoc]
  exact he

section Generic
variable [Algebra K ℚ_[p]] (Q : Y.Pt ℚ_[p]) (hQ : Q.val = sp ι ≫ P.val)

private lemma specializes_change (hQ : Q.val = sp ι ≫ P.val) :
    Y.tangentPoint Q ⤳ C.projection C.y := by
  have h : Y.tangentPoint Q = Y.tangentPoint P := by
    change Q.val _ = _
    rw [hQ]
    exact congrArg P.val (show sp ι (closedPoint ℚ_[p]) = closedPoint D from comap_closedPoint ι)
  rw [h]
  exact C.specializes

private lemma tangent_ext (h : Y.tangentPoint Q ⤳ C.projection C.y)
    {u w : Y.TangentSpace Q} (he : ∀ r : C.Test,
      u.val ((Y.X.presheaf.stalkSpecializes h).hom r) =
        w.val ((Y.X.presheaf.stalkSpecializes h).hom r)) : u = w := by
  let s := (Y.X.presheaf.stalkSpecializes h).hom
  have hs : sp s ≫ Y.X.fromSpecStalk (C.projection C.y) = Y.X.fromSpecStalk (Y.tangentPoint Q) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have hu : (dualHom u).comp s = (dualHom w).comp s :=
    RingHom.ext fun r => TrivSqZeroExt.ext rfl (he r)
  apply Y.tangentVector_map_injective Q
  dsimp only [tangentVector]
  rw [← hs, ← Category.assoc, ← Category.assoc, ← sp_comp, ← sp_comp, hu]

/-- The formal velocities define a linear map to the entire tangent space at
any identification of the generic point. Linearity is tested before completion. -/
def jetTangent (hQ : Q.val = sp ι ≫ P.val) : (J → ℚ_[p]) →ₗ[ℚ_[p]] Y.TangentSpace Q := by
  let V (x : J → ℚ_[p]) : Y.Vector Q := {
    map := C.genericJet x
    atPoint := (C.genericJet_reduce x).trans hQ.symm
    «over» := by
      rw [genericJet_over, ← Q.property, hQ, Category.assoc, P.property] }
  let u (x) := (Y.tangentEquiv Q).symm (V x)
  have hu (x) : C.genericJet x = (Y.tangentVector Q (u x)).map :=
    congrArg Vector.map ((Y.tangentEquiv Q).apply_symm_apply (V x)).symm
  have h := C.specializes_change Q hQ
  have hr (x) (r : C.Test) : (u x).val ((Y.X.presheaf.stalkSpecializes h).hom r) =
      ChartTangent.linear κ (C.taylor ((C.projection.stalkMap C.y).hom r)) x :=
    congrArg TrivSqZeroExt.snd (C.read_germ h (dualHom (u x)) (hu x) r).symm
  refine ⟨⟨u, fun x y => C.tangent_ext Q h (fun r => ?_)⟩,
    fun c x => C.tangent_ext Q h (fun r => ?_)⟩
  · rw [hr, map_add, ← hr, ← hr]
    rfl
  · rw [hr, map_smul, ← hr]
    rfl

lemma jetTangent_map (hQ : Q.val = sp ι ≫ P.val) (x : J → ℚ_[p]) :
    (Y.tangentVector Q (C.jetTangent Q hQ x)).map = C.genericJet x := by
  unfold jetTangent
  exact congrArg Vector.map ((Y.tangentEquiv Q).apply_symm_apply _)

lemma jetTangent_injective (hQ : Q.val = sp ι ≫ P.val) : Function.Injective (C.jetTangent Q hQ) := by
  intro x y he
  apply C.genericJet_injective
  rw [← C.jetTangent_map Q hQ, ← C.jetTangent_map Q hQ, he]

/-- Equal dimensions upgrade first-jet separation to a full linear comparison. -/
def jetEquiv (hQ : Q.val = sp ι ≫ P.val)
    (hd : Module.finrank ℚ_[p] (J → ℚ_[p]) = Module.finrank ℚ_[p] (Y.TangentSpace Q)) :
    (J → ℚ_[p]) ≃ₗ[ℚ_[p]] Y.TangentSpace Q :=
  LinearEquiv.ofBijective (C.jetTangent Q hQ) ⟨C.jetTangent_injective Q hQ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (C.jetTangent_injective Q hQ)⟩

end Generic

variable [DecidableEq J] (B : Module.Basis J D (Y.TangentSpace P))

section Coordinates
variable [Algebra D ℚ_[p]] [Algebra K ℚ_[p]] [IsScalarTower K D ℚ_[p]]
local notation "i₀" => IsScalarTower.toAlgHom K D ℚ_[p]
local notation "Q₀" => Y.change i₀ P

private def frame (hi : algebraMap D ℚ_[p] = ι) : (J → ℚ_[p]) ≃ₗ[ℚ_[p]] (J → ℚ_[p]) :=
  let e := Y.tangentCoordinates P B ℚ_[p]
  e.trans (C.jetEquiv Q₀ (by rw [← hi]; rfl) e.finrank_eq).symm

omit [DecidableEq J] in
private lemma frame_jet (hi : algebraMap D ℚ_[p] = ι) (x : J → ℚ_[p]) :
    C.genericJet (C.frame B hi x) = (Y.tangentVector Q₀ (Y.tangentCoordinates P B ℚ_[p] x)).map := by
  have hQ : (Q₀).val = sp ι ≫ P.val := by rw [← hi]; rfl
  let e := C.jetEquiv Q₀ hQ (Y.tangentCoordinates P B ℚ_[p]).finrank_eq
  rw [← C.jetTangent_map Q₀ hQ]
  exact congrArg (fun u => (Y.tangentVector Q₀ u).map) (e.apply_symm_apply _)

private lemma frame_single (hi : algebraMap D ℚ_[p] = ι) (j : J) :
    C.genericJet (C.frame B hi (Pi.single j 1)) = (Y.tangentVector P (B j)).extendMap ι := by
  let A := Algebra.TensorProduct.basis ℚ_[p] B
  have hA : A.equivFun (A j) = Pi.single j 1 := by
    funext k
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm (a := j)]
  have he : Y.tangentCoordinates P B ℚ_[p] (Pi.single j 1) =
      Y.tangentBaseChange P ℚ_[p] (A j) := by
    rw [← hA]
    exact congrArg (Y.tangentBaseChange P ℚ_[p]) (A.equivFun.symm_apply_apply _)
  rw [frame_jet, he, show A j = _ from Algebra.TensorProduct.basis_apply B j,
    tangentBaseChange_tmul, hi]
  rfl

private lemma frame_action (hi : algebraMap D ℚ_[p] = ι) (a : Y.returnSubmonoid P)
    (x : J → ℚ_[p]) :
    (jacobian (C.series a)).map κ *ᵥ C.frame B hi x =
      C.frame B hi ((Y.tangentMatrix P B a).map ι *ᵥ x) := by
  apply C.genericJet_injective
  rw [genericJet_action, frame_jet, frame_jet]
  have h := Y.tangentCoordinates_action P B ℚ_[p] a x
  rw [SemisimpleFamily.extend_apply, hi] at h
  rw [h, tangentVector_action]
  rfl

end Coordinates

/-- The columns are the formal coordinate readings of the global basis.
The comparison is over the given embedding, with no global `D`-algebra
instance on the local field. -/
def comparison : Matrix J J ℚ_[p] := by
  letI := ι.toAlgebra
  letI := (ι.comp (algebraMap K D)).toAlgebra
  haveI : IsScalarTower K D ℚ_[p] := IsScalarTower.of_algebraMap_eq' rfl
  exact LinearMap.toMatrix' (C.frame B rfl).toLinearMap

theorem comparison_isUnit : IsUnit (C.comparison B) := by
  let := ι.toAlgebra
  let := (ι.comp (algebraMap K D)).toAlgebra
  have : IsScalarTower K D ℚ_[p] := IsScalarTower.of_algebraMap_eq' rfl
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  change LinearMap.toMatrix' (C.frame B rfl).toLinearMap *ᵥ x =
    LinearMap.toMatrix' (C.frame B rfl).toLinearMap *ᵥ y at h
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  exact (C.frame B rfl).injective h

theorem comparison_col (j : J) :
    C.genericJet ((C.comparison B).col j) = (Y.tangentVector P (B j)).extendMap ι := by
  let := ι.toAlgebra
  let := (ι.comp (algebraMap K D)).toAlgebra
  have : IsScalarTower K D ℚ_[p] := IsScalarTower.of_algebraMap_eq' rfl
  exact C.frame_single B rfl j

theorem comparison_intertwines (a : Y.returnSubmonoid P) :
    (jacobian (C.series a)).map κ * C.comparison B =
      C.comparison B * (Y.tangentMatrix P B a).map ι := by
  let := ι.toAlgebra
  let := (ι.comp (algebraMap K D)).toAlgebra
  have : IsScalarTower K D ℚ_[p] := IsScalarTower.of_algebraMap_eq' rfl
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, comparison,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact C.frame_action B rfl a x

#print axioms jetTangent_injective
#print axioms comparison_isUnit
#print axioms comparison_col
#print axioms comparison_intertwines
end TorsionFields.Geometry.Model.SplitChart
