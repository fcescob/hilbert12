import Lib.Shimura.IntegralModel.PELDataExistence
import Lib.Shimura.Uniformisation.BallModel
import New.Derivatives.Vacuum.ComplexThetaAbelianScheme
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-! Adapted from AxiomMath/erh-totally-real, `RealLatticeAbelianVariety.lean`.
Here the identity reflection identifies the real period space with the CM
coordinates directly. There is no Weil datum, splitting character or choice
of a self-dual finite idèle. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField Matrix ComplexOrder
open New New.Variety New.ThetaTori New.ThetaTori.ThetaTorus New.ThetaTori.PeriodMap
open scoped Classical

set_option maxHeartbeats 1600000

variable {E : Type} [Field E] [CMBase E]

private lemma identityReflection {n : Type} [Fintype n] [DecidableEq n] [Unique n] :
    IsReflection (1 : Matrix n n ℂ) := by
  refine ⟨fun _ => 2,fun _ => 1,by simp [dotProduct],?_⟩
  ext i j
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : j = default := Subsingleton.elim _ _
  simp [vecMulVec_apply]
  norm_num

private lemma identityFrame {n : Type} [Fintype n] [DecidableEq n] :
    IsSignedFrame (E := E) (1 : GL n (𝔸f E)) (1 : Matrix n n ℂ) := by
  refine ⟨1,⟨1,by simp⟩,fun w => ?_⟩
  have he : ((1 : Matrix n n E).map (Φ w) * if w = v₀ then (1 : Matrix n n ℂ) else 1) = 1 := by
    simp
  rw [he]
  exact Matrix.PosDef.one

private lemma identityTorus (D : PEL E) [Unique D.Index] :
    Nonempty (ThetaTorus D (1 : GL D.Index (𝔸f E)) (1 : Matrix D.Index D.Index ℂ)
      (BallFibre E D.Index)) := by
  let o : ModuliPoint E D.Index 0 := {
    frame := 1, reflection := 1, markedPoint := Fin.elim0
    isSignedFrame := identityFrame, isReflection := identityReflection }
  obtain ⟨f,hf⟩ := exists_isBallFamily (D := D) o
  have h₁ : f.frame = 1 := congrArg ModuliPoint.frame hf.ballPoint_zero
  have h₂ : f.reflection 0 = 1 := congrArg ModuliPoint.reflection hf.ballPoint_zero
  rw [← h₁,← h₂]
  exact ⟨f.torus 0⟩

private lemma integralFrame {n : Type} [Fintype n] [DecidableEq n] (y : n → E) :
    frameTorsionClass (1 : GL n (𝔸f E)) y = 0 ↔ ∀ i, IsIntegral ℤ (y i) := by
  rw [frameTorsionClass_apply,torsionClass_eq_zero]
  simp [frameCoords]

/-- At the identity reflection the period map itself is complex-linear. -/
private lemma rankOneCoordinates (D : PEL E) [Unique D.Index]
    (x : ThetaTorus D (1 : GL D.Index (𝔸f E)) (1 : Matrix D.Index D.Index ℂ) (BallFibre E D.Index)) :
    ∃ T : (InfinitePlace E × Unit → ℂ) ≃L[ℂ] BallFibre E D.Index,
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        T (fun q => Φ q.1 (d : E) * z q) = x.intAction d (T z)) ∧
      ∀ a : E, T (fun q => Φ q.1 a) = x.realEquiv (toRealVectors fun _ => a) := by
  have hi (w : RealVectors E D.Index) : x.realEquiv (Complex.I • w) = Complex.I • x.realEquiv w := by
    simpa using x.isPeriodMap w
  let R : (InfinitePlace E × Unit → ℂ) ≃ₗ[ℝ] RealVectors E D.Index := {
    toFun := fun v _ w => v (w,())
    invFun := fun v w => v default w.1
    left_inv := fun _ => rfl
    right_inv := fun v => funext fun i => congrArg v (Subsingleton.elim default i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let U := R.trans x.realEquiv.toLinearEquiv
  have hU (z) : U (Complex.I • z) = Complex.I • U z := hi (R z)
  let T : (InfinitePlace E × Unit → ℂ) ≃L[ℂ] BallFibre E D.Index :=
    LinearEquiv.toContinuousLinearEquiv {
      toFun := U, invFun := U.symm, left_inv := U.left_inv, right_inv := U.right_inv
      map_add' := U.map_add
      map_smul' := fun c z => by
        rw [smul_eq_re_smul_add_im_smul c z,map_add,map_smul,map_smul,hU,
          RingHom.id_apply,smul_eq_re_smul_add_im_smul c (U z)] }
  refine ⟨T,fun d z => ?_,fun _ => rfl⟩
  change x.realEquiv (cmEmbedding d.val • R z) = x.intAction d (x.realEquiv (R z))
  simp [PeriodMap.intAction]

/-- An abelian variety with the exact lattice of integers and the chosen type,
for a CM field with a trace-one element satisfying the stable ramification condition. -/
theorem exists_rank_one_model (E : Type) [Field E] [CMBase E] [StablyUnramified E]
    (β : 𝓞 E) (hβ : star β = 1 - β) :
    ∃ (A : Over (Spec (.of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (κ : Type) (_ : Finite κ) (N : LineBundle A.left κ)
      (u : Uniformisation A (InfinitePlace E × Unit → ℂ)),
      N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom ∧
      (∀ (d : 𝓞 E) z, u.expMap (fun q => Φ q.1 (d : E) * z q) = d • u.expMap z) ∧
      ∀ z, z ∈ u.lattice ↔ ∃ a : 𝓞 E, z = fun q => Φ q.1 (a : E) := by
  obtain ⟨m,_,h⟩ := exists_pel_of_traceOne 1 β hβ ∅
  obtain ⟨D,hD,_⟩ := h (m : 𝓞 E) (Nat.cast_ne_zero.mpr m.ne_zero) dvd_rfl
  have : Unique D.Index := (hD ▸ (inferInstance : Unique (Fin 1)) : Unique (Fin D.rank))
  obtain ⟨x⟩ := identityTorus D
  obtain ⟨A,hA,hO,N,u,hN,hpar,hd,hL,_,ha⟩ := x.exists_abelianVariety
  obtain ⟨T,ht,he⟩ := rankOneCoordinates D x
  refine ⟨A,hA,hO,D.dualTorsion,inferInstance,N,u.ofLinearEquiv T,hN,hpar,?_,
    fun d z => (congrArg u.expMap (ht d z)).trans (ha d (T z)),fun z => ?_⟩
  · rwa [show abelianDim E D.Index = Fintype.card (InfinitePlace E) by simp [abelianDim]] at hd
  rw [Uniformisation.mem_lattice_ofLinearEquiv,hL,mem_classLattice]
  constructor
  · rintro ⟨a,ha,hza⟩
    have hi := (integralFrame a).mp (AddSubgroup.mem_bot.mp ha) default
    have hc : (fun _ : D.Index => a default) = a := funext fun i => congrArg a (Subsingleton.elim _ _)
    refine ⟨⟨_,hi⟩,T.injective ?_⟩
    rw [← hza,he]
    exact congrArg (fun y => x.realEquiv (toRealVectors y)) hc.symm
  · rintro ⟨a,rfl⟩
    exact ⟨fun _ => a.val,AddSubgroup.mem_bot.mpr ((integralFrame _).mpr fun _ => a.isIntegral_coe),
      (he a.val).symm⟩

#print axioms exists_rank_one_model
end TorsionFields.Geometry.CMModel
