-- Adapted for Lean 4.35.0-rc2 from AxiomMath/erh-totally-real c578e9b.
import Lib.Shimura.Uniformisation.LieExponential

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New

namespace New

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] {V W : Type} [FinComplexSpace V]
  [FinComplexSpace W]

/-- A continuous complex linear isomorphism, as a continuous real linear isomorphism. -/
def complexToRealEquiv (T : V ≃L[ℂ] W) : V ≃L[ℝ] W :=
  { T.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := T.continuous
    continuous_invFun := T.symm.continuous }

/-- Transport of a uniformisation along a continuous complex linear isomorphism of the
uniformising spaces: the lattice is the preimage of the lattice. -/
def Uniformisation.ofLinearEquiv (u : Uniformisation A W) (T : V ≃L[ℂ] W) :
    Uniformisation A V where
  expMap := u.expMap.comp (T : V →L[ℂ] W).toLinearMap.toAddMonoidHom
  lattice := ZLattice.comap ℝ u.lattice (complexToRealEquiv T).toLinearMap
  isFullRankLattice := { toDiscreteTopology := inferInstance, toIsZLattice := inferInstance }
  surjective := u.surjective.comp T.surjective
  eq_zero_iff z := by
    change T z ∈ u.lattice ↔ u.expMap (T z) = 0
    exact u.eq_zero_iff (T z)
  immersive z := by
    refine ⟨(u.holomorphicAt (T z)).comp ((T : V →L[ℂ] W).analyticAt z), fun v hv ↦ ?_⟩
    have h := (isJet_comp_iff (φ := atGeneric u.expMap) (v := v)
      (T : V →L[ℂ] W).hasFDerivAt (u.holomorphicAt (T z))).1 hv
    exact T.injective (((u.immersive (T z)).2 (T v) h).trans (map_zero T).symm)
  universal γ hγ := by
    obtain ⟨F, hF⟩ := u.universal γ hγ
    exact ⟨(T.symm : W →L[ℂ] V).comp F, fun z ↦ by simpa using hF z⟩

@[simp]
lemma Uniformisation.mem_lattice_ofLinearEquiv (u : Uniformisation A W) (T : V ≃L[ℂ] W) (z : V) :
    z ∈ (u.ofLinearEquiv T).lattice ↔ T z ∈ u.lattice := Iff.rfl

end New
