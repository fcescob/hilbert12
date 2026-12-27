import Research.Geometry.TowerWeightLawLocal
import Research.Geometry.TowerEigenbasisSplit

/-! Simultaneous weight laws on a common signed level. The same choice of
split prime also supplies convergence of all the unrestricted characters. -/
noncomputable section
namespace TorsionFields.Geometry.Model.GenericEtaleOn
open Hilbert12 NumberField Filter AlgebraicGeometry CategoryTheory
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] [IsGalois ℚ D] {Y : Model K} [IsProper Y.π] {Z : Y.Pt D}
  {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)] (he : Y.GenericEtaleOn U) (i : D →ₐ[K] ℂ)
  (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U)
  {J : Type} [Fintype J] [DecidableEq J] (B : Module.Basis J D (Y.TangentSpace Z))
  (χ : J → Y.returnSubmonoid Z →* Dˣ)
  (hχ : ∀ k, (Y.tangentVector Z (B k)).Eigen (IdealCharacter.ofSubmonoid (χ k)))
  (j : Emb K → K →ₐ[ℚ] D) (hj : Function.Injective j)

include he ho hU hχ hj

/-- The level and convergence prime are chosen before the eigenline. One
prescribed return can also be kept prime to the level. -/
theorem exists_split_weight_data (a : Y.returnSubmonoid Z) :
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 < p ∧
      ∃ (ι : D →+* ℚ_[p]) (v : Place K) (m : Modulus K),
        m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧ a.val.val ∈ PrimeTo m ∧
        Y.UnramifiedTower (Y.change i Z) v m ∧ ContainsRay (Y.returnSubmonoid Z) m ∧
        (∀ k, Tendsto (fun c => ι (χ k c).val)
          (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1)) ∧
        ∃ (b : J → ℕ) (n : J → Emb K → ℤ), ∀ k, 0 < b k ∧
          ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k) (n k) := by
  obtain ⟨p,hp,hodd,ι,v,m,hs,hm,ha,hu,hc,ht⟩ := he.exists_split_tower_data i ho hU B a
  exact ⟨p,hp,hodd,ι,v,m,hs,hm,ha,hu,hc,
    weightLaw_of_tangentMatrix_tendsto B χ hχ i ho hu hs hc j hm hodd hj ht⟩

/-- A single restriction away from a modulus works for every eigencharacter. -/
theorem exists_weightLaw :
    ∃ (m : Modulus K) (b : J → ℕ) (n : J → Emb K → ℤ), ∀ k, 0 < b k ∧
      ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k) (n k) := by
  obtain ⟨_,_,_,_,_,m,_,_,_,_,_,_,hw⟩ := he.exists_split_weight_data i ho hU B χ hχ j hj 1
  exact ⟨m,hw⟩

#print axioms exists_split_weight_data
#print axioms exists_weightLaw
end TorsionFields.Geometry.Model.GenericEtaleOn
