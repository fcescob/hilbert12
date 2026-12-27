import Research.Geometry.RankRayContinuity
import Research.Geometry.TowerControl
import Research.Geometry.SplitValuations

/-! From continuity along finite portions of one inverse tower to algebraic
Hecke weights on all return ideals away from its exceptional primes. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField Filter ConductorPower Multiplicative
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {p : ℕ} [Fact p.Prime] {m : Modulus K}
  (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p) (hj : Function.Injective j)

namespace RankTest

variable [IsGalois ℚ D]
include hm hp hj in
/-- The extra primes at which the ray must be deep need not have bounded
conductors. Only their support is kept fixed. -/
theorem weightLaw_of_raySmall (θ : IdealCharacter K D) (hθ : θ.Covers m)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ι (hθ.onRay x).val-1‖ < ε)) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ (θ.restrictAway m).WeightLaw j b n := by
  let f := (Units.map ι.toMonoidHom).comp hθ.onRay
  have ht := tendsto_of_raySmall ι j hm hj f h
  have ht' : Tendsto (fun x => ((f ^ (p-1)) x).val) (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 1) := by
    simpa only [MonoidHom.pow_apply,Units.val_pow_eq_pow_val] using ht
  obtain ⟨r,hr,G,hG,he⟩ := extend_qp_character hp _ _ ht'
  apply weightLaw_of_ray_character ι j hm hp hj θ (Nat.mul_pos (Nat.sub_pos_of_lt (by omega : 1 < p)) hr) G hG
  intro a c ha hc α hα
  rw [he,MonoidHom.pow_apply,← pow_mul]
  rw [θ.pow (hθ a ha),θ.pow (hθ c hc),← div_pow,Units.val_pow_eq_pow_val,map_pow,
    Units.val_pow_eq_pow_val]
  exact congrArg (fun z : Dˣ => ι z.val ^ ((p-1)*r)) (hθ.onRay_apply α (hθ a ha) (hθ c hc) hα).symm

include hm hp hj in
theorem additive_eq_one_of_raySmall (f : principalRayUnits m →* Multiplicative D)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ι (f x).toAdd‖ < ε)) : f = 1 := by
  let g : principalRayUnits m →* Multiplicative ℚ_[p] := ι.toAddMonoidHom.toMultiplicative.comp f
  have ht := tendsto_add_of_raySmall ι j hm hj g h
  obtain ⟨G,hG,he⟩ := extend_add_character hp _ _ ht
  have h1 := ray_add_character_eq_one ι j hm hp hj G hG (fun α => by rw [he]; exact ⟨_,rfl⟩)
  apply MonoidHom.ext
  intro x
  apply toAdd.injective
  apply ι.injective
  change (g x).toAdd = ι 0
  rw [← he,h1,map_zero]; rfl

end RankTest

variable [IsGalois ℚ D] [Algebra K ℂ] (Y : Model K) [AlgebraicGeometry.IsProper Y.π]
  {P : Y.Pt ℂ} {v : Place K}

namespace Model

include hm hp hj in
theorem weightLaw_of_tower (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m)
    (hs : m.realPlaces = Finset.univ) (θ : IdealCharacter K D) (hθ : θ.Covers m)
    (htest : ∀ ε : ℝ, 0 < ε → ∃ t : Finset (Y.Pt ℂ), ↑t ⊆ Y.tower P v ∧ ∀ a b : PrimeTo m,
      idealClass m a = 1 → idealClass m b = 1 →
      (∀ Q ∈ t, Y.act (awayId a) Q = Y.act (awayId b) Q) →
      ‖ι (θ.value (awayId a) / θ.value (awayId b)).val - 1‖ < ε) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ (θ.restrictAway m).WeightLaw j b n := by
  apply RankTest.weightLaw_of_raySmall ι j hm hp hj θ hθ
  intro ε hε
  exact Y.raySmall_of_finite_tower ho hu hs hθ {z | ‖ι z.val - 1‖ < ε} (htest ε hε)

end Model

#print axioms RankTest.weightLaw_of_raySmall
#print axioms RankTest.additive_eq_one_of_raySmall
#print axioms Model.weightLaw_of_tower
end TorsionFields.Geometry
