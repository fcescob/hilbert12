import Research.Geometry.TowerFilter

/-! Simultaneous convergence on the inverse points of one prime eliminates
additive characters and forces multiplicative characters to be Hecke weights. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 NumberField Filter ConductorPower Multiplicative
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [IsGalois ℚ D] {S : Submonoid (Id K)} {p : ℕ} [Fact p.Prime] {m : Modulus K}
  (Y : Model K) [AlgebraicGeometry.IsProper Y.π] {P : Y.Pt ℂ} {v : Place K}
  (ho : Y.FiniteOrbit P) (hu : Y.UnramifiedTower P v m) (hs : m.realPlaces = Finset.univ)
  (hc : ContainsRay S m)
  (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p) (hj : Function.Injective j)

include ho hu hs hc hm hp hj

theorem weightLaw_of_tendsto (χ : S →* Dˣ)
    (ht : Tendsto (fun a => ι (χ a).val) (Y.towerFilter P v S) (𝓝 1)) :
    ∃ (b : ℕ) (n : Emb K → ℤ), 0 < b ∧ ((IdealCharacter.ofSubmonoid χ).restrictAway m).WeightLaw j b n := by
  let θ := IdealCharacter.ofSubmonoid χ
  have hθ : θ.Covers m := hc
  apply RankTest.weightLaw_of_raySmall ι j hm hp hj θ hθ
  intro ε hε
  let l := Y.towerFilter P v S
  have hz : Tendsto (fun x : S × S => ι (χ x.1).val / ι (χ x.2).val) (l ×ˢ l) (𝓝 1) := by
    simpa only [div_one] using! (ht.comp tendsto_fst).div (ht.comp tendsto_snd) one_ne_zero
  have he := Metric.tendsto_nhds.mp hz ε hε
  obtain ⟨n,hn,hsn,hr⟩ := Y.tower_raySmall ho hu hs hc
    (W := fun a b => dist (ι (χ a).val / ι (χ b).val) 1 < ε) he
  refine ⟨n,hn,hsn,fun x hx => ?_⟩
  obtain ⟨a,b,hab,he'⟩ := hr x hx
  rw [hθ.onRay_apply x a.property b.property hab,IdealCharacter.ofSubmonoid_apply _ _ a.property,
    IdealCharacter.ofSubmonoid_apply _ _ b.property,Units.val_div_eq_div_val,map_div₀]
  rwa [dist_eq_norm_sub] at he'

/-- The nonsemisimple alternative would produce a nonzero additive return
character, impossible by restriction to the ray and raising each ideal to a
ray-class power. -/
theorem additive_zero_of_tendsto (a : S →* Multiplicative D)
    (ht : Tendsto (fun z => ι (a z).toAdd) (Y.towerFilter P v S) (𝓝 0))
    (x : S) (hx : x.val.val ∈ PrimeTo m) : (a x).toAdd = 0 := by
  obtain ⟨f,hf⟩ := hc.exists_hom a
  have he : f = 1 := by
    apply RankTest.additive_eq_one_of_raySmall ι j hm hp hj
    intro ε hε
    let l := Y.towerFilter P v S
    have hz : Tendsto (fun z : S × S => ι (a z.1).toAdd - ι (a z.2).toAdd) (l ×ˢ l) (𝓝 0) := by
      simpa only [sub_zero] using! (ht.comp tendsto_fst).sub (ht.comp tendsto_snd)
    obtain ⟨n,hn,hsn,hr⟩ := Y.tower_raySmall ho hu hs hc
      (W := fun b c => dist (ι (a b).toAdd - ι (a c).toAdd) 0 < ε) (Metric.tendsto_nhds.mp hz ε hε)
    refine ⟨n,hn,hsn,fun z hz => ?_⟩
    obtain ⟨b,c,hbc,h⟩ := hr z hz
    rw [hf z b c hbc,toAdd_div,map_sub]
    rwa [dist_zero_right] at h
  let A : PrimeTo m := ⟨_,hx⟩
  let N := Nat.card (Hilbert12.RayClass m)
  have hN : 0 < N := Nat.card_pos
  have hA : idealClass m (A^N) = idealClass m 1 := by rw [map_pow,map_one]; exact pow_card_eq_one'
  obtain ⟨z,hz,hz'⟩ := (DivisionPoints.RayGroup.idealClass_eq_iff _ _).mp hA
  let y : principalRayUnits m := ⟨Units.mk0 z (DivisionPoints.RayGroup.rayCongruentOne_ne_zero hz),hz⟩
  have hxy : PrincipalRatio (x^N).val (1 : S).val y.val := by
    rw [principalRatio_iff,SubmonoidClass.coe_pow,SubmonoidClass.coe_pow]
    rw [SubmonoidClass.coe_pow] at hz'
    exact hz'
  have h := hf y (x^N) 1 hxy
  rw [he,MonoidHom.one_apply,map_one,div_one,map_pow] at h
  have hh := congrArg toAdd h.symm
  rw [toAdd_pow,nsmul_eq_mul,toAdd_one] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hN.ne')

#print axioms weightLaw_of_tendsto
#print axioms additive_zero_of_tendsto
end TorsionFields.Geometry.Model
