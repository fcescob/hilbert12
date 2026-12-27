import Research.Geometry.SignedRayFilter
import Research.Geometry.RankRelativeRay

/-! Remove the torsion ambiguity of a powered weight law on a sufficiently
deep ray. The level is permitted to deepen only at the given bad primes. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter ConductorPower IsUltrametricDist
open RayClass (integralUnitToFieldUnit toPrincipalIdeal_eq_one_iff_mem_integralUnits)
open scoped Classical Topology

variable {K D E F : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  [IsGalois ℚ D] [Field E] [NumberField E] [NormedField F] [CharZero F]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
  {m : Modulus K}

omit [CharZero F] [NormedAlgebra ℚ_[p] F] in
private lemma close_div {a b : F} {ε : ℝ} (ha : ‖a - 1‖ < ε) (hb : ‖b - 1‖ < ε)
    (hε : ε ≤ 1) : ‖a / b - 1‖ < ε := by
  have hn : ‖b‖ = 1 := by
    have hl := hb.trans_le hε
    rw [sub_eq_add_neg, ← norm_one (α := F), ← norm_neg (1 : F)] at hl
    exact (norm_eq_of_add_norm_lt_max (hl.trans_le (le_max_right _ _))).trans
      ((norm_neg _).trans norm_one)
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  rw [div_sub_one hb',norm_div,hn,div_one,← sub_sub_sub_cancel_right a b 1,sub_eq_add_neg _ (b-1)]
  exact (norm_add_le_max _ _).trans_lt (max_lt ha (by rw [norm_neg]; exact hb))

omit [NumberField E] [CharZero F] [NormedAlgebra ℚ_[p] F] in
private theorem ratio_raySmall (ρ : E →+* F) (χ : rayMonoid m →* Eˣ)
    (hs : m.realPlaces = Finset.univ)
    (ht : Tendsto (fun a => ρ (χ a).val) (signedRayFilter m) (𝓝 1))
    (φ : principalRayUnits m →* Eˣ)
    (hφ : ∀ (x : principalRayUnits m) (a b : rayMonoid m),
      PrincipalRatio a.val b.val x.val → φ x = χ a / χ b) :
    ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖ρ (φ x).val - 1‖ < ε) := by
  intro ε hε
  obtain ⟨l,hl,hr⟩ := eventually_signedRayFilter.mp
    (Metric.tendsto_nhds.mp ht _ (lt_min hε zero_lt_one))
  refine ⟨l,hl.2,by rw [hs]; exact Finset.subset_univ _,fun x hx => ?_⟩
  obtain ⟨a,b,hab,ha,hb⟩ := exists_principalRatio_of_ray (m := l) (α := x.val) hx
  let A : rayMonoid m := ⟨_,hl.subset (containsRay_rayMonoid l a ha)⟩
  let B : rayMonoid m := ⟨_,hl.subset (containsRay_rayMonoid l b hb)⟩
  rw [hφ x A B hab,Units.val_div_eq_div_val,map_div₀]
  have ha' := hr A (containsRay_rayMonoid l a ha)
  have hb' := hr B (containsRay_rayMonoid l b hb)
  rw [dist_eq_norm_sub] at ha' hb'
  exact (close_div ha' hb' (min_le_right _ _)).trans_le (min_le_left _ _)

variable (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p)
  (e : Emb D) (he : ∀ i, e.comp (j i) = i) (hs : m.realPlaces = Finset.univ)

include hm hp he hs ι in
/-- The torsion-free ball and the relation on all global units are both
necessary: the latter strictly on its own gives only a powered identity. -/
theorem kernel_eq_of_close (ρ : E →+* F) (χ : rayMonoid m →* Eˣ)
    (ht : Tendsto (fun a => ρ (χ a).val) (signedRayFilter m) (𝓝 1))
    (hc : ∀ a, ‖ρ (χ a).val - 1‖ < (p : ℝ)⁻¹)
    (a b : rayMonoid m) (hker : KernelRatio (allRows K) a.val b.val) : χ a = χ b := by
  have hj : Function.Injective j := Function.LeftInverse.injective (g := fun r => e.comp r) he
  have hp' : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by exact_mod_cast
    (Fact.out : p.Prime).one_lt)).le
  obtain ⟨φ,hφ⟩ := (containsRay_rayMonoid m).exists_hom χ
  have hb (x : principalRayUnits m) : ‖ρ (φ x).val - 1‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨r,s,hr⟩ := (containsRay_rayMonoid m).pair x
    rw [hφ x r s hr,Units.val_div_eq_div_val,map_div₀]
    exact (close_div (hc r) (hc s) hp').le
  obtain ⟨r,w,hr,hw⟩ := relative_ray_monomial ι j hm hp hj ρ φ
    (ratio_raySmall ρ χ hs ht φ hφ) hb
  let N := principalRayExponent m
  have hN := principalRayExponent_pos m
  have hpow (x y : rayMonoid m) (α : Kˣ) (hα : PrincipalRatio x.val y.val α) :
      (ρ (χ x).val / ρ (χ y).val) ^ (N*r) =
        algebraMap ℚ_[p] F (ι (principalWeight j w (α ^ N)).val) := by
    let z : principalRayUnits m := ⟨α^N,hα.ray_pow (primeTo_of_mem_rayMonoid x.property)
      (primeTo_of_mem_rayMonoid y.property)⟩
    have hz := hw z
    rw [hφ z (x^N) (y^N) (hα.pow N),map_pow,map_pow,← div_pow,Units.val_pow_eq_pow_val,
      map_pow,Units.val_div_eq_div_val,map_div₀,← pow_mul] at hz
    exact hz
  have hL : w ∈ rowLattice (allRows K) := by
    rw [mem_rowLattice_allRows_iff_isOfFinOrder]
    intro u
    let t := integralUnitToFieldUnit u
    have hα : PrincipalRatio 1 1 t := by
      rw [PrincipalRatio,div_self',map_one]
      exact ((toPrincipalIdeal_eq_one_iff_mem_integralUnits _).mpr ⟨u,rfl⟩).symm
    have h := hpow 1 1 t hα
    rw [map_one,Units.val_one,map_one,div_one,one_pow] at h
    have heq : principalWeight j w (t ^ N) = 1 := by
      apply Units.ext
      apply ι.injective
      apply (algebraMap ℚ_[p] F).injective
      rw [← h,Units.val_one,map_one,map_one]
    have h' := congrArg (Units.map e.toMonoidHom) heq
    rw [principalWeight_map e j he,map_one,map_pow] at h'
    have hv := congrArg Units.val h'
    rw [Units.val_pow_eq_pow_val,principalWeight_val,Units.val_one] at hv
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N,hN,hv⟩
  obtain ⟨α,hα,hker⟩ := hker
  rw [IdeleGroup.fractionalIdeal_principalIdele] at hα
  have h1 : principalWeight j w α = 1 := by
    apply Units.map_injective (f := e.toMonoidHom) e.injective
    rw [principalWeight_map e j he,map_one]
    exact hker w hL
  have h := hpow a b α hα
  rw [map_pow,h1,one_pow,Units.val_one,map_one,map_one] at h
  apply Units.ext
  apply ρ.injective
  exact (div_eq_one_iff_eq (by exact (map_ne_zero_iff ρ ρ.injective).mpr (χ b).ne_zero)).mp
    (eq_one_of_pow_eq_one_of_close hp (close_div (hc a) (hc b) hp').le (Nat.mul_pos hN hr).ne' h)

#print axioms kernel_eq_of_close
end TorsionFields.Geometry.RankTest
