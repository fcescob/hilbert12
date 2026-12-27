import Research.Geometry.RankGeneratorsPowers
import Research.Geometry.RankConjugates

/-! Passage to principal units at a split prime, both for a signed ray and for
continuous characters on a product of principal units. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField PadicInt Multiplicative

variable {p : ℕ} [Fact p.Prime]

private lemma unit_of_reduction_ne_zero {x : ℤ_[p]} (hx : toZMod x ≠ 0) : IsUnit x := by
  rwa [← IsLocalRing.notMem_maximalIdeal, ← ker_toZMod, RingHom.mem_ker]

/-- The denominator of a ray element has nonzero reduction for every embedding
into `ℚ_[p]`, since reduction of the integers factors through the modulus. -/
theorem exists_ray_principalUnit {K : Type} [Field K] [NumberField K]
    (ρ : K →+* ℚ_[p]) {m : Modulus K} (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)})
    {α : K} (hα : RayCongruentOne m α) :
    ∃ u : U p, ρ α = (u.val.val : ℚ_[p]) := by
  let e : 𝓞 K →+* ℤ_[p] := (ρ.comp (algebraMap (𝓞 K) K)).codRestrict (subring p) fun a => by
    have hi : IsIntegral ℤ_[p] (ρ (a : K)) := (a.isIntegral_coe.map ρ.toIntAlgHom).tower_top
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    change ‖ρ (a : K)‖ ≤ 1
    rw [← hz]
    exact z.property
  have hker : m.finite ≤ RingHom.ker (toZMod.comp e) := by
    refine hm.trans ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  let r := Ideal.Quotient.lift m.finite (toZMod.comp e) (fun _ ha => hker ha)
  obtain ⟨x, y, -, hy, h, hunit, hxy⟩ := hα.1
  have hy' : toZMod (e y) ≠ 0 := (hunit.map r).ne_zero
  have he : toZMod (e x) = toZMod (e y) := congrArg r (Ideal.Quotient.eq.mpr hxy)
  let ux := (unit_of_reduction_ne_zero (he ▸ hy' : toZMod (e x) ≠ 0)).unit
  let uy := (unit_of_reduction_ne_zero hy').unit
  let u := ux / uy
  have hu : u.val * e y = e x := congrArg Units.val (div_mul_cancel ux uy)
  have hp : u ∈ U p := by
    change toZMod u.val = 1
    apply mul_right_cancel₀ hy'
    rw [← map_mul, hu, he, one_mul]
  refine ⟨⟨u, hp⟩, ?_⟩
  rw [h, map_div₀, div_eq_iff ((map_ne_zero_iff ρ ρ.injective).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr hy))]
  exact (congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hu.symm).trans (coe_mul _ _)

/-- A compact subgroup of the multiplicative group of the field is integral. -/
private lemma character_norm_le_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →* ℚ_[p]ˣ) (hχ : Continuous χ) (x : G) : ‖(χ x).val‖ ≤ 1 := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Units.continuous_val.comp hχ).norm.continuousOn
  have h : ‖(χ (x * a)).val‖ ≤ ‖(χ a).val‖ := ha (Set.mem_univ _)
  rwa [map_mul, Units.val_mul, norm_mul, mul_le_iff_le_one_left
    (norm_pos_iff.mpr (χ a).ne_zero)] at h

private lemma principal_power_surjective (hp : 2 < p) :
    Function.Surjective (fun z : U p => z ^ (p - 1)) := by
  have hu : IsUnit ((p - 1 : ℕ) : ℤ_[p]) := by
    apply unit_of_reduction_ne_zero
    rw [map_natCast, Nat.cast_sub (show 1 ≤ p from by omega), ZMod.natCast_self p,
      Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)
  let e := principalEquiv hp
  intro x
  refine ⟨e (ofAdd (hu.unit⁻¹.val * (e.symm x).toAdd)), ?_⟩
  dsimp only
  have hmul : ((p - 1 : ℕ) : ℤ_[p]) * hu.unit⁻¹.val = 1 := hu.unit.mul_inv
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← mul_assoc, hmul, one_mul,
    ofAdd_toAdd, e.apply_symm_apply]

/-- Every continuous character of a finite product of principal units into the
field units already lands in principal units: the source is `(p-1)`-divisible. -/
theorem lift_qp_character {I : Type*} [Finite I] (hp : 2 < p)
    (χ : (I → U p) →* ℚ_[p]ˣ) (hχ : Continuous χ) :
    ∃ ψ : (I → U p) →* U p, Continuous ψ ∧ ∀ x, ((ψ x).val.val : ℚ_[p]) = (χ x).val := by
  let f : (I → U p) →* ℤ_[p] := ((Units.coeHom _).comp χ).codRestrict (subring p)
    (character_norm_le_one χ hχ)
  have hf : Continuous f := (Units.continuous_val.comp hχ).subtype_mk _
  have hu (x) : f.toHomUnits x ∈ U p := by
    choose y hy using fun i => principal_power_surjective hp (x i)
    have he : y ^ (p - 1) = x := funext hy
    change toZMod (f x) = 1
    rw [← he, map_pow, map_pow]
    exact ZMod.pow_card_sub_one_eq_one ((f.toHomUnits y).isUnit.map toZMod).ne_zero
  refine ⟨f.toHomUnits.codRestrict (U p) hu, ?_, fun _ => rfl⟩
  have hc : Continuous f.toHomUnits := Units.continuous_iff.mpr ⟨hf, hf.comp continuous_inv⟩
  exact hc.subtype_mk _

#print axioms exists_ray_principalUnit
#print axioms lift_qp_character
end TorsionFields.Geometry.RankTest
