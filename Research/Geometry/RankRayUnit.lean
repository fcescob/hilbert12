import Research.Geometry.RankExtension
import Research.Geometry.CharacterLift

/-! Extending field-valued characters continuous for the topology induced by
principal units. No integrality assumption on the character is needed. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open PadicInt Multiplicative Filter Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {A : Type*} [CommGroup A]

private lemma tendsto_principal_pow (hp : 2 < p) (u : U p) :
    Tendsto (fun n : ℕ => u ^ (p ^ n)) atTop (𝓝 1) := by
  have h : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_def, coe_natCast]
    exact Padic.norm_p_lt_one
  let y := ((principalEquiv hp).symm u).toAdd
  have ht : Tendsto (fun n : ℕ => (p ^ n) • y) atTop (𝓝 0) := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const y
  have he : Continuous (fun z : ℤ_[p] => principalEquiv hp (ofAdd z)) :=
    (principalEquiv hp).continuous_toFun.comp continuous_ofAdd
  simpa only [Function.comp_def, y, ofAdd_nsmul, ofAdd_toAdd, map_pow,
    ContinuousMulEquiv.apply_symm_apply, ofAdd_zero, map_one] using (he.tendsto 0).comp ht

/-- The `p^n`-powers converge to one in the induced topology. Their character
values therefore eventually have residue one, and Frobenius fixes the residue. -/
theorem lift_qp_character_comap (hp : 2 < p) (d : A →* (ι → U p)) (f : A →* ℚ_[p]ˣ)
    (hc : Tendsto (fun x => (f x).val) (comap d (𝓝 1)) (𝓝 1)) :
    ∃ ψ : A →* U p, Tendsto ψ (comap d (𝓝 1)) (𝓝 1) ∧
      ∀ x, ((ψ x).val.val : ℚ_[p]) = (f x).val := by
  have hsmall (x : A) : ∃ n : ℕ, ‖(f x).val ^ (p ^ n) - 1‖ < 1 := by
    have hd : Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (comap d (𝓝 1)) := by
      apply tendsto_comap_iff.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      simpa only [Function.comp_apply, map_pow, Pi.pow_apply, Pi.one_apply] using
        tendsto_principal_pow hp (d x i)
    simpa only [Function.comp_apply, map_pow, Units.val_pow_eq_pow_val, dist_eq_norm_sub] using
      (Metric.tendsto_nhds.mp (hc.comp hd) 1 one_pos).exists
  have hint (x : A) : ‖(f x).val‖ ≤ 1 := by
    obtain ⟨n, hn⟩ := hsmall x
    have h := Padic.nonarchimedean ((f x).val ^ (p ^ n) - 1) 1
    rw [sub_add_cancel, norm_pow, norm_one, max_eq_right hn.le] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp h
  let g : A →* ℤ_[p] := ((Units.coeHom _).comp f).codRestrict (subring p) hint
  have hu (x : A) : g.toHomUnits x ∈ U p := by
    obtain ⟨n, hn⟩ := hsmall x
    have h : g.toHomUnits x ^ (p ^ n) ∈ U p := by
      rw [mem_U_iff, ← norm_lt_one_iff_dvd, Units.val_pow_eq_pow_val, PadicInt.norm_def,
        coe_sub, coe_pow, coe_one]
      exact hn
    change toZMod (g.toHomUnits x ^ (p ^ n)).val = 1 at h
    rwa [Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_pow] at h
  have he : IsEmbedding (fun u : U p => (u.val.val : ℚ_[p])) :=
    ((isOpenEmbedding_coe.continuous.comp U.continuous_val).isClosedEmbedding
      (fun _ _ h => Subtype.ext (Units.ext (PadicInt.ext h)))).isEmbedding
  exact ⟨g.toHomUnits.codRestrict (U p) hu, he.tendsto_nhds_iff.mpr hc, fun _ => rfl⟩

/-- A fixed positive power of a relatively continuous field-unit character
extends continuously to the whole finite product of principal units. -/
theorem extend_qp_character [Finite ι] (hp : 2 < p) (d : A →* (ι → U p)) (f : A →* ℚ_[p]ˣ)
    (hc : Tendsto (fun x => (f x).val) (comap d (𝓝 1)) (𝓝 1)) :
    ∃ r : ℕ, 0 < r ∧ ∃ G : (ι → U p) →* ℚ_[p]ˣ, Continuous G ∧ ∀ x, G (d x) = f x ^ r := by
  obtain ⟨ψ, hψ, hval⟩ := lift_qp_character_comap hp d f hc
  obtain ⟨r, hr, g, hg, he⟩ := extend_unit_character hp d ψ hψ
  let incl := (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp (U p).subtype
  have hi : Continuous incl := (Units.continuous_map (f := PadicInt.Coe.ringHom.toMonoidHom)
    isOpenEmbedding_coe.continuous).comp continuous_subtype_val
  refine ⟨r, hr, incl.comp g, hi.comp hg, fun x => ?_⟩
  rw [MonoidHom.comp_apply, he, map_pow]
  exact congrArg (· ^ r) (Units.ext (hval x) : incl (ψ x) = f x)

#print axioms lift_qp_character_comap
#print axioms extend_qp_character
end TorsionFields.Geometry.RankTest
