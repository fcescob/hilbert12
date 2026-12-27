import Research.Geometry.MissingBase

/-! Uniform cost of imposing the principal and power relations on integral idèles. -/
noncomputable section
namespace TorsionFields.Geometry.Missing
open NumberField
open RayClass (integralUnitToFieldUnit toPrincipalIdeal_eq_one_iff_mem_integralUnits)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {t : ℕ}

private def unitIdele (K : Type) [Field K] [NumberField K] : (𝓞 K)ˣ →* U K :=
  ((IdeleGroup.principalIdele K).comp integralUnitToFieldUnit).codRestrict (U K) fun ε => by
    rw [U, ← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker, MonoidHom.comp_apply,
      IdeleGroup.fractionalIdeal_principalIdele, toPrincipalIdeal_eq_one_iff_mem_integralUnits]
    exact ⟨ε, rfl⟩

private lemma factor_loss (u : losses K t) :
    ∃ (a : Kˣ) (x : IdeleGroup K), u.val.val = IdeleGroup.principalIdele K a * x ^ t := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨x, rfl⟩, he⟩ := Subgroup.mem_sup.mp (Subgroup.mem_subgroupOf.mp u.property)
  exact ⟨a, x, he.symm⟩

/-- Matching the ideal classes of the power factors leaves a principal *unit*
and a power of an integral idèle. -/
private lemma same_class {u v : U K} {a b : Kˣ} {x y : IdeleGroup K}
    (hu : u.val = IdeleGroup.principalIdele K a * x ^ t)
    (hv : v.val = IdeleGroup.principalIdele K b * y ^ t)
    (he : IdeleGroup.fractionalIdeal x / IdeleGroup.fractionalIdeal y ∈
      (toPrincipalIdeal (𝓞 K) K).range) :
    ∃ (ε : (𝓞 K)ˣ) (w : U K), u / v = unitIdele K ε * w ^ t := by
  obtain ⟨c, hc⟩ := he
  let w : U K := ⟨x / y / IdeleGroup.principalIdele K c, by
    rw [U, ← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker, map_div, map_div,
      IdeleGroup.fractionalIdeal_principalIdele, hc, div_self']⟩
  let d := a / b * c ^ t
  have hd : (u / v).val = IdeleGroup.principalIdele K d * (w.val ^ t) := by
    change u.val / v.val = IdeleGroup.principalIdele K (a / b * c ^ t) *
      ((x / y / IdeleGroup.principalIdele K c) ^ t)
    rw [hu, hv, mul_div_mul_comm, map_mul, map_div, map_pow, div_pow, mul_assoc,
      mul_div_cancel, div_pow]
  have hd' : IdeleGroup.principalIdele K d ∈ U K := by
    have h := (U K).div_mem (u / v).property ((U K).pow_mem w.property t)
    rwa [hd, mul_div_cancel_right] at h
  rw [U, ← IdeleGroup.fractionalIdeal_ker, MonoidHom.mem_ker,
    IdeleGroup.fractionalIdeal_principalIdele, toPrincipalIdeal_eq_one_iff_mem_integralUnits] at hd'
  obtain ⟨ε, hε⟩ := hd'
  refine ⟨ε, w, Subtype.ext ?_⟩
  rw [← hε] at hd
  exact hd

/-- Class number times the unit power index bounds the lost image for any
target of exponent dividing `t`; continuity and primality are unnecessary. -/
theorem loss_bound_of_exponent (ht : 0 < t) {G : Type} [CommGroup G]
    (χ : U K →* G) (hg : ∀ z : G, z ^ t = 1) :
    Nat.card ((losses K t).map χ) ≤ Nat.card (ClassGroup (𝓞 K)) *
      Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) t).range) := by
  let P := (toPrincipalIdeal (𝓞 K) K).range
  let T := (powMonoidHom (α := (𝓞 K)ˣ) t).range
  have : Finite (FractionalIdealGroup K ⧸ P) :=
    Finite.of_equiv (ClassGroup (𝓞 K)) (ClassGroup.equiv K).toEquiv
  have : Finite ((𝓞 K)ˣ ⧸ T) := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro z
    obtain ⟨ε, rfl⟩ := QuotientGroup.mk_surjective z
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht, by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨ε, rfl⟩⟩
  have hk : T ≤ (χ.comp (unitIdele K)).ker := by
    rintro _ ⟨ε, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hg]
  let f := QuotientGroup.lift T (χ.comp (unitIdele K)) hk
  choose a x hx using (factor_loss (K := K) (t := t))
  let δ (u : losses K t) : FractionalIdealGroup K ⧸ P :=
    QuotientGroup.mk (IdeleGroup.fractionalIdeal (x u))
  let cover (p : Set.range δ × ((𝓞 K)ˣ ⧸ T)) := f p.2 * χ (Set.rangeSplitting δ p.1).val
  have hsub : ((losses K t).map χ : Set G) ⊆ Set.range cover := by
    rintro _ ⟨u, hu, rfl⟩
    let z : losses K t := ⟨u, hu⟩
    let i := Set.rangeFactorization δ z
    let v := Set.rangeSplitting δ i
    have he : δ z = δ v := (Set.apply_rangeSplitting δ i).symm
    obtain ⟨ε, w, hw⟩ := same_class (hx z) (hx v) (QuotientGroup.eq_iff_div_mem.mp he)
    refine ⟨(i, QuotientGroup.mk ε), ?_⟩
    change χ (unitIdele K ε) * χ v.val = χ z.val
    rw [div_eq_iff_eq_mul.mp hw, map_mul, map_mul, map_pow, hg, mul_one]
  refine (Nat.card_mono (Set.finite_range cover) hsub).trans ?_
  refine (Nat.card_le_card_of_surjective (Set.rangeFactorization cover)
    Set.rangeFactorization_surjective).trans ?_
  rw [Nat.card_prod, Nat.card_congr (ClassGroup.equiv (R := 𝓞 K) K).toEquiv]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem exists_loss_bound (K : Type) [Field K] [NumberField K] (t : ℕ) [Fact t.Prime] :
    ∃ M : ℕ, ∀ (s : ℕ) (χ : U K →* V t s), Nat.card ((losses K t).map χ) ≤ M := by
  refine ⟨Nat.card (ClassGroup (𝓞 K)) *
    Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) t).range), fun s χ => ?_⟩
  apply loss_bound_of_exponent (Fact.out : t.Prime).pos χ
  intro z
  funext i
  have h : Fintype.card (C t) = t := (Fintype.card_multiplicative _).trans (ZMod.card t)
  exact (congrArg (fun n : ℕ => z i ^ n) h.symm).trans pow_card_eq_one

#print axioms loss_bound_of_exponent
#print axioms exists_loss_bound
end TorsionFields.Geometry.Missing
