import Research.Geometry.RankGeneratorsUnits
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Powers of `1+p` identify the additive group of the integral local ring with its
principal units. We construct the graph by congruences, using the exact order of
`1+p` at each finite level. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

open PadicInt Multiplicative
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private def generator (p : ℕ) [Fact p.Prime] : U p := by
  have h : IsUnit (1 + p : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← ker_toZMod, RingHom.mem_ker]
    simp
  exact ⟨h.unit, mem_U_iff.mpr (by rw [h.unit_spec, add_sub_cancel_left])⟩

private lemma generator_pow (a : ℕ) :
    ((generator p) ^ a : U p).val.val = (1 + p : ℤ_[p]) ^ a := by
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  rfl

private lemma congr_iff (n : ℕ) (x y : ℤ_[p]) :
    toZModPow n x = toZModPow n y ↔ (p : ℤ_[p]) ^ n ∣ x - y := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

private lemma continuous_red (n : ℕ) [TopologicalSpace (ZMod (p ^ n))] :
    Continuous (toZModPow (p := p) n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Filter.EventuallyEq.continuousAt (y := toZModPow n x)
  refine Metric.eventually_nhds_iff.mpr ⟨(p : ℝ) ^ (-(n : ℤ)),
    zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _, ?_⟩
  intro y hy
  rw [dist_eq_norm_sub] at hy
  exact (congr_iff n y x).mpr (Ideal.mem_span_singleton.mp
    ((norm_le_pow_iff_mem_span_pow _ n).mp hy.le))

private def powerRel (x : ℤ_[p]) (u : U p) : Prop :=
  ∀ n : ℕ, toZModPow (n + 1) u.val.val = (1 + p : ZMod (p ^ (n + 1))) ^ (toZModPow n x).val

private lemma powerRel_closed : IsClosed {z : ℤ_[p] × U p | powerRel z.1 z.2} := by
  unfold powerRel
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  let : TopologicalSpace (ZMod (p ^ n)) := ⊥
  let : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  let : TopologicalSpace (ZMod (p ^ (n + 1))) := ⊥
  let : DiscreteTopology (ZMod (p ^ (n + 1))) := ⟨rfl⟩
  have h : Continuous (fun a : ZMod (p ^ n) => (1 + p : ZMod (p ^ (n + 1))) ^ a.val) :=
    continuous_of_discreteTopology
  exact isClosed_eq ((continuous_red _).comp (U.continuous_val.comp continuous_snd))
    (h.comp ((continuous_red _).comp continuous_fst))

private lemma generator_order (hp : 2 < p) (n : ℕ) :
    orderOf (1 + p : ZMod (p ^ (n + 1))) = p ^ n :=
  ZMod.orderOf_one_add_prime (Fact.out : p.Prime) hp.ne' n

private lemma powerRel_nat (hp : 2 < p) (a : ℕ) : powerRel (a : ℤ_[p]) (generator p ^ a) := by
  intro n
  rw [generator_pow, map_pow, map_add, map_one, map_natCast, map_natCast, ZMod.val_natCast,
    ← generator_order hp n, pow_mod_orderOf]

private lemma powerRel_exists (hp : 2 < p) (x : ℤ_[p]) : ∃ u : U p, powerRel x u := by
  have hc : IsClosed {x : ℤ_[p] | ∃ u, powerRel x u} := by
    convert isClosedMap_fst_of_compactSpace _ (powerRel_closed (p := p)) using 1
    ext x
    simp
  exact denseRange_natCast.induction_on x hc fun a => ⟨_, powerRel_nat hp a⟩

private lemma powerRel_unique {x : ℤ_[p]} {u v : U p} (hu : powerRel x u)
    (hv : powerRel x v) : u = v := by
  apply Subtype.ext
  apply Units.ext
  apply ext_of_toZModPow.mp
  rintro (_ | n)
  · rw [congr_iff, pow_zero]
    exact one_dvd _
  · exact (hu n).trans (hv n).symm

private lemma powerRel_add {x y : ℤ_[p]} {u v : U p} (hp : 2 < p)
    (hu : powerRel x u) (hv : powerRel y v) : powerRel (x + y) (u * v) := by
  intro n
  have h (a : ℕ) : (1 + p : ZMod (p ^ (n + 1))) ^ (a % p ^ n) = (1 + p) ^ a := by
    rw [← generator_order hp n, pow_mod_orderOf]
  rw [Subgroup.coe_mul, Units.val_mul, map_mul, hu n, hv n, map_add, ZMod.val_add, h, ← pow_add]

private lemma injective_finite_power (hp : 2 < p) (n : ℕ) :
    Function.Injective (fun a : ZMod (p ^ n) => (1 + p : ZMod (p ^ (n + 1))) ^ a.val) := by
  intro a b hab
  apply ZMod.val_injective
  apply pow_injOn_Iio_orderOf (x := (1 + p : ZMod (p ^ (n + 1)))) _ _ hab
  · rw [Set.mem_Iio, generator_order hp n]
    exact a.val_lt
  · rw [Set.mem_Iio, generator_order hp n]
    exact b.val_lt

/-- There are at most `p^n` principal residues modulo `p^(n+1)`, and all
`p^n` distinct powers of `1+p` are among them. -/
private lemma finite_power_surj (hp : 2 < p) (u : U p) (n : ℕ) :
    ∃ a : ℕ, toZModPow (n + 1) u.val.val = toZModPow (n + 1) ((generator p) ^ a).val.val := by
  let f := fun a : ZMod (p ^ n) => (1 + p : ZMod (p ^ (n + 1))) ^ a.val
  let c := fun b : ZMod (p ^ n) => toZModPow (n + 1) (1 + (p : ℤ_[p]) * (b.val : ℤ_[p]))
  have hc (v : U p) : toZModPow (n + 1) v.val.val ∈ Set.range c := by
    obtain ⟨z, hz⟩ := U.principal v
    refine ⟨toZModPow n z, (congr_iff _ _ _).mpr ?_⟩
    have hd : (p : ℤ_[p]) ^ n ∣ ((toZModPow n z).val : ℤ_[p]) - z :=
      (congr_iff _ _ _).mp (by rw [map_natCast, ZMod.natCast_zmod_val])
    rw [pow_succ', show 1 + (p : ℤ_[p]) * ((toZModPow n z).val : ℤ_[p]) - v.val.val =
        (p : ℤ_[p]) * (((toZModPow n z).val : ℤ_[p]) - z) by rw [mul_sub, ← hz]; ring]
    exact mul_dvd_mul_left _ hd
  have hf (a : ZMod (p ^ n)) : f a = toZModPow (n + 1) ((generator p) ^ a.val).val.val := by
    rw [generator_pow, map_pow, map_add, map_one, map_natCast]
  have he : Set.range f = Set.range c := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range c)
    · rintro _ ⟨a, rfl⟩
      rw [hf]
      exact hc _
    · rw [Set.ncard_range_of_injective (show Function.Injective f from injective_finite_power hp n),
        ← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
  obtain ⟨a, ha⟩ : toZModPow (n + 1) u.val.val ∈ Set.range f := he.symm ▸ hc u
  exact ⟨a.val, ha.symm.trans (hf a)⟩

private def powerHom (hp : 2 < p) : Multiplicative ℤ_[p] →* U p where
  toFun x := (powerRel_exists hp x.toAdd).choose
  map_one' := by
    apply powerRel_unique (powerRel_exists hp (0 : ℤ_[p])).choose_spec
    simpa using powerRel_nat hp 0
  map_mul' x y := powerRel_unique (powerRel_exists hp (x.toAdd + y.toAdd)).choose_spec
    (powerRel_add hp (powerRel_exists hp x.toAdd).choose_spec (powerRel_exists hp y.toAdd).choose_spec)

private lemma powerHom_continuous (hp : 2 < p) : Continuous (powerHom hp) := by
  suffices Continuous (fun x : ℤ_[p] => powerHom hp (ofAdd x)) from this.comp continuous_toAdd
  apply continuous_of_isClosed_graph
  convert powerRel_closed (p := p) using 1
  ext ⟨x, u⟩
  rw [Function.mem_graph]
  have h : powerRel x (powerHom hp (ofAdd x)) := (powerRel_exists hp x).choose_spec
  exact ⟨fun he => he ▸ h, powerRel_unique h⟩

private lemma powerHom_bijective (hp : 2 < p) : Function.Bijective (powerHom hp) := by
  constructor
  · intro x y he
    apply toAdd.injective
    apply ext_of_toZModPow.mp
    intro n
    have hx : powerRel x.toAdd (powerHom hp x) := (powerRel_exists hp _).choose_spec
    have hy : powerRel y.toAdd (powerHom hp y) := (powerRel_exists hp _).choose_spec
    rw [he] at hx
    exact injective_finite_power hp n ((hx n).symm.trans (hy n))
  · intro u
    let F := fun x : Multiplicative ℤ_[p] => (powerHom hp x).val.val
    have hF : IsClosed (Set.range F) :=
      (isCompact_range (U.continuous_val.comp (powerHom_continuous hp))).isClosed
    suffices u.val.val ∈ closure (Set.range F) by
      rw [hF.closure_eq] at this
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Subtype.ext (Units.ext hx)⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hε
    obtain ⟨a, ha⟩ := finite_power_surj hp u n
    have he : powerHom hp (ofAdd (a : ℤ_[p])) = generator p ^ a :=
      powerRel_unique (powerRel_exists hp _).choose_spec (powerRel_nat hp a)
    refine ⟨((generator p) ^ a).val.val, ⟨ofAdd (a : ℤ_[p]), congrArg (fun v : U p => v.val.val) he⟩,
      ?_⟩
    rw [dist_eq_norm_sub]
    exact lt_of_le_of_lt ((norm_le_pow_iff_mem_span_pow _ n).mpr (Ideal.mem_span_singleton.mpr
      (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) ((congr_iff _ _ _).mp ha)))) hn

/-- Continuous exponentiation with base `1+p` for odd `p`. -/
def principalEquiv (hp : 2 < p) : Multiplicative ℤ_[p] ≃ₜ* U p :=
  let e := MulEquiv.ofBijective (powerHom hp) (powerHom_bijective hp)
  let he : Continuous e.toEquiv := powerHom_continuous hp
  ⟨e, he, he.homeoOfEquivCompactToT2.continuous_invFun⟩

theorem principalEquiv_natCast (hp : 2 < p) (a : ℕ) :
    (principalEquiv hp (ofAdd (a : ℤ_[p]))).val.val = (1 + p : ℤ_[p]) ^ a := by
  have he : principalEquiv hp (ofAdd (a : ℤ_[p])) = generator p ^ a :=
    powerRel_unique (powerRel_exists hp _).choose_spec (powerRel_nat hp a)
  rw [he, generator_pow]

#print axioms principalEquiv
#print axioms principalEquiv_natCast
end TorsionFields.Geometry.RankTest
