import Research.Geometry.CMCertificate
import Research.Geometry.CMFrobWord
import Research.Geometry.CMNormDivisor

/-! Simultaneous approximation on a Galois layer and on a torsion level.
The primes in the word avoid the entire support of the level, while a narrow
ray condition controls the error after taking the finite reflex norm. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex ConductorPower IsDedekindDomain Topology Filter
open scoped Classical NumberField Valued

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {n : ℕ}

private lemma finite_level_support (E : Type) [Field E] [NumberField E] (hn : n ≠ 0) :
    {w : Place E | (n : 𝓞 E) ∈ w.asIdeal}.Finite := by
  simp_rw [← Ideal.dvd_span_singleton]
  exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn))

/-- The reduction is trivial throughout a neighbourhood of one. Only the
finitely many primes dividing the level require a nontrivial local estimate. -/
theorem eventually_residueMod_one (E : Type) [Field E] [NumberField E] (hn : n ≠ 0) :
    ∀ᶠ z in 𝓝 (1 : FiniteIdeleGroup E), ∃ hz : z ∈ FiniteIdeleGroup.integralSubgroup,
      residueMod z n (.of_mem_integralSubgroup hz) hn = 1 := by
  let U := FiniteIdeleGroup.integralSubgroup (K := E)
  have hU : IsOpen (U : Set (FiniteIdeleGroup E)) :=
    RestrictedProduct.isOpen_forall_mem (isOpen_finiteLocalUnits E)
  have hV : ∀ᶠ z in 𝓝 (1 : FiniteIdeleGroup E), ∀ w ∈ {w : Place E | (n : 𝓞 E) ∈ w.asIdeal},
      Valued.v ((z w).val - 1) ≤ Valued.v (n : w.adicCompletion E) := by
    apply (finite_level_support E hn).eventually_all.mpr
    intro w _
    have he : Continuous (fun z : FiniteIdeleGroup E => z w) := RestrictedProduct.continuous_eval _
    have hf : Continuous (fun z : FiniteIdeleGroup E => ‖(z w).val - 1‖) :=
      ((Units.continuous_val.comp he).sub continuous_const).norm
    have ht : Tendsto (fun z : FiniteIdeleGroup E => ‖(z w).val - 1‖) (𝓝 1) (𝓝 0) := by
      have h := hf.tendsto 1
      change Tendsto _ _ (𝓝 ‖(1 : w.adicCompletion E) - 1‖) at h
      rwa [sub_self, norm_zero] at h
    have hpos : 0 < ‖(n : w.adicCompletion E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)
    exact (ht.eventually_lt_const hpos).mono fun z hz => (Valued.toNormedField.norm_lt_iff.mp hz).le
  filter_upwards [hU.eventually_mem U.one_mem, hV] with z hz h
  have hi : Integral z := .of_mem_integralSubgroup hz
  refine ⟨hz, ?_⟩
  rw [← map_one (Ideal.Quotient.mk _), residueMod_eq_iff]
  intro w
  rw [map_one]
  by_cases hw : (n : 𝓞 E) ∈ w.asIdeal
  · exact h w hw
  have hv : Valued.v (n : w.adicCompletion E) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletion E))]
    exact (w.valuedAdicCompletion_eq_valuation (n : 𝓞 E)).trans (w.valuation_eq_one_iff_notMem.mpr hw)
  rw [hv]
  exact Valued.v.map_sub_le (hi.le_one w) (map_one _).le

variable {B : Row K}

lemma Balanced.principalNorm (hB : HalfRow B) (α : Kˣ) : Balanced (principalNorm B α) := by
  intro i j
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_principalNorm_sq hB, norm_principalNorm_sq hB]

lemma Integral.finiteNorm (B : Row K) {t : FiniteIdeleGroup K} (ht : Integral t) :
    Integral (finiteNorm B t) := fun w => finiteNorm_integral_block B (fun v _ => ht v) w rfl

lemma Integral.idealIdele (a : Id K) : Integral (idealIdele K a).2 :=
  .of_fractionalIdeal (I := a.val) (idealIdele_fractionalIdeal a)

/-- Pull a target residue condition back to a single finite ray level. -/
theorem exists_residueMod_level (B : Row K) (hn : n ≠ 0) :
    ∃ m : Level K, ∀ t ∈ RayClass.finiteCongruenceSubgroup m,
      ∃ hz : finiteNorm B t ∈ FiniteIdeleGroup.integralSubgroup,
        residueMod (finiteNorm B t) n (.of_mem_integralSubgroup hz) hn = 1 := by
  have ht : Tendsto (finiteNorm B) (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using (continuousAt_one_finiteNorm B).tendsto
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp (ht.eventually (eventually_residueMod_one (field B) hn))
  obtain ⟨m, hm⟩ := RayClass.exists_finiteCongruenceSubgroup_subset ho h1
  exact ⟨m, fun _ h => hU (hm h)⟩

private lemma mem_below_nat (v : Place E) :
    (n : 𝓞 ℚ) ∈ (finitePlaceBelow (K := ℚ) v).asIdeal ↔ (n : 𝓞 E) ∈ v.asIdeal := by
  rw [finitePlaceBelow_asIdeal, Ideal.mem_under, map_natCast]

/-- Away from the source support, the norm is exactly one on every block
at the level, not just a local unit. -/
theorem residueMod_finiteNorm_eq_one (B : Row K) (hn : n ≠ 0) {t : FiniteIdeleGroup K}
    (ht : Integral t) (h : ∀ v : Place K, (n : 𝓞 K) ∈ v.asIdeal → t v = 1) :
    residueMod (finiteNorm B t) n (ht.finiteNorm B) hn = 1 := by
  refine (residueMod_eq_of_eq_on_support (ht.finiteNorm B) .one hn ?_).trans (residueMod_one hn)
  intro w hw
  refine finiteNorm_one_block B ?_ w rfl
  intro v hv
  apply h
  rw [← mem_below_nat, hv, mem_below_nat]
  exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hw) (residueChar_mem w)

variable [Algebra K ℂ]

private lemma coprime_word {l : List (FrobLetter K)}
    (hl : ∀ e ∈ l, (n : 𝓞 K) ∉ e.v.asIdeal) : n.Coprime (l.map fun e => norm e.v).prod := by
  induction l with
  | nil => exact Nat.coprime_one_right _
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hp : (norm e.v).Prime := e.prime
    exact (hp.coprime_iff_not_dvd.mpr fun h => hl e List.mem_cons_self
      (e.v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast h) (ReturnComparison.norm_mem e.v))).symm

private lemma word_trivial_at_level {l : List (FrobLetter K)}
    (hl : ∀ e ∈ l, (n : 𝓞 K) ∉ e.v.asIdeal) (v : Place K) (hv : (n : 𝓞 K) ∈ v.asIdeal) :
    (idealIdele K (l.map fun e => primeId e.v).prod).2 v = 1 := by
  change IdeleGroup.finiteComponent v (idealIdele K _) = 1
  rw [map_list_prod, map_list_prod]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have hne : v ≠ e.v := fun h => hl e he (h ▸ hv)
  rw [idealIdele_primeId, IdeleGroup.finitePrimeIdele,
    IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ hne]

/-- A positive word with the prescribed finite Galois restriction, prime to
`n`, whose reflex norm differs from `x` by a balanced principal correction
and an integral unit congruent to one modulo `n`. -/
theorem exists_residueApprox (hB : HalfRow B) {γ : Gal(ℂ/K)} {x : FiniteIdeleGroup (field B)}
    (hc : Corrects B γ x) (hn : n ≠ 0) (D : IntermediateField K ℂ) [FiniteDimensional K D]
    [Normal K D] (S : Set (Place K)) (hS : S.Finite) :
    ∃ l : List (FrobLetter K), (∀ e ∈ l, e.v ∉ S) ∧
      (l.map FrobLetter.δ).prod.restrictNormal D = γ.restrictNormal D ∧
      n.Coprime (l.map fun e => norm e.v).prod ∧
      let X := finiteNorm B (idealIdele K (l.map fun e => primeId e.v).prod).2
      ∃ (u : (field B)ˣ) (z : FiniteIdeleGroup (field B)) (hX : Integral X)
        (hz : z ∈ FiniteIdeleGroup.integralSubgroup),
        Balanced u ∧ X * (IdeleGroup.principalIdele (field B) u).2 = x * z ∧
        residueMod X n hX hn = 1 ∧ residueMod z n (.of_mem_integralSubgroup hz) hn = 1 := by
  obtain ⟨t, y, ht, hy, rfl⟩ := hc
  obtain ⟨m, hm⟩ := exists_residueMod_level B hn
  obtain ⟨l, hl, hd, α, hα⟩ := exists_frobWord γ t ht D _ (hS.union (finite_level_support K hn)) m
  have havoid : ∀ e ∈ l, (n : 𝓞 K) ∉ e.v.asIdeal := fun e he h => hl e he (.inr h)
  refine ⟨l, fun e he h => hl e he (.inl h), hd, coprime_word havoid, ?_⟩
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at hα
  let a := (l.map fun e => primeId e.v).prod
  let r := (idealIdele K a / t / IdeleGroup.principalIdele K α).2
  obtain ⟨hz, hzn⟩ := hm r hα.2
  have hi := Integral.idealIdele a
  refine ⟨y / principalNorm B α, finiteNorm B r, hi.finiteNorm B, hz,
    hy.div (.principalNorm hB α), ?_, residueMod_finiteNorm_eq_one B hn hi
      (word_trivial_at_level havoid), hzn⟩
  dsimp only [r, Prod.snd_div]
  rw [map_div, Prod.snd_div, map_div, map_div, finiteNorm_principal, ← mul_div_assoc,
    ← mul_div_assoc, mul_comm (finiteNorm B t.2), mul_assoc, mul_div_cancel, mul_comm]

#print axioms eventually_residueMod_one
#print axioms exists_residueMod_level
#print axioms residueMod_finiteNorm_eq_one
#print axioms exists_residueApprox
end TorsionFields.Geometry.CMModel
