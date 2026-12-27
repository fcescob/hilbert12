import Research.Geometry.LocalProducts
import Research.Geometry.ConductorPower
import Research.Geometry.IdealIdeles

noncomputable section
namespace TorsionFields.Geometry.KernelResidue
open ConductorPower IsDedekindDomain IsLocalRing RayClass Rat.HeightOneSpectrum
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {v : Place ℚ} {w : Place K}

private lemma span_generator (v : Place ℚ) : Ideal.span {(natGenerator v : 𝓞 ℚ)} = v.asIdeal := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h := congrArg (Ideal.map e.symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ e.bijective] at h
  exact h

private lemma mem_completion_maximal (x : w.adicCompletionIntegers K) :
    x ∈ maximalIdeal (w.adicCompletionIntegers K) ↔ Valued.v x.val < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

private lemma nat_mem_completion_maximal (hw : finitePlaceBelow (K := ℚ) w = v)
    {q : ℕ} (hq : (q : 𝓞 ℚ) ∈ v.asIdeal) :
    (q : w.adicCompletionIntegers K) ∈ maximalIdeal (w.adicCompletionIntegers K) := by
  rw [← hw, finitePlaceBelow_asIdeal, Ideal.mem_under, map_natCast] at hq
  rw [← map_natCast (algebraMap (𝓞 K) (w.adicCompletionIntegers K)), mem_completion_maximal]
  exact (w.valuedAdicCompletion_eq_valuation (K := K) (q : 𝓞 K)).trans_lt
    ((w.valuation_lt_one_iff_mem (K := K) _).mpr hq)

/-- A rational auxiliary congruence imposing every required depth off the chosen
block, without introducing any divisibility at the block itself. -/
theorem exists_auxiliary_modulus (v : Place ℚ) (f : FiniteModulus K) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝓞 ℚ) ∉ v.asIdeal ∧ ∀ w ∈ f.support, finitePlaceBelow (K := ℚ) w ≠ v →
      (m : w.adicCompletionIntegers K) ∈ maximalIdeal (w.adicCompletionIntegers K) ^ f w := by
  let T := f.support.filter fun w => finitePlaceBelow (K := ℚ) w ≠ v
  let d (w : Place K) := natGenerator (finitePlaceBelow (K := ℚ) w) ^ f w
  let m := ∏ w ∈ T, d w
  have hmv : (m : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [show m = ∏ w ∈ T, d w from rfl, Nat.cast_prod, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨w, hw, h⟩
    apply (Finset.mem_filter.mp hw).2
    apply HeightOneSpectrum.ext
    apply (finitePlaceBelow (K := ℚ) w).isMaximal.eq_of_le v.isPrime.ne_top
    rw [← span_generator, Ideal.span_singleton_le_iff_mem]
    rw [show d w = _ ^ f w from rfl, Nat.cast_pow] at h
    exact v.isPrime.mem_of_pow_mem _ h
  refine ⟨m, fun h => hmv (by rw [h, Nat.cast_zero]; exact Ideal.zero_mem _), hmv, ?_⟩
  intro w hw hne
  have hd : d w ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_filter.mpr ⟨hw, hne⟩)
  apply Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hd)
  rw [show d w = _ ^ f w from rfl, Nat.cast_pow]
  apply Ideal.pow_mem_pow
  apply nat_mem_completion_maximal (v := finitePlaceBelow (K := ℚ) w) rfl
  rw [← Ideal.span_singleton_le_iff_mem, span_generator]

private lemma exists_higher_unit {n : ℕ} (hn : n ≠ 0) {x : w.adicCompletionIntegers K}
    (hx : x - 1 ∈ maximalIdeal (w.adicCompletionIntegers K) ^ n) :
    ∃ y ∈ localHigherUnitGroup w n, y.val = x.val := by
  have hu : IsUnit x := by
    apply notMem_maximalIdeal.mp
    intro h
    have he := (maximalIdeal (w.adicCompletionIntegers K)).sub_mem h (Ideal.pow_le_self hn hx)
    rw [sub_sub_cancel] at he
    exact Ideal.one_notMem _ he
  obtain ⟨z, rfl⟩ := hu
  let y := (w.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm z
  exact ⟨y.val, (mem_localHigherUnitGroup_iff _ _ _).mpr
    ⟨y, rfl, (localHigherUnitMap_eq_one_iff w n y).mpr hx⟩, rfl⟩

/-- At every prime above `v`, a residue-one unit reaches depth `N+1` after
raising it to the `p^N` power. This includes ramified primes and `p = 2`. -/
theorem pow_mem_higher_unit (hw : finitePlaceBelow (K := ℚ) w = v)
    {x : (w.adicCompletion K)ˣ} (hx : ‖x.val - 1‖ < 1) (N : ℕ) :
    x ^ (residueChar v ^ N) ∈ localHigherUnitGroup w (N + 1) := by
  let a : w.adicCompletionIntegers K := ⟨x.val - 1, mem_adicCompletionIntegers_of_norm_le_one w hx.le⟩
  have ha : a + 1 - 1 ∈ maximalIdeal (w.adicCompletionIntegers K) := by
    rw [add_sub_cancel_right, mem_completion_maximal]
    exact Valued.toNormedField.norm_lt_one_iff.mp hx
  have he := pow_sub_pow_mem (Commute.one_right (a + 1)) ha
    (nat_mem_completion_maximal hw (residueChar_mem v)) N
  rw [one_pow] at he
  obtain ⟨y, hy, hv⟩ := exists_higher_unit (Nat.succ_ne_zero N) he
  have hyx : y = x ^ (residueChar v ^ N) := by
    apply Units.ext
    rw [hv, Units.val_pow_eq_pow_val]
    change (x.val - 1 + 1) ^ (residueChar v ^ N) = _
    rw [sub_add_cancel]
  exact hyx ▸ hy

private lemma principal_mem_higher_unit {m n : ℕ} (hn : n ≠ 0)
    (hm : (m : w.adicCompletionIntegers K) ∈ maximalIdeal (w.adicCompletionIntegers K) ^ n)
    {α : Kˣ} {b c : 𝓞 K} (ha : α.val = (b : K) / c)
    (hb : (m : 𝓞 K) ∣ b - 1) (hc : (m : 𝓞 K) ∣ c - 1) :
    (IdeleGroup.principalIdele K α).2 w ∈ localHigherUnitGroup w n := by
  let i := algebraMap (𝓞 K) (w.adicCompletionIntegers K)
  have h (x : 𝓞 K) (hx : (m : 𝓞 K) ∣ x - 1) :
      ∃ y ∈ localHigherUnitGroup w n, y.val = (i x).val := by
    apply exists_higher_unit hn
    have hd := map_dvd i hx
    rw [map_natCast, map_sub, map_one] at hd
    exact Ideal.mem_of_dvd _ hd hm
  obtain ⟨y, hy, hy'⟩ := h b hb
  obtain ⟨z, hz, hz'⟩ := h c hc
  have he : (IdeleGroup.principalIdele K α).2 w = y / z := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, hy', hz']
    change algebraMap K (w.adicCompletion K) α.val = _
    rw [ha, map_div₀]
    rfl
  rw [he]
  exact Subgroup.div_mem _ hy hz

/-- Weak approximation is needed only modulo the chosen prime, even if the ray
level is arbitrarily deep there. At every other place the auxiliary congruence
is imposed on both numerator and denominator before taking a power. -/
theorem exists_deep_correction {S : Set (Row K)} {u : IdeleGroup K}
    (hu : u ∈ blockKernel S v) (r : Hilbert12.Modulus K) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝓞 ℚ) ∉ v.asIdeal ∧ ∀ (α : Kˣ) (b c : 𝓞 K),
      b ≠ 0 → c ≠ 0 → α.val = (b : K) / c → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
      (m : 𝓞 K) ∣ b - 1 → (m : 𝓞 K) ∣ c - 1 →
      (∀ w : Place K, finitePlaceBelow (K := ℚ) w = v →
        ‖((IdeleGroup.principalIdele K α * u).2 w).val - 1‖ < 1) →
      ∃ N : ℕ, IdeleGroup.principalIdele K (α ^ (residueChar v ^ N)) * u ^ (residueChar v ^ N) ∈
        idelePrimeToModulusSubgroup (ideleModulus r) := by
  let f := (ideleModulus r).finitePart
  obtain ⟨m, hm, hmv, hd⟩ := exists_auxiliary_modulus v f
  refine ⟨m, hm, hmv, fun α b c _ _ ha hpos hb hc hloc => ⟨f.support.sup f, ?_⟩⟩
  rw [map_pow, ← mul_pow]
  refine ⟨?_, fun w hw => ?_⟩
  · rw [Prod.pow_fst, Prod.fst_mul, hu.2.1, mul_one]
    apply Subgroup.pow_mem
    rw [Modulus.mem_infiniteCongruenceSubgroup_iff]
    intro z _
    apply (mem_infinitePositiveSubgroup_iff _ _).mpr
    intro hz
    exact hpos ((NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hz).comp
      (algebraMap K z.val.Completion))
  · rw [← IdeleGroup.finiteComponent_apply, map_pow, IdeleGroup.finiteComponent_apply]
    by_cases hwv : finitePlaceBelow (K := ℚ) w = v
    · apply localHigherUnitGroup_antitone w ((Finset.le_sup (f := f) hw).trans (Nat.le_succ _))
      exact pow_mem_higher_unit hwv (hloc w hwv) _
    · apply Subgroup.pow_mem
      change (IdeleGroup.principalIdele K α).2 w * u.2 w ∈ _
      rw [finite_eq_one_off_block hu w hwv, mul_one]
      exact principal_mem_higher_unit (Finsupp.mem_support_iff.mp hw) (hd w hw hwv) ha hb hc

#print axioms exists_auxiliary_modulus
#print axioms pow_mem_higher_unit
#print axioms exists_deep_correction
end TorsionFields.Geometry.KernelResidue
