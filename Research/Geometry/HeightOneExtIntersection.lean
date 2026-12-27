import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown

noncomputable section

namespace TorsionFields.Geometry.HeightOneExt

section Intersection

variable {B L : Type*} [CommRing B] [Field L] [Algebra B L]

/-- The ideal of denominators of `x` over `B`. -/
private def den (B : Type*) [CommRing B] [Algebra B L] (x : L) : Ideal B :=
  (LinearMap.range (Algebra.linearMap B L)).comap (LinearMap.toSpanSingleton B L x)

private lemma mem_den {x : L} {a : B} :
    a ∈ den B x ↔ ∃ b : B, algebraMap B L b = algebraMap B L a * x := by
  simp only [den, Submodule.mem_comap, LinearMap.mem_range, LinearMap.toSpanSingleton_apply,
    Algebra.linearMap_apply, Algebra.smul_def]

private lemma den_mul (x : L) (a b : B) :
    b ∈ den B (algebraMap B L a * x) ↔ b * a ∈ den B x := by
  rw [mem_den, mem_den, map_mul, mul_assoc]

variable [IsDomain B] [IsFractionRing B L] [IsNoetherianRing B] [IsIntegrallyClosed B]

/-- A nonzero denominator prime is minimal over a principal ideal. If multiplication
by `x` preserved the prime, the determinant trick would put `x` in `B`. -/
private lemma den_height_one (x : L) (h : (den B x).IsPrime) : (den B x).height = 1 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective B x
  have hb₀ := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap B L b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb₀
  have hbmem : b ∈ den B x := mem_den.mpr
    ⟨a, by rw [← hab, mul_div_cancel₀ _ hb']⟩
  have hne := (Submodule.ne_bot_iff _).mpr ⟨b, hbmem, hb₀⟩
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne))
  let M := Submodule.map (Algebra.linearMap B L) (den B x)
  have hn : M ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_, ⟨b, hbmem, rfl⟩, hb'⟩
  have hf : M.FG := (IsNoetherian.noetherian _).map _
  have hex : ∃ t ∈ den B x, ∃ u : B, algebraMap B L u = algebraMap B L t * x ∧ u ∉ den B x := by
    by_contra! hstable
    have hint : IsIntegral B x := by
      apply isIntegral_of_smul_mem_submodule M hn hf
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu⟩ := mem_den.mp ht
      exact ⟨u, hstable t ht u hu, by simpa [mul_comm] using hu⟩
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    exact h.ne_top ((Ideal.eq_top_iff_one _).mpr (mem_den.mpr ⟨u, by simpa using hu⟩))
  obtain ⟨t, ht, u, hu, hnu⟩ := hex
  apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t})
  refine ⟨⟨h, (Ideal.span_singleton_le_iff_mem _).mpr ht⟩, ?_⟩
  rintro q ⟨hq, htq⟩ hqle c hc
  obtain ⟨v, hv⟩ := mem_den.mp hc
  have he : c * u = t * v := by
    apply IsFractionRing.injective B L
    rw [map_mul, map_mul, hu, hv, mul_left_comm]
  apply Or.resolve_right (hq.mem_or_mem (x := c) (y := u) ?_) (mt (@hqle u) hnu)
  rw [he]
  exact q.mul_mem_right v ((Ideal.span_singleton_le_iff_mem _).mp htq)

/-- A normal Noetherian domain is the intersection of its height-one localizations,
in denominator form. -/
theorem mem_of_height_one (x : L)
    (hloc : ∀ (q : Ideal B) [q.IsPrime], q.height = 1 →
      ∃ s ∉ q, ∃ b : B, algebraMap B L b = algebraMap B L s * x) :
    ∃ b : B, algebraMap B L b = x := by
  by_contra hx
  have hproper : den B x ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, mem_den, map_one, one_mul]
    exact hx
  let S : Set (Ideal B) := {I | den B x ≤ I ∧ I ≠ ⊤ ∧ ∃ y : L, I = den B y}
  obtain ⟨I, ⟨hle, hne, y, rfl⟩, hmax⟩ := wellFounded_gt.has_min S
    ⟨den B x, le_rfl, hproper, x, rfl⟩
  have hp : (den B y).IsPrime := by
    refine ⟨hne, fun {a b} hab ↦ or_iff_not_imp_right.mpr fun hb ↦ ?_⟩
    let J := den B (algebraMap B L b * y)
    have hJ : den B y ≤ J := fun c hc ↦ (den_mul _ _ _).mpr ((den B y).mul_mem_right b hc)
    have hJ' : J ≠ ⊤ := by
      rw [Ne, Ideal.eq_top_iff_one, show J = _ from rfl, den_mul, one_mul]
      exact hb
    have he := eq_of_le_of_not_lt hJ (hmax J ⟨hle.trans hJ, hJ', _, rfl⟩)
    rw [he]
    exact (den_mul _ _ _).mpr hab
  obtain ⟨s, hs, hs'⟩ := hloc (den B y) (den_height_one y hp)
  exact hs (hle (mem_den.mpr hs'))

end Intersection

section Contraction

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsDomain A] [IsDomain B]
  [FaithfulSMul A B] [IsIntegrallyClosed A] [Module.Finite A B]

/-- Going down prevents a height-one prime from contracting to higher codimension. -/
theorem height_under_one (q : Ideal B) [q.IsPrime] (hq : q.height = 1) :
    (q.under A).height = 1 := by
  have hn := Ideal.under_ne_bot A (Ideal.ne_bot_of_height_eq_one hq)
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))
  apply (Ideal.height_le_iff (n := 1)).mpr
  intro p hp hpq
  obtain ⟨P, hPq, hP, hPp⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q hpq
  have hlt : P.height < 1 := (Ideal.height_le_iff (n := 1)).mp hq.le P hP hPq
  have hbot : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (not_ne_iff.mp
    (fun h ↦ hlt.not_ge (Order.one_le_iff_ne_zero.mpr h)))
  rw [P.over_def p, hbot, Ideal.under_bot, Ideal.height_bot]
  exact zero_lt_one

variable [IsNoetherianRing A] [IsIntegrallyClosed B]

/-- It suffices to test membership in `B` after inverting the complements of
height-one primes of the base. -/
theorem mem_of_base_height_one {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
    (x : L) (hloc : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      ∃ s ∉ p, ∃ b : B, algebraMap B L b = algebraMap B L (algebraMap A B s) * x) :
    ∃ b : B, algebraMap B L b = x := by
  have := IsNoetherianRing.of_finite A B
  apply mem_of_height_one x
  intro q hq hheight
  obtain ⟨s, hs, h⟩ := hloc (q.under A) (height_under_one q hheight)
  exact ⟨algebraMap A B s, hs, h⟩

end Contraction

#print axioms mem_of_height_one
#print axioms mem_of_base_height_one

end TorsionFields.Geometry.HeightOneExt
