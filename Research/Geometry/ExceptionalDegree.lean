import Research.Geometry.ExceptionalDegreeCover
import Research.Geometry.UniformReturns

/-! A non-generic fixed singleton fiber of a normalized prime return cannot be étale. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open VerticalBranch Disk CoprimeLifting

private lemma fixed_power_degree {Z : Scheme.{0}} (g : End Z) {z : Z} (hz : g.base z = z) (m : ℕ) :
    (g ^ m).base z = z ∧ (g ^ m).residueDegree z = g.residueDegree z ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, End.one_def, pow_zero, residueDegree_surjectiveOnStalks]
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [pow_succ, End.mul_def, Scheme.Hom.comp_apply, residueDegree_comp, hz, ih.1, ih.2, pow_succ]
    exact ⟨rfl, rfl⟩

namespace Model
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (Y : Model K) {x : Y.geometricFiber L} {v : Place K} {r : ℕ}

private lemma prime_return_power (hx : Y.geometricEnd L (primeId v ^ r) x = x) (m : ℕ) :
    ∃ hm : Y.geometricEnd L (primeId v ^ (r * m)) x = x,
      End.of (Y.normalReturn hx) ^ m = Y.normalReturn hm := by
  have hm := Y.geometricEnd_pow_fixed hx m
  rw [← pow_mul] at hm
  refine ⟨hm, ?_⟩
  rw [← Y.normalReturn_pow hx m (Y.geometricEnd_pow_fixed hx m)]
  apply Y.poweredMap_ext
  rw [Y.normalReturn_projection, Y.normalReturn_projection, pow_mul]

variable [IsProper Y.π]

private theorem residueDegree_lt_at_place (w : Place L) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hr : 0 < r) (hd : w.asIdeal.inertiaDeg (𝓞 K) ∣ r)
    (hx : Y.geometricEnd L (primeId v ^ r) x = x) (y : Y.normalComponent x)
    (hy : Y.normalReturn hx y = y) (hne : y ≠ _root_.genericPoint (Y.normalComponent x)) :
    (Y.normalReturn hx).residueDegree y < degree (Y.normalReturn hx) := by
  let O := w.valuationSubringAtPrime L
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) w.ne_bot O
  let b := valuationBase (K := K) w
  have h := valuationBase_generic (K := K) w
  have : IsOpenImmersion (Y.chartInclusion h) := Y.chartInclusion_open h
  have hv := valuationBase_center w hw
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (maximalIdeal O)).principal
  have hF := baseEnd_reduces_of_closedPoint Y v b hv hp (valuationBase_card w hw) hd
  have := isFinite_prime_return (Y := Y) (j := 𝟙 _) (r := r)
    (f := Y.baseEnd b (primeId v ^ r)) hv (by simp)
  have := Y.isFinite_geometricEnd L (primeId v ^ r)
  have := Y.normalMap_finite x
  have hq : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact residueDegree_lt_of_normalized_closure hF hp (one_lt_pow₀ hq hr.ne')
    (Y.chartInclusion h) (Y.chartInclusion_horizontal h) (Y.chartInclusion_comm h _) hx y hy hne

/-- At every non-generic fixed point the residue degree is strictly smaller than
the generic degree. Passing to an inertia-degree iterate handles any number field
extension, and the inequality descends by taking positive roots. -/
theorem normalReturn_residueDegree_lt (hr : 0 < r)
    (hx : Y.geometricEnd L (primeId v ^ r) x = x) (y : Y.normalComponent x)
    (hy : Y.normalReturn hx y = y) (hne : y ≠ _root_.genericPoint (Y.normalComponent x)) :
    (Y.normalReturn hx).residueDegree y < degree (Y.normalReturn hx) := by
  obtain ⟨w, hw⟩ := exists_place_above L v
  let e := w.asIdeal.inertiaDeg (𝓞 K)
  have he : 0 < e := Ideal.inertiaDeg_pos _ _
  obtain ⟨he', hpow⟩ := Y.prime_return_power hx e
  obtain ⟨hye, hdeg⟩ := fixed_power_degree (End.of (Y.normalReturn hx)) hy e
  rw [hpow] at hye hdeg
  have hlt := Y.residueDegree_lt_at_place w hw (Nat.mul_pos hr he) (dvd_mul_left e r) he' y hye hne
  have hd := degree_pow (End.of (Y.normalReturn hx)) e
  rw [degree_eq_residueDegree_generic, hpow, ← degree_eq_residueDegree_generic] at hd
  rw [hdeg, hd] at hlt
  exact (Nat.pow_lt_pow_iff_left he.ne').mp hlt

/-- A non-generic fixed point with no other preimage is not in any target
open over which the prime return is étale. -/
theorem normalReturn_not_etale_of_singleton (hr : 0 < r)
    (hx : Y.geometricEnd L (primeId v ^ r) x = x) (y : Y.normalComponent x)
    (hy : Y.normalReturn hx y = y) (hne : y ≠ _root_.genericPoint (Y.normalComponent x))
    (hs : Y.normalReturn hx ⁻¹' {y} = {y}) {W : (Y.normalComponent x).Opens} (hW : y ∈ W) :
    ¬ Etale (Y.normalReturn hx ∣_ W) := by
  have := Y.normalReturn_finite hx
  exact fun he ↦ (Y.normalReturn_residueDegree_lt hr hx y hy hne).ne
    (residueDegree_eq_of_etale_singleton (Y.normalBase x) _ y hs hW he)

/-- For an iterate only that iterate needs to fix the point. -/
theorem normalReturn_pow_not_etale_of_singleton (hr : 0 < r)
    (hx : Y.geometricEnd L (primeId v ^ r) x = x) {m : ℕ} (hm : 0 < m)
    (y : Y.normalComponent x) (hy : (End.of (Y.normalReturn hx) ^ m).base y = y)
    (hne : y ≠ _root_.genericPoint (Y.normalComponent x))
    (hs : (End.of (Y.normalReturn hx) ^ m).base ⁻¹' {y} = {y})
    {W : (Y.normalComponent x).Opens} (hW : y ∈ W) :
    ¬ Etale ((End.of (Y.normalReturn hx) ^ m) ∣_ W) := by
  obtain ⟨hxm, hpow⟩ := Y.prime_return_power hx m
  rw [hpow] at hy hs ⊢
  exact Y.normalReturn_not_etale_of_singleton (Nat.mul_pos hr hm) hxm y hy hne hs hW

#print axioms normalReturn_residueDegree_lt
#print axioms normalReturn_not_etale_of_singleton
#print axioms normalReturn_pow_not_etale_of_singleton
end Model
end TorsionFields.Geometry
