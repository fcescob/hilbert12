import Research.Geometry.DiskEvaluation
import Research.Geometry.TameOrbitIntegers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.PowerSeries.Basic

/-! A one-dimensional formal disk is detected modulo `p` by sufficiently high
cyclotomic levels, with no finiteness hypothesis on the residue field. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing Filter

universe u

section Series
open PowerSeries

/-- If a coefficient at index `k` is a unit, vanishing of the value modulo `p`
forces the same vanishing for the `k`th power of the argument. The extra factor
`z` lets us strip off a variable without dividing in the quotient. -/
private theorem dvd_pow_of_dvd_series {O R : Type*} [CommRing O] [IsLocalRing O]
    [CommRing R] [Algebra O R] {p : ℕ} (hp : maximalIdeal O = Ideal.span {(p : O)})
    (e : PowerSeries O →ₐ[O] R) {k : ℕ} {h : PowerSeries O} (hk : coeff k h ∉ maximalIdeal O)
    {z : R} (hz : (p : R) ∣ z * e h) : (p : R) ∣ z * e X ^ k := by
  induction k generalizing h z with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, notMem_maximalIdeal, ← isUnit_iff_constantCoeff] at hk
    rw [pow_zero, mul_one]
    exact (hk.map e).dvd_mul_right.mp hz
  | succ k ih =>
    by_cases hu : IsUnit (constantCoeff h)
    · have hunit := (isUnit_iff_constantCoeff.mpr hu).map e
      exact dvd_mul_of_dvd_left (hunit.dvd_mul_right.mp hz) _
    have hc : (p : O) ∣ constantCoeff h := by
      rwa [← Ideal.mem_span_singleton, ← hp, mem_maximalIdeal, mem_nonunits_iff]
    have hC : (p : R) ∣ e (C (constantCoeff h)) := by
      have hd := map_dvd (algebraMap O R) hc
      rw [map_natCast] at hd
      exact (show e (C (constantCoeff h)) = _ from e.commutes _).symm ▸ hd
    obtain ⟨g, hg⟩ : X ∣ h - C (constantCoeff h) := X_dvd_iff.mpr (by
      rw [map_sub, constantCoeff_C, sub_self])
    have he := congrArg (coeff (k + 1)) hg
    rw [map_sub, coeff_C, ite_eq_right (Nat.succ_ne_zero k), sub_zero, coeff_succ_X_mul] at he
    rw [he] at hk
    have hd := dvd_sub hz (dvd_mul_of_dvd_right hC z)
    rw [← mul_sub, ← map_sub, hg, map_mul, ← mul_assoc] at hd
    rw [pow_succ', ← mul_assoc]
    exact ih hk hd
end Series

section Adjoin
open Polynomial AdjoinRoot
variable {O : Type*} [CommRing O] [IsLocalRing O] {f : O[X]}

/-- The root generates the maximal ideal: all terms of positive degree already
lie in its span, and reducing the defining equation puts the base uniformizer there. -/
private theorem maximalIdeal_adjoinRoot [IsLocalRing (AdjoinRoot f)]
    [IsLocalHom (algebraMap O (AdjoinRoot f))] (hm : f.Monic)
    (hw : f.IsWeaklyEisensteinAt (maximalIdeal O)) (hc : maximalIdeal O = Ideal.span {f.coeff 0}) :
    maximalIdeal (AdjoinRoot f) = Ideal.span {root f} := by
  have ht : root f ∈ maximalIdeal (AdjoinRoot f) := by
    have he : aeval (root f) f = 0 := by rw [aeval_eq, mk_self]
    apply (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem f.natDegree
    exact map_maximalIdeal_le (algebraMap O (AdjoinRoot f))
      (hw.pow_natDegree_le_of_aeval_zero_of_monic_mem_map he hm _ natDegree_map_le)
  have hd (g : O[X]) : root f ∣ mk f g - algebraMap O (AdjoinRoot f) (g.coeff 0) := by
    simpa only [mk_X, _root_.map_sub, mk_C, AdjoinRoot.algebraMap_eq] using
      _root_.map_dvd (mk f) (X_dvd_sub_C (p := g))
  have hf := hd f
  rw [mk_self, zero_sub, dvd_neg] at hf
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  intro x
  refine AdjoinRoot.induction_on f (C := fun y => y ∈ maximalIdeal (AdjoinRoot f) →
    y ∈ Ideal.span {root f}) x fun g hg => ?_
  have h := (maximalIdeal (AdjoinRoot f)).sub_mem hg ((maximalIdeal _).mem_of_dvd (hd g) ht)
  rw [sub_sub_cancel, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff,
    ← mem_nonunits_iff, ← mem_maximalIdeal, hc, Ideal.mem_span_singleton] at h
  exact Ideal.mem_span_singleton.mpr ((dvd_sub_left (hf.trans (_root_.map_dvd _ h))).mp (hd g))

/-- Reduction lands in the monic quotient over the residue field. The first
`natDegree` powers are still linearly independent there, even though the
reduced defining polynomial is a pure power for our cyclotomic application. -/
private theorem not_dvd_root_pow {a : O} (ha : a ∈ maximalIdeal O) (hm : f.Monic)
    {k : ℕ} (hk : k < f.natDegree) :
    ¬ algebraMap O (AdjoinRoot f) a ∣ root f ^ k := by
  intro hd
  have h := _root_.map_dvd (AdjoinRoot.map (residue O) f (f.map (residue O)) (dvd_refl _)) hd
  rw [AdjoinRoot.algebraMap_eq, map_of, (residue_eq_zero_iff a).mpr ha, _root_.map_zero,
    zero_dvd_iff, _root_.map_pow, map_root, ← mk_X, ← _root_.map_pow] at h
  exact mk_ne_zero_of_natDegree_lt (hm.map _) (pow_ne_zero _ X_ne_zero)
    (by rw [natDegree_X_pow, hm.natDegree_map]; exact hk) h
end Adjoin

open Polynomial
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  {p : ℕ} [hp' : Fact p.Prime]

/-- The shifted polynomial remains Eisenstein after extension from the integers
because the constant coefficient `p` still generates the maximal ideal. -/
private theorem shifted_cyclotomic (hp : maximalIdeal O = Ideal.span {(p : O)}) (n : ℕ) :
    let f := (cyclotomic (p ^ (n + 1)) O).comp (X + 1)
    f.Monic ∧ n < f.natDegree ∧ maximalIdeal O = Ideal.span {f.coeff 0} ∧
      f.IsEisensteinAt (maximalIdeal O) := by
  let f := (cyclotomic (p ^ (n + 1)) O).comp (X + 1)
  have hX : (X + 1 : O[X]) = X + C 1 := by simp
  have hm : f.Monic := by
    unfold f
    rw [hX]
    exact (cyclotomic.monic _ _).comp (monic_X_add_C _) (by rw [natDegree_X_add_C]; decide)
  have hc : f.coeff 0 = (p : O) := by
    rw [coeff_zero_eq_eval_zero, eval_comp,
      cyclotomic_prime_pow_eq_geom_sum hp'.out, eval_add, eval_X, eval_one, zero_add,
      eval_finsetSum]
    simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, Nat.smul_one_eq_cast]
  refine ⟨hm, ?_, by rw [hc, hp], hm.isEisensteinAt_of_mem_of_notMem
    (maximalIdeal.isMaximal _).ne_top ?_ ?_⟩
  · rw [natDegree_comp, hX, natDegree_X_add_C, mul_one, natDegree_cyclotomic,
      Nat.totient_prime_pow hp'.out (Nat.succ_pos n), Nat.add_one_sub_one]
    exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp'.out.two_le n)).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp'.out.one_lt))
  · have hw := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).isWeaklyEisensteinAt.map
      (Int.castRingHom O)
    rw [map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one,
      Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton, map_natCast, ← hp] at hw
    exact fun {_} hi => hw.mem hi
  · have hn : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp'.out.ne_zero
    rw [hc, hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    intro hd
    have h1 : (p : O) ∣ 1 := (mul_dvd_mul_iff_left hn).mp (by rwa [mul_one])
    exact (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hn hp).not_isUnit
      (isUnit_of_dvd_one h1)

/-- At every sufficiently high cyclotomic level a nonzero series modulo `p`
has a value not divisible by `p` in a complete DVR extending the base. -/
theorem eventually_exists_cyclotomic [IsAdicComplete (maximalIdeal O) O]
    (hp : maximalIdeal O = Ideal.span {(p : O)}) {h : MvPowerSeries Unit O}
    (hh : h.map (residue O) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R)
      (_ : IsDiscreteValuationRing R) (_ : IsAdicComplete (maximalIdeal R) R)
      (_ : Algebra O R) (_ : FaithfulSMul O R) (_ : IsLocalHom (algebraMap O R))
      (t : maximalIdeal R), (1 + t.val) ^ (p ^ n) = 1 ∧
        ¬ (p : R) ∣ evalSeries (fun _ : Unit => t) h := by
  obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k h ∉ maximalIdeal O := by
    by_contra! hmem
    apply hh
    change PowerSeries.map (residue O) h = 0
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, _root_.map_zero, residue_eq_zero_iff]
    exact hmem k
  apply eventually_atTop.mpr
  refine ⟨k + 1, ?_⟩
  rintro (_ | n) hn
  · exact (Nat.not_succ_le_zero _ hn).elim
  let f := (cyclotomic (p ^ (n + 1)) O).comp (X + 1)
  obtain ⟨hm, hdeg, hc, hei⟩ := shifted_cyclotomic hp n
  have hkf : k < f.natDegree := (Nat.le_of_succ_le_succ hn).trans_lt hdeg
  have hpos := (Nat.zero_le k).trans_lt hkf
  have hprime : Prime f := (hei.irreducible inferInstance hm.isPrimitive hpos).prime
  let R := AdjoinRoot f
  have : IsDomain R := AdjoinRoot.isDomain_of_prime hprime
  have : Module.Finite O R := hm.finite_adjoinRoot
  have : FaithfulSMul O R := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hm
    (natDegree_pos_iff_degree_pos.mp hpos)
  have : IsLocalHom (algebraMap O R) := Algebra.IsIntegral.isLocalHom O R
  have : IsLocalRing R := PadicExtension.isLocalRing_of_finite O R
  have : IsNoetherianRing R := IsNoetherianRing.of_finite O R
  have hmax : maximalIdeal R = Ideal.span {AdjoinRoot.root f} :=
    maximalIdeal_adjoinRoot hm hei.isWeaklyEisensteinAt hc
  have hnf : ¬IsField R := (Algebra.IsIntegral.isField_iff_isField
    (FaithfulSMul.algebraMap_injective O R)).not.mp (IsDiscreteValuationRing.not_isField O)
  have hprincipal : (maximalIdeal R).IsPrincipal := ⟨_, hmax⟩
  have : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hnf).out 1 5).mpr hprincipal
  have : IsAdicComplete (maximalIdeal R) R := isAdicComplete_finite_local (O := O) inferInstance
  let t : maximalIdeal R := ⟨AdjoinRoot.root f, by rw [hmax]; exact Ideal.mem_span_singleton_self _⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, t, ?_, ?_⟩
  · have he : aeval t.val f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    rw [aeval_comp, _root_.map_add, aeval_X, _root_.map_one, add_comm] at he
    have hd := _root_.map_dvd (aeval (1 + t.val)) (cyclotomic.dvd_X_pow_sub_one (p ^ (n + 1)) O)
    rwa [he, zero_dvd_iff, _root_.map_sub, _root_.map_pow, aeval_X, _root_.map_one, sub_eq_zero] at hd
  · intro hd
    have hpow := dvd_pow_of_dvd_series hp (evalSeries (fun _ : Unit => t)) hk
      (z := 1) (by rwa [one_mul])
    rw [one_mul, show evalSeries (fun _ : Unit => t) (PowerSeries.X : PowerSeries O) =
      AdjoinRoot.root f from evalSeries_X _ ()] at hpow
    apply not_dvd_root_pow (a := (p : O)) (by rw [hp]; exact Ideal.mem_span_singleton_self _) hm hkf
    rwa [map_natCast]

#print axioms eventually_exists_cyclotomic
end TorsionFields.Geometry.Disk
