import Research.Geometry.DyadicPeriodArithmetic
import Research.Geometry.DyadicRays
import Research.Geometry.Dimension
import Research.Geometry.Coordinates

noncomputable section
namespace TorsionFields.Geometry.Dyadic
open IntermediateField

variable (Y : Model ℚ) (point : ℂˣ → Y.Pt ℂ) (hi : Function.Injective point)
  (ha : ∀ (a : Id ℚ) (z : ℂˣ), Y.act a (point z) = point (z ^ exponent (Ideal.absNorm a.val)))

include hi ha in
/-- A ray period eliminates the odd part of the order. Conversely the dyadic
congruence for `exponent` supplies a signed ray period. -/
theorem periodic_iff (z : ℂˣ) : Y.Periodic (point z) ↔ ∃ k : ℕ, (z : ℂ) ^ (2 ^ k) = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨N, hN, hr⟩ := exists_level m
    have he (r s : ℕ) (hr₀ : 0 < r) (hs₀ : 0 < s) (h : r ≡ s [MOD N]) :
        z ^ exponent r = z ^ exponent s := by
      obtain ⟨a, rfl⟩ := exists_ideal r hr₀
      obtain ⟨b, rfl⟩ := exists_ideal s hs₀
      apply hi
      rw [← ha, ← ha]
      exact hm a b (hr a b h)
    obtain ⟨k, hk⟩ := pow_two_eq_one_of_level hN he
    exact ⟨k, by rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := exists_modulus (2 ^ k) (Nat.two_pow_pos k)
    refine ⟨m, fun a b hab => ?_⟩
    rw [ha, ha]
    apply congrArg point
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_eq_pow_of_modEq (exponent_modEq_two_pow (hm a b hab)) hk

include hi ha in
/-- The orbit contains every positive odd power, and hence is finite only on torsion. -/
theorem finiteOrbit_iff (z : ℂˣ) : Y.FiniteOrbit (point z) ↔ IsOfFinOrder (z : ℂ) := by
  rw [Units.isOfFinOrder_val]
  constructor
  · intro h
    have hm (n : ℕ) : point (z ^ (2 * n + 1)) ∈ Set.range (fun a => Y.act a (point z)) := by
      obtain ⟨a, hnorm⟩ := exists_ideal (2 * n + 1) (Nat.succ_pos _)
      refine ⟨a, ?_⟩
      dsimp only
      rw [ha, hnorm, exponent_of_odd (show Odd (2 * n + 1) from ⟨n, rfl⟩)]
    obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hm h
    have hlt : 2 * a + 1 < 2 * b + 1 := by omega
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [pow_sub z hlt.le, hi he, mul_inv_cancel]
  · intro hz
    let f (k : Fin (orderOf z)) := point (z ^ k.val)
    apply (Set.finite_range f).subset
    rintro _ ⟨a, rfl⟩
    let n := exponent (Ideal.absNorm a.val)
    refine ⟨⟨n % orderOf z, Nat.mod_lt n hz.orderOf_pos⟩, ?_⟩
    change point (z ^ (n % orderOf z)) = Y.act a (point z)
    rw [pow_mod_orderOf, ha]

variable (hs : Function.Surjective point)
  (hfield : ∀ z, Y.pointField (point z) = ℚ⟮(z : ℂ)⟯)

include hs hfield in
private lemma fieldOf_eq (P : Y.Pt ℂ → Prop) (S : Set ℂ)
    (hp : ∀ z : ℂˣ, P (point z) ↔ (z : ℂ) ∈ S)
    (ht : ∀ z ∈ S, IsOfFinOrder z) : Y.fieldOf P = adjoin ℚ S := by
  apply le_antisymm
  · apply (Y.fieldOf_le_iff P _).mpr
    intro Q _ hQ
    obtain ⟨z, rfl⟩ := hs Q
    rw [hfield, adjoin_simple_le_iff]
    exact subset_adjoin ℚ S ((hp z).mp hQ)
  · apply adjoin_le_iff.mpr
    intro z hz
    have h := ht z hz
    let u := Units.mk0 z h.isUnit.ne_zero
    have hd : Y.Defined (point u) := by
      rw [Y.defined_iff, hfield]
      apply adjoin.finiteDimensional
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
      apply IsIntegral.of_pow hn
      change IsIntegral ℚ (z ^ n)
      rw [he]
      exact isIntegral_one
    have hl := (Y.fieldOf_le_iff P _).mp le_rfl _ hd ((hp u).mpr hz)
    rw [hfield, adjoin_simple_le_iff] at hl
    exact hl

include hi ha hs hfield in
theorem periodicField_eq : Y.periodicField = adjoin ℚ {z : ℂ | ∃ k : ℕ, z ^ (2 ^ k) = 1} := by
  apply fieldOf_eq Y point hs hfield Y.Periodic _ (periodic_iff Y point hi ha)
  rintro z ⟨k, hk⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.two_pow_pos k, hk⟩

include hi ha hs hfield in
theorem finiteField_eq : Y.finiteField = fullCyclotomic ℚ :=
  fieldOf_eq Y point hs hfield Y.FiniteOrbit _ (finiteOrbit_iff Y point hi ha) (fun _ hz => hz)

#print axioms periodic_iff
#print axioms finiteOrbit_iff
#print axioms periodicField_eq
#print axioms finiteField_eq
end TorsionFields.Geometry.Dyadic
