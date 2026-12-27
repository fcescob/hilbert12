import Research.Geometry.UnitSpectrumBase
import Research.Geometry.DiagonalFromUnits

/-! Characters with torsion values on global units are trivial on the connected
component of the identity in the Zariski closure. -/
noncomputable section
namespace TorsionFields.Geometry.UnitSpectrum
open NumberField PrimeSpectrum TorsionFields.Rigidity.CM
open scoped Classical

/-- The character values on units lie in the torsion of a single number field.
The order of their finite image therefore works for every unit at once. -/
private lemma common_power {K : Type} [Field K] [NumberField K] {n : Weights K}
    (hn : n ∈ rowLattice (allRows K)) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : (𝓞 K)ˣ, eval (coords u) (mon n) ^ d = 1 := by
  let χ := (principalWeight id n).comp RayClass.integralUnitToFieldUnit
  have : Finite χ.range := Set.finite_coe_iff.mpr
    (finite_principalWeight_units n ((mem_rowLattice_allRows_iff_isOfFinOrder n).mp hn))
  refine ⟨Nat.card χ.range, Nat.card_pos, fun u ↦ ?_⟩
  rw [eval_mon, ← Units.val_pow_eq_pow_val]
  exact congrArg (fun z : χ.range ↦ z.val.val) (pow_card_eq_one' (x := χ.rangeRestrict u))

/-- The two factors of `f ^ d - 1` cut out disjoint closed sets: the geometric
sum reduces to the nonzero scalar `d` wherever `f = 1`. -/
private lemma trivial_on_preconnected {R : Type} [CommRing R] [Algebra ℂ R]
    {s : Set (PrimeSpectrum R)} (hs : IsPreconnected s) {f : R} {d : ℕ} (hd : 0 < d)
    (hz : s ⊆ zeroLocus {f ^ d - 1}) (hone : (s ∩ zeroLocus {f - 1}).Nonempty) :
    s ⊆ zeroLocus {f - 1} := by
  rw [← mul_geom_sum, zeroLocus_singleton_mul] at hz
  intro x hx
  rcases hz hx with h | h
  · exact h
  obtain ⟨p, _, h₁, h₂⟩ := isPreconnected_closed_iff.mp hs _ _ (isClosed_zeroLocus _)
    (isClosed_zeroLocus _) hz hone ⟨x, hx, h⟩
  have he : Ideal.Quotient.mk p.asIdeal f = 1 := by
    rw [← map_one (Ideal.Quotient.mk p.asIdeal), Ideal.Quotient.eq]
    exact h₁ (Set.mem_singleton _)
  have hsum : Ideal.Quotient.mk p.asIdeal (∑ i ∈ Finset.range d, f ^ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h₂ (Set.mem_singleton _))
  have : CharZero (R ⧸ p.asIdeal) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (R ⧸ p.asIdeal)).injective
  exact False.elim ((Nat.cast_ne_zero.mpr hd.ne' : (d : R ⧸ p.asIdeal) ≠ 0)
    (by simpa [he] using hsum))

/-- Every equation in the integral row lattice holds on the identity component. -/
theorem identityComponent_subset (K : Type) [Field K] [NumberField K] :
    identityComponent K ⊆ zeroLocus (equations K : Set (Laurent K)) := by
  rw [equations, zeroLocus_span]
  intro x hx
  rw [mem_zeroLocus]
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨d, hd, he⟩ := common_power hn
  have hz : envelope K ⊆ zeroLocus {mon n ^ d - 1} := by
    refine closure_minimal ?_ (isClosed_zeroLocus _)
    rintro _ ⟨u, rfl⟩
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    change eval (coords u) (mon n ^ d - 1) = 0
    rw [map_sub, map_pow, he, map_one, sub_self]
  have hi : point (K := K) 1 ∈ zeroLocus {mon n - 1} := by
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    change eval (coords (1 : (𝓞 K)ˣ)) (mon n - 1) = 0
    rw [map_sub, eval_unit]
    simp
  have hp : point (K := K) 1 ∈ identityComponent K :=
    mem_connectedComponentIn (subset_closure (Set.mem_range_self _))
  have h := trivial_on_preconnected (s := identityComponent K) isPreconnected_connectedComponentIn
    hd ((connectedComponentIn_subset _ _).trans hz) ⟨_, hp, hi⟩
  exact h hx (Set.mem_singleton _)

#print axioms identityComponent_subset
end TorsionFields.Geometry.UnitSpectrum
