import Research.Geometry.CMLieReduction
import Research.Geometry.Comparison
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Unramified.LocalRing

noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField IsLocalRing

/-- The extension of a prime to a local test ring through an unramified prime `q`
is the extension of `q` itself, not just an ideal with the same radical. -/
private theorem map_eq_of_unramified {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra A B] [Algebra.EssFiniteType A B] (p : Ideal A) [p.IsPrime]
    (q : Ideal B) [q.IsPrime] [q.LiesOver p] (hu : Algebra.IsUnramifiedAt A q)
    (i : B →+* D) (hi : ∀ b : q.primeCompl, IsUnit (i b)) :
    q.map i = p.map (i.comp (algebraMap A B)) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  let S := Localization.AtPrime q
  let j : S →+* D := IsLocalization.lift hi
  have hj : j.comp (algebraMap B S) = i := IsLocalization.lift_comp hi
  have he := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp hu).2
  rw [IsScalarTower.algebraMap_eq A B S, ← Ideal.map_map,
    ← Localization.AtPrime.map_eq_maximalIdeal] at he
  have h := congrArg (Ideal.map j) he.symm
  rw [Ideal.map_map (algebraMap B S) j, Ideal.map_map (algebraMap B S) j, hj, Ideal.map_map] at h
  exact h

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {v : Place K}
  {V : ValuationSubring ℂ}

/-- An arithmetic Frobenius on an unramified field of definition acts by the norm
power modulo the full extension of `v` to `V`, even if `V` is wildly ramified. -/
theorem evaluation_frob_of_unramified
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal)
    (x : V) {H : IntermediateField K ℂ} [NumberField H] [Normal K H] (hx : (x : ℂ) ∈ H)
    {δ : Gal(ℂ/K)} (hf : ∀ W : Place H, W.asIdeal.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal ∧ FrobAt v W (δ.restrictNormal H)) :
    ∃ y : V, (y : ℂ) = δ x ∧ y - x ^ norm v ∈ v.asIdeal.map (integerEmbedding V (algebraMap K ℂ)) := by
  let i := integerEmbedding V (algebraMap H ℂ)
  let r := (residue V).comp i
  have tower : i.comp (algebraMap (𝓞 K) (𝓞 H)) = integerEmbedding V (algebraMap K ℂ) :=
    RingHom.ext fun z ↦ Subtype.ext (IsScalarTower.algebraMap_apply K H ℂ (z : K)).symm
  have hover : (RingHom.ker r).LiesOver v.asIdeal := by
    constructor
    rw [← hv, ← tower]
    rfl
  let W : Place H := ⟨RingHom.ker r, RingHom.ker_isPrime r,
    Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (RingHom.ker r)⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have hW : W.asIdeal.LiesOver v.asIdeal := hover
  obtain ⟨hu, hσ⟩ := hf W hW
  have units (b : W.asIdeal.primeCompl) : IsUnit (i b) :=
    (residue_ne_zero_iff_isUnit _).mp b.property
  have hmap := map_eq_of_unramified v.asIdeal W.asIdeal hu i units
  rw [tower] at hmap
  -- A valuation-integral element of H admits a denominator outside the contracted prime.
  have hplace : New.IsPlaceOver V W := by
    intro z
    change V.valuation (i z : ℂ) < 1 ↔ residue V (i z) = 0
    rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
  let x₀ : H := ⟨x, hx⟩
  have hx₀ : W.valuation H x₀ ≤ 1 := hplace.isEquiv.le_one_iff_le_one.mp (V.valuation_le_one x)
  obtain ⟨a, b, hab⟩ := W.exists_primeCompl_mul_eq_of_integer x₀ hx₀
  have hxa : x * i b = i a := by
    have e := congrArg (algebraMap H ℂ) hab
    rw [map_mul] at e
    exact Subtype.ext e
  let σ := δ.restrictNormal H
  have hb : σ • b.val ∉ W.asIdeal := by
    intro hm
    apply b.property
    apply W.isPrime.mem_of_pow_mem (norm v)
    simpa only [σ, sub_sub_cancel] using W.asIdeal.sub_mem hm (hσ.2 b)
  have hB : IsUnit (i (σ • b.val)) := units ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hB.exists_right_inv
  let y := i (σ • a) * d
  have hy : y * i (σ • b.val) = i (σ • a) := by
    dsimp only [y]
    rw [mul_assoc, mul_comm d, hd, mul_one]
  refine ⟨y, ?_, ?_⟩
  · have he (z : 𝓞 H) : V.subtype (i (σ • z)) = δ (V.subtype (i z)) :=
      δ.restrictNormal_commutes H (z : H)
    change V.subtype y = δ (V.subtype x)
    apply (hB.map V.subtype).mul_right_cancel
    rw [← map_mul, hy, he, he, ← map_mul, ← map_mul, hxa]
  · let q := Ideal.Quotient.mk (v.asIdeal.map (integerEmbedding V (algebraMap K ℂ)))
    have hc (z : 𝓞 H) : q (i (σ • z)) = q (i z ^ norm v) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_pow, ← map_sub, ← hmap]
      exact Ideal.mem_map_of_mem i (hσ.2 z)
    apply Ideal.Quotient.eq.mp
    apply (hB.map q).mul_right_cancel
    rw [← map_mul, hy, hc, hc, ← map_mul, ← hxa, mul_pow]

#print axioms evaluation_frob_of_unramified

end TorsionFields.Geometry.CMModel
