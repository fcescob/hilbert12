import Research.Geometry.DiffInverseTower
import Research.Geometry.FirstOrderBase
import Research.Geometry.AnchorFrame

/-! Differential convergence at a rational block fixes the geometric
inverse towers of all returning primes in that block. The splitting field
used for a nonresonant frame can be larger than the witness for `DiffId`. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Hilbert12 Filter DiagonalKernel

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {Y : Model K} [IsProper Y.π] [IsReduced Y.X]
  {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)] {ℓ : Place ℚ} {v : Place K}
  {A : Level K → Id K} {P Q : Y.Pt ℂ}

/-- The nonresonant return may come from a different prime. Choose any
prolongation of `v` to the field of the frame, and use only that completion
from the first-order hypothesis. -/
theorem FirstOrder.eventually_act_of_tower {D : Type} [Field D] [NumberField D] [Algebra K D]
    {Z : Y.Pt D} (h : Y.FirstOrder Z ℓ A)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (hZ : Y.tangentPoint Z ∈ U)
    (hnr : Y.HasNonresonantReturn Z) (hv : finitePlaceBelow (K := ℚ) v = ℓ)
    (i : D →ₐ[K] ℂ) (hret : Y.Returns (Y.change i Z) v) (hQ : Q ∈ Y.tower (Y.change i Z) v) :
    ∀ᶠ k in atTop, Y.act (A k) Q = Q := by
  obtain ⟨J, _, _, B, b, d, hJ, hn⟩ := hnr
  obtain ⟨w, hw⟩ := exists_place_above D v
  have hwv : finitePlaceBelow (K := K) w = v := IsDedekindDomain.HeightOneSpectrum.ext hw.over.symm
  have hwℓ : finitePlaceBelow (K := ℚ) w = ℓ := by
    rw [← finitePlaceBelow_finitePlaceBelow (M := K), hwv, hv]
  have he := eventually_act_of_nonresonant_tower Z w hsurj hZ hw ((Y.returns_change i Z v).mp hret)
    B hJ hn (h.tendsto B ⟨w, hwℓ⟩) i (Q := Q) hQ
  filter_upwards [h.1, (Y.eventually_onReturns_iff Z A _).mp he] with k hk he'
  exact he' hk

/-- Every level of the prime tower is allowed, not just multiples of the
period at `P`. The tail may depend on the chosen geometric point `Q`. -/
theorem DiffId.eventually_act_of_tower (h : Y.DiffId P ℓ A)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
    (hP : Y.tangentPoint P ∈ U) (hv : finitePlaceBelow (K := ℚ) v = ℓ)
    (hret : Y.Returns P v) (hQ : Q ∈ Y.tower P v) :
    ∀ᶠ k in atTop, Y.act (A k) Q = Q := by
  obtain ⟨D, _, _, _, i, Z, rfl, hZ⟩ := h
  rw [Y.tangentPoint_change] at hP
  obtain ⟨E, _, _, _, _, j, t, ht, hnr⟩ :=
    he.exists_hasNonresonantReturn i (Y.finiteOrbit_of_returns hret) hP
  have hx : Y.change t (Y.change j Z) = Y.change i Z := by rw [← Y.change_comp, ht]
  exact (hZ.change j).eventually_act_of_tower hsurj (by rwa [Y.tangentPoint_change]) hnr hv t
    (by rwa [hx]) (by rwa [hx])

/-- Synchronized form, with one prime power returning `P` and carrying
`Q` to it. -/
theorem DiffId.eventually_act_of_inverse (h : Y.DiffId P ℓ A)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
    (hP : Y.tangentPoint P ∈ U) (hv : finitePlaceBelow (K := ℚ) v = ℓ)
    {r : ℕ} (hr : 0 < r) (hfix : Y.act (primeId v ^ r) P = P) (hQ : Y.act (primeId v ^ r) Q = P) :
    ∀ᶠ k in atTop, Y.act (A k) Q = Q :=
  h.eventually_act_of_tower hsurj he hP hv ⟨r, hr, hfix⟩ ⟨r, hQ⟩

#print axioms FirstOrder.eventually_act_of_tower
#print axioms DiffId.eventually_act_of_tower
#print axioms DiffId.eventually_act_of_inverse
end TorsionFields.Geometry.Model
