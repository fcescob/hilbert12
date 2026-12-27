import Research.Geometry.NormalBasinTransfer
import Research.Geometry.AnchorMoving
import Research.Geometry.DiffInverse
import Research.Geometry.DiffEtale

/-! Pointwise action of an integral block on the whole basin of a normalized
anchor. The exponent in the conclusion is the one at the anchor itself. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter DiagonalKernel

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.genericFiber} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)
  {b z q : Y.NormalPoint x} {g h : Id K} {ℓ : Place ℚ} {S : Set (Row K)}

/-- The arithmetic return exponent incorporates the power used to stabilize
the subvariety before normalization. -/
lemma normalPush_returnsAbove (hm : 0 < m) (hr : Y.NormalReturns fix (placesAbove K ℓ) z) :
    Y.ReturnsAbove (Y.normalPush z) ℓ := by
  intro v hv
  exact PoweredTerminal.project_return (Y.normalAction fix) Y Y.normalPush hm
    (Y.normalPush_normalAct fix) ((Y.normalReturns_iff fix _ _).mp hr v (mem_placesAbove.mpr hv))

variable [IsProper Y.π]

lemma normalPush_blockTest (hm : 0 < m) (hr : Y.NormalReturns fix (placesAbove K ℓ) z)
    (S : Set (Row K)) (N : ℕ) : Y.BlockTest S ℓ N (Y.normalPush z) := by
  refine BlockTest.dvd (e := 1) ?_ (one_dvd N)
  intro u hu M
  simpa only [pow_one] using (Y.normalPush_returnsAbove fix hm hr).eventually_act_block hu M

variable [IsReduced Y.X] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)] {u : _root_.IdeleGroup K}

/-- The placement of `q` is unrestricted. A new square in the good open is
used for each `q`, but the anchor, block and exponent are unchanged. -/
theorem eventually_act_of_normal_basin (hm : 0 < m)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
    (hd : Y.DensePrimeTrees fix b) (hg : Y.normalAct fix g z = b) (hh : Y.normalAct fix h q = b)
    (hZ : Y.tangentPoint (Y.normalPush z) ∈ U) (hr : Y.NormalReturns fix (placesAbove K ℓ) z)
    (hu : u ∈ blockKernel S ℓ) (M : MovingIdeals u) (N : ℕ)
    (hdiff : Y.DiffId (Y.normalPush z) ℓ (fun n => M.a n ^ N)) :
    ∀ᶠ n in atTop, Y.act (M.a n ^ N) (Y.normalPush q) = Y.normalPush q := by
  let A := fun n => M.a n ^ N
  let P := fun t => Y.FiniteOrbit t ∧ ∀ᶠ n in atTop, Y.act (A n) t = t
  refine (Y.normalBasin_transfer fix hm hd hg hh hZ hr P (fun t => Y.DiffId t ℓ A)
    hdiff ?_ ?_ ?_ ?_).2
  · intro t hret
    obtain ⟨v,hv⟩ := exists_place_above K ℓ
    have htv := Y.normalPush_returnsAbove fix hm hret v
      (IsDedekindDomain.HeightOneSpectrum.ext hv.over.symm)
    exact ⟨Y.finiteOrbit_of_returns htv, Y.normalPush_blockTest fix hm hret S N u hu M⟩
  · intro a t hP
    exact ⟨Y.finiteOrbit_act hP.1 a, hP.2.mono fun n hn => by rw [Y.act_comm, hn]⟩
  · intro a t hU ha hP
    exact he.diffId_act_iff a hU ha hP.1 hP.2
  · intro v hv r hpos t s hs heq hfix hP hD
    refine ⟨(Y.finiteOrbit_act_iff (primeId v ^ r) t).mp (heq.symm ▸ hP.1), ?_⟩
    exact hD.eventually_act_of_inverse hsurj he hs (mem_placesAbove.mp hv) hpos hfix heq

#print axioms normalPush_returnsAbove
#print axioms normalPush_blockTest
#print axioms eventually_act_of_normal_basin
end TorsionFields.Geometry.Model
