import Research.Geometry.JetRestrictionBase
import Research.Geometry.JetFrameTangent

/-! Taylor coefficients on the generic fiber detect the localized jets of the integral section. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum

namespace Disk
open MvPowerSeries

lemma mem_maximalIdeal_pow_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (a : A) (n : ℕ) :
    a ∈ maximalIdeal A ^ n ↔ e a ∈ maximalIdeal B ^ n := by
  rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_bijective e e.bijective]

/-- The order criterion is independent of how the chart was obtained. -/
theorem mem_maximalIdeal_pow_iff_coeff {A F J : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Field F] [Finite J]
    (e : AdicCompletion (maximalIdeal A) A ≃+* MvPowerSeries J F) (a : A) (n : ℕ) :
    a ∈ maximalIdeal A ^ n ↔ ∀ d : J →₀ ℕ, d.degree < n →
      MvPowerSeries.coeff d (e (algebraMap A _ a)) = 0 := by
  let B := AdicCompletion (maximalIdeal A) A
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  have hm : a ∈ maximalIdeal A ^ n ↔ algebraMap A B a ∈ maximalIdeal B ^ n := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  rw [hm, mem_maximalIdeal_pow_ringEquiv e, series_maximalIdeal_eq, maximalIdeal_eq_bot,
    Ideal.map_bot, bot_sup_eq, mem_span_X_pow_iff, truncTotalAlgHom_apply,
    Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall_congr' fun d => forall_congr' fun hd => by rw [coeff_truncTotal _ hd]

end Disk

namespace Model
variable {K O F J : Type} [Field K] [NumberField K] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
  (Y : Model K) {Z : Y.Pt F} {g : Spec (.of O) ⟶ Base K} {z : Spec (.of O) ⟶ pullback Y.π g}
  (hg : sp (algebraMap O F) ≫ g = genericMap K F)
  (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
  (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)
  (C : Y.JetChart Z J)
local notation "y₀" => z (closedPoint O)
local notation "q₀" => sectionPrime z y₀ rfl
local notation "π₀" => pullback.snd Y.π (genericMap K F)
local notation "j₀" => algebraMap (Y.JetGerm Z) (AdicCompletion (maximalIdeal (Y.JetGerm Z)) (Y.JetGerm Z))

/-- Restrict integral germs to the generic point of the section, then expand
in the chosen coordinates of the generic fiber. -/
def jetRestrictionSeries : (pullback Y.π g).presheaf.stalk y₀ →+* MvPowerSeries J F :=
  (Y.jetTaylor Z C).comp (Y.jetRestriction hg hz hZ)

theorem jetRestrictionSeries_base :
    (Y.jetRestrictionSeries hg hz hZ C).comp (stalkBase (pullback.snd Y.π g) y₀) =
      MvPowerSeries.C.comp (algebraMap O F) := by
  rw [jetRestrictionSeries, RingHom.comp_assoc, Y.jetRestriction_base hg hz hZ]
  exact RingHom.ext fun a => C.apply_base (algebraMap O F a)

theorem jetRestrictionSeries_loop (a : Y.returnSubmonoid Z) (hza : z ≫ Y.baseEnd g a.val = z)
    (r : (pullback Y.π g).presheaf.stalk y₀) :
    Y.jetRestrictionSeries hg hz hZ C (loop (Y.baseEnd g a.val) y₀ (fixed_reduction hza rfl) r) =
      C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a)
        (Y.jetRestrictionSeries hg hz hZ C r) := by
  have h := RingHom.congr_fun (Y.jetRestriction_loop hg hz hZ a.val hza a.property) r
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  rw [jetRestrictionSeries, RingHom.comp_apply, h, Chart.coordEnd_apply]
  change C.ringEquiv (j₀ (loop (Y.geometricEnd F a.val) _ _ _)) =
    C.ringEquiv (Disk.map _ (C.ringEquiv.symm (C.ringEquiv (j₀ (Y.jetRestriction hg hz hZ r)))))
  rw [RingEquiv.symm_apply_apply, Disk.map_algebraMap]

/-- Localize before completing: the contraction on the left is the saturated
power at the horizontal prime, not the ordinary power of the section ideal. -/
theorem mem_genericJetIdeal_iff_coeff [Finite J] (n : ℕ)
    (r : (pullback Y.π g).presheaf.stalk y₀) :
    r ∈ genericJetIdeal q₀ n ↔ ∀ d : J →₀ ℕ, d.degree < n →
      MvPowerSeries.coeff d (Y.jetRestrictionSeries hg hz hZ C r) = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian π₀
  rw [genericJetIdeal, Ideal.mem_comap, mem_maximalIdeal_pow_ringEquiv (Y.jetRestrictionEquiv hg hz hZ),
    jetRestrictionEquiv_algebraMap]
  exact mem_maximalIdeal_pow_iff_coeff C.ringEquiv _ n

include hg hz hZ in
/-- All jet tests and all return identities use the very same expansion map. -/
theorem exists_jetRestriction [Finite J]
    (hfix : ∀ a : Y.returnSubmonoid Z, z ≫ Y.baseEnd g a.val = z) :
    ∃ φ : (pullback Y.π g).presheaf.stalk y₀ →+* MvPowerSeries J F,
      φ.comp (stalkBase (pullback.snd Y.π g) y₀) = MvPowerSeries.C.comp (algebraMap O F) ∧
      (∀ n r, r ∈ genericJetIdeal q₀ n ↔ ∀ d : J →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (φ r) = 0) ∧
      ∀ (a : Y.returnSubmonoid Z) r, φ (loop (Y.baseEnd g a.val) y₀ (fixed_reduction (hfix a) rfl) r) =
        C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a) (φ r) :=
  ⟨Y.jetRestrictionSeries hg hz hZ C, Y.jetRestrictionSeries_base hg hz hZ C,
    Y.mem_genericJetIdeal_iff_coeff hg hz hZ C, fun a => Y.jetRestrictionSeries_loop hg hz hZ C a (hfix a)⟩

#print axioms Disk.mem_maximalIdeal_pow_iff_coeff
#print axioms jetRestrictionSeries_base
#print axioms jetRestrictionSeries_loop
#print axioms mem_genericJetIdeal_iff_coeff
#print axioms exists_jetRestriction
end Model
end TorsionFields.Geometry
