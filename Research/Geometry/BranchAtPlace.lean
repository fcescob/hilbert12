import Research.Geometry.BranchClosedEnd
import Research.Geometry.StableImage
import Lib.Shimura.WeakNeron.Group.LocalPoints

/-! The vertical argument at a prime of a number field extension. A power
of the Frobenius lift deals with the residue extension, including at a
ramified place. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReturnComparison VerticalBranch Disk CoprimeLifting
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace VerticalBranch
variable (w : Place L) {v : Place K}

abbrev valuationBase : Spec (CommRingCat.of (w.valuationSubringAtPrime L)) ⟶ Base K :=
  sp ((algebraMap (𝓞 L) (w.valuationSubringAtPrime L)).comp (algebraMap (𝓞 K) (𝓞 L)))

lemma valuationBase_generic : sp (algebraMap (w.valuationSubringAtPrime L) L) ≫
    valuationBase (K := K) w = genericMap K L := by
  rw [valuationBase,← sp_comp]
  rfl

omit [NumberField K] in
lemma valuationBase_center (hw : w.asIdeal.LiesOver v.asIdeal) :
    valuationBase w (closedPoint (w.valuationSubringAtPrime L)) = ⟨v.asIdeal,inferInstance⟩ := by
  apply PrimeSpectrum.ext
  change (Ideal.under (𝓞 L) (maximalIdeal (w.valuationSubringAtPrime L))).under (𝓞 K) = v.asIdeal
  rw [IsLocalization.AtPrime.under_maximalIdeal _ w.asIdeal,← hw.over]

lemma valuationBase_card (hw : w.asIdeal.LiesOver v.asIdeal) :
    Nat.card (ResidueField (w.valuationSubringAtPrime L)) = norm v ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
    (w.valuationSubringAtPrime L)).symm.toEquiv).trans
    (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
end VerticalBranch

namespace Model
variable (Y : Model K)

section Chart
variable {O : Type} [CommRing O] [Algebra O L]
  {b : Spec (CommRingCat.of O) ⟶ Base K} (hb : sp (algebraMap O L) ≫ b = genericMap K L)

/-- The comparison from the generic fibre into the arithmetic base change. -/
def chartInclusion (hb : sp (algebraMap O L) ≫ b = genericMap K L) :
    Y.geometricFiber L ⟶ pullback Y.π b :=
  pullback.lift (pullback.fst Y.π (genericMap K L))
    (pullback.snd Y.π (genericMap K L) ≫ sp (algebraMap O L))
    (by rw [Category.assoc,hb,pullback.condition])

omit [NumberField L]
@[reassoc (attr := simp)]
lemma chartInclusion_fst : Y.chartInclusion hb ≫ pullback.fst _ _ =
    pullback.fst Y.π (genericMap K L) := pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma chartInclusion_snd : Y.chartInclusion hb ≫ pullback.snd _ _ =
    pullback.snd Y.π (genericMap K L) ≫ sp (algebraMap O L) := pullback.lift_snd ..

lemma chartInclusion_comm (a : Id K) :
    Y.geometricEnd L a ≫ Y.chartInclusion hb = Y.chartInclusion hb ≫ Y.baseEnd b a := by
  apply pullback.hom_ext <;> simp [geometricEnd]

variable [IsDomain O] [IsFractionRing O L]
lemma chartInclusion_horizontal (t : Y.geometricFiber L) :
    pullback.snd Y.π b (Y.chartInclusion hb t) = (⊥ : PrimeSpectrum O) := by
  have h := congrArg (fun m : Y.geometricFiber L ⟶ Spec (CommRingCat.of O) => m t)
    (Y.chartInclusion_snd hb)
  refine h.trans (PrimeSpectrum.ext ?_)
  let x : PrimeSpectrum L := pullback.snd Y.π (genericMap K L) t
  have : x.asIdeal.IsPrime := x.isPrime
  change x.asIdeal.comap (algebraMap O L) = ⊥
  rw [Ideal.eq_bot_of_prime x.asIdeal,← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O L)

variable [IsDiscreteValuationRing O]
lemma chartInclusion_open : IsOpenImmersion (Y.chartInclusion hb) := by
  have hp : IsPullback (Y.chartInclusion hb) (pullback.snd Y.π (genericMap K L))
      (pullback.snd Y.π b) (sp (algebraMap O L)) := by
    apply IsPullback.of_right _ (Y.chartInclusion_snd hb) (.of_hasPullback Y.π b)
    rw [Y.chartInclusion_fst,hb]
    exact .of_hasPullback ..
  exact IsOpenImmersion.of_isPullback hp.flip
    (New.WeakNeron.LocalPoints.isOpenImmersion_spMap_of_isDiscreteValuationRing O L)
end Chart

variable [IsProper Y.π]

/-- A prime-power return on any horizontal subvariety, not just on a
component of maximum dimension. -/
theorem normalized_prime_expands (w : Place L) {v : Place K} (hw : w.asIdeal.LiesOver v.asIdeal)
    {r : ℕ} (hr : 0 < r) (hd : w.asIdeal.inertiaDeg (𝓞 K) ∣ r)
    {x : Y.geometricFiber L} (hx : Y.geometricEnd L (primeId v ^ r) x = x) :
    (∃ d : ℕ, degree (normalLift (onClosure (Y.geometricEnd L (primeId v ^ r)) hx)) =
      (norm v ^ r) ^ d) ∧ Expands (normalLift (onClosure (Y.geometricEnd L (primeId v ^ r)) hx)) := by
  let O := w.valuationSubringAtPrime L
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) w.ne_bot O
  let b := valuationBase (K := K) w
  have h := valuationBase_generic (K := K) w
  let j := Y.chartInclusion h
  have : IsOpenImmersion j := Y.chartInclusion_open h
  have hv := valuationBase_center w hw
  obtain ⟨p,hp⟩ := (IsPrincipalIdealRing.principal (maximalIdeal O)).principal
  have hF := baseEnd_reduces_of_closedPoint Y v b hv hp (valuationBase_card w hw) hd
  have := isFinite_prime_return (Y := Y) (j := 𝟙 _) (r := r)
    (f := Y.baseEnd b (primeId v ^ r)) hv (by simp)
  have := Y.isFinite_geometricEnd L (primeId v ^ r)
  have hq : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have he := normalized_closure_expands hF hp (one_lt_pow₀ hq hr.ne') j
    (Y.chartInclusion_horizontal h) (Y.chartInclusion_comm h _) hx (pullback.snd Y.π _)
  exact ⟨⟨_,he.1⟩,he.2⟩

#print axioms chartInclusion_open
#print axioms normalized_prime_expands
end Model
end TorsionFields.Geometry
