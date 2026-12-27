import Research.Geometry.VerticalBranch
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square

/-! Height under finite dominant maps, and ramification in towers of local rings. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting TopologicalSpace

section Affine

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Going down lifts every chain ending at the contracted prime. -/
lemma height_under_le_of_goingDown (A : Type*) [CommRing A] [Algebra A B]
    [Algebra.HasGoingDown A B] (Q : Ideal B) [Q.IsPrime] :
    (Q.under A).height ≤ Q.height := by
  let q : PrimeSpectrum B := ⟨Q, inferInstance⟩
  let p := PrimeSpectrum.comap (algebraMap A B) q
  change p.asIdeal.height ≤ q.asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  apply Order.height_le
  intro l hl
  have : Q.LiesOver l.last.asIdeal := by rw [hl]; exact Ideal.over_under Q
  obtain ⟨L, hlen, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  rw [← hlen, ← (show L.last = q from hlast)]
  exact Order.length_le_height_last

/-- Incomparability makes contraction strictly monotone on prime ideals. -/
lemma height_le_height_under_of_integral (A : Type*) [CommRing A] [Algebra A B]
    [Algebra.IsIntegral A B] (Q : Ideal B) [Q.IsPrime] :
    Q.height ≤ (Q.under A).height := by
  let q : PrimeSpectrum B := ⟨Q, inferInstance⟩
  let c := PrimeSpectrum.comap (algebraMap A B)
  have hc : StrictMono c := fun P P' h ↦
    Ideal.IsIntegral.under_lt_under (R := A) (I := P.asIdeal) (J := P'.asIdeal) h
  change q.asIdeal.height ≤ (c q).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono c hc q

lemma height_comap_eq_of_isIntegral [IsIntegrallyClosed A] [IsDomain B]
    (φ : A →+* B) (hi : Function.Injective φ) (hf : φ.IsIntegral)
    (Q : Ideal B) [Q.IsPrime] : (Q.comap φ).height = Q.height := by
  let := φ.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have : Algebra.IsIntegral A B := ⟨hf⟩
  exact le_antisymm (height_under_le_of_goingDown A Q) (height_le_height_under_of_integral A Q)

end Affine

section Points

variable {X Y : Scheme.{0}}

lemma heightOne_iff_coheight_eq_one [IsIntegral X] (x : X) :
    HeightOne x ↔ Order.coheight x = 1 := by
  have hmax (y : X) : IsMax y ↔ y = genericPoint X := by
    constructor
    · intro h
      have hy : y ⤳ genericPoint X := Scheme.le_iff_specializes.mp (h le_top)
      exact (hy.antisymm (genericPoint_specializes y)).eq
    · rintro rfl
      exact fun _ _ ↦ le_top
  have hle : Order.coheight x ≤ 1 ↔ ∀ y > x, y = genericPoint X := by
    simpa only [Nat.cast_one, Order.lt_one_iff, Order.coheight_eq_zero, hmax] using
      Order.coheight_le_coe_iff (x := x) (n := 1)
  rw [le_antisymm_iff, hle, Order.one_le_iff_ne_zero, Order.coheight_ne_zero, hmax]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun y hy ↦ (h y (Scheme.le_iff_specializes.mp hy.le)).resolve_right hy.ne', hne⟩
  · rintro ⟨h, hne⟩
    refine ⟨hne, fun y hy ↦ ?_⟩
    by_cases hxy : y ≤ x
    · exact Or.inr (hy.antisymm (Scheme.le_iff_specializes.mp hxy)).eq
    · exact Or.inl (h y (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hy) hxy))

lemma heightOne_iff_ringKrullDim_stalk_eq_one [IsIntegral X] (x : X) :
    HeightOne x ↔ ringKrullDim (X.presheaf.stalk x) = 1 := by
  rw [heightOne_iff_coheight_eq_one, ringKrullDim_stalk_eq_coheight, ← WithBot.coe_one,
    WithBot.coe_eq_coe]

lemma ringKrullDim_stalk_eq_height {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    ringKrullDim (X.presheaf.stalk x) = (hU.primeIdealOf x).asIdeal.height := by
  let := X.presheaf.algebra_section_stalk x
  have := hU.isLocalization_stalk x
  exact IsLocalization.AtPrime.ringKrullDim_eq_height _ _

lemma heightOne_iff_height_primeIdealOf [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) : HeightOne (x : X) ↔ (hU.primeIdealOf x).asIdeal.height = 1 := by
  rw [heightOne_iff_ringKrullDim_stalk_eq_one, ringKrullDim_stalk_eq_height hU x,
    ← WithBot.coe_one, WithBot.coe_eq_coe]

variable [IsIntegral X] [IsIntegral Y]

/-- Compute both dimensions on one affine chart and its full finite preimage.
The map on individual stalks need not itself be finite. -/
lemma ringKrullDim_stalk_map_eq (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) (x : X) :
    ringKrullDim (Y.presheaf.stalk (f x)) = ringKrullDim (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  have hV := hU.preimage f
  have hxV : x ∈ f ⁻¹ᵁ U := hx
  have : Nonempty U := ⟨⟨f x, hx⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hxV⟩⟩
  have := normal_sections hn hU
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have hc := IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU _ hV le_rfl hxV
  rw [Scheme.Hom.appLE_eq_app] at hc
  rw [ringKrullDim_stalk_eq_height hU ⟨f x, hx⟩,
    ringKrullDim_stalk_eq_height hV ⟨x, hxV⟩, ← hc, WithBot.coe_eq_coe]
  exact height_comap_eq_of_isIntegral (f.app U).hom (f.app_injective U)
    (f.finite_app U hU).to_isIntegral _

lemma heightOne_map_iff (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) (x : X) :
    HeightOne (f x) ↔ HeightOne x := by
  rw [heightOne_iff_ringKrullDim_stalk_eq_one, heightOne_iff_ringKrullDim_stalk_eq_one,
    ringKrullDim_stalk_map_eq f hn x]

end Points

section DVR

lemma isDiscreteValuationRing_of_ringKrullDim_eq_one (A : Type*) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] (h : ringKrullDim A = 1) :
    IsDiscreteValuationRing A := by
  have hnf : ¬ IsField A := fun hf ↦ one_ne_zero (h.symm.trans (ringKrullDim_eq_zero_of_isField hf))
  have hle : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [h, Nat.cast_one])
  have : IsDedekindDomain A :=
    { maximalOfPrime := fun {I} ↦ Ring.krullDimLE_one_iff_of_isPrime_bot.mp hle I }
  exact ⟨isField_iff_maximalIdeal_eq.not.mp hnf⟩

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

instance stalkDVR (x : X) [hx : Fact (HeightOne x)] [IsIntegrallyClosed (X.presheaf.stalk x)] :
    IsDiscreteValuationRing (X.presheaf.stalk x) :=
  isDiscreteValuationRing_of_ringKrullDim_eq_one _
    ((heightOne_iff_ringKrullDim_stalk_eq_one x).mp hx.out)

lemma HeightOne.isDiscreteValuationRing {x : X} (hx : HeightOne x)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have := hn x
  have : Fact (HeightOne x) := ⟨hx⟩
  infer_instance

end DVR

section Towers

/-- A proper subideal of the maximal ideal of a DVR is contained in its square. -/
lemma le_sq_of_lt_maximalIdeal {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {I : Ideal B} (h : I < maximalIdeal B) : I ≤ maximalIdeal B ^ 2 := by
  by_cases hI : I = ⊥
  · exact hI ▸ bot_le
  obtain ⟨n, rfl⟩ := exists_maximalIdeal_pow_eq_of_principal B inferInstance I hI
  match n with
  | 0 => simp [Ideal.one_eq_top] at h
  | 1 => simp at h
  | n + 2 => exact Ideal.pow_le_pow_right (Nat.le_add_left _ _)

/-- Only the middle and final local rings in the tower need be DVRs. -/
lemma map_maximalIdeal_comp_eq_iff {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsDomain B] [IsDomain C]
    [IsDiscreteValuationRing B] [IsDiscreteValuationRing C]
    (φ : A →+* B) (ψ : B →+* C) [IsLocalHom φ] [IsLocalHom ψ] :
    (maximalIdeal A).map (ψ.comp φ) = maximalIdeal C ↔
      (maximalIdeal B).map ψ = maximalIdeal C ∧ (maximalIdeal A).map φ = maximalIdeal B := by
  rw [← Ideal.map_map]
  constructor
  · intro h
    have hψ := le_antisymm (map_maximalIdeal_le ψ)
      (h.ge.trans (Ideal.map_mono (map_maximalIdeal_le φ)))
    refine ⟨hψ, eq_of_le_of_not_lt (map_maximalIdeal_le φ) fun hφ ↦ ?_⟩
    have hle := Ideal.map_mono (f := ψ) (le_sq_of_lt_maximalIdeal hφ)
    rw [h, Ideal.map_pow, hψ] at hle
    exact ((maximalIdeal_sq_lt_maximalIdeal C).mpr (IsDiscreteValuationRing.not_isField C)).not_ge hle
  · rintro ⟨hψ, hφ⟩
    rw [hφ, hψ]

variable {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

lemma clear_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] :
    Clear (f ≫ g) x ↔ Clear f x ∧ Clear g (f x) := by
  unfold Clear
  rw [Scheme.Hom.stalkMap_comp]
  exact map_maximalIdeal_comp_eq_iff (g.stalkMap (f x)).hom (f.stalkMap x).hom

lemma clear_comp_iff_of_heightOne [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (g : Y ⟶ Z)
    (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hnY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) {x : X} (hx : HeightOne x) :
    Clear (f ≫ g) x ↔ Clear f x ∧ Clear g (f x) := by
  have := hx.isDiscreteValuationRing hnX
  have := ((heightOne_map_iff f hnY x).mpr hx).isDiscreteValuationRing hnY
  exact clear_comp_iff f g x

end Towers
end TorsionFields.Geometry.VerticalBranch

#print axioms TorsionFields.Geometry.VerticalBranch.heightOne_map_iff
#print axioms TorsionFields.Geometry.VerticalBranch.HeightOne.isDiscreteValuationRing
#print axioms TorsionFields.Geometry.VerticalBranch.clear_comp_iff_of_heightOne
