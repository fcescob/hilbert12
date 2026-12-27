import Research.Geometry.ReturnComparisonLocal
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace ReturnComparison

variable (Y : Model K)

/-- Compare the two integral points by first comparing their reductions. -/
private lemma compare_integral {D : Type} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (v : Place K) (j : 𝓞 K →+* D) (hv : ∀ z ∈ v.asIdeal, j z ∈ maximalIdeal D)
    (Z : Spec (CommRingCat.of D) ⟶ Y.X) (hZ : Z ≫ Y.π = sp j)
    (a : Id K) (hret : Z ≫ Y.ψ (primeId v * a) = Z)
    (τ : D →+* D) (hτj : τ.comp j = j)
    (hτ : ∀ F : ResidueField D →+* ResidueField D, (∀ x, F x = x ^ norm v) →
      (residue D).comp τ = F.comp (residue D)) :
    Z ≫ Y.ψ (primeId v) = sp τ ≫ Z := by
  have hv' : v.asIdeal ≤ RingHom.ker ((residue D).comp j) := fun z hz =>
    (residue_eq_zero_iff _).mpr (hv z hz)
  obtain ⟨F, hF⟩ := exists_frobenius v _ hv'
  have hred : sp (residue D) ≫ Z ≫ Y.ψ (primeId v) = sp F ≫ sp (residue D) ≫ Z := by
    rw [← Category.assoc]
    exact Y.frobenius v _ _ hv' F hF (sp (residue D) ≫ Z)
      (by rw [Category.assoc, hZ, ← sp_comp])
  have hfix : (Z ≫ Y.ψ (primeId v)) (closedPoint D) = Z (closedPoint D) := by
    let y := closedPoint (ResidueField D)
    have h := congrArg (fun P : Spec (CommRingCat.of (ResidueField D)) ⟶ Y.X => P y) hred
    change (Z ≫ Y.ψ (primeId v)) (sp (residue D) y) = Z (sp (residue D) (sp F y)) at h
    rwa [Subsingleton.elim (sp F y) y, show sp (residue D) y = closedPoint D from
      comap_closedPoint (residue D)] at h
  apply equal_lifts (t := Y.ψ a) (Y.frobenius v) j hv
  · rw [Category.assoc, Y.over, hZ]
  · rw [Category.assoc, hZ, ← sp_comp, hτj]
  · rw [hred, ← Category.assoc, ← sp_comp, ← hτ F hF, sp_comp, Category.assoc]
  · rw [hfix]
    exact hfix
  · rw [← Y.mul, Category.assoc, Y.commute, ← Category.assoc, hret]
  · rw [← Y.mul, Category.assoc, hret]

variable [IsProper Y.π]

omit [NumberField L] in
/-- The extension is unique, so it inherits the return identity. -/
private lemma extend_return {D : Type} [CommRing D] [IsDomain D] [ValuationRing D]
    [Algebra D L] [IsFractionRing D L] (P : Y.Pt L) (j : 𝓞 K →+* D)
    (hj : (algebraMap D L).comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K))
    (b : Id K) (hp : Y.act b P = P) :
    ∃ Z : Spec (CommRingCat.of D) ⟶ Y.X, sp (algebraMap D L) ≫ Z = P.val ∧
      Z ≫ Y.π = sp j ∧ Z ≫ Y.ψ b = Z := by
  have hc : P.val ≫ Y.π = sp (algebraMap D L) ≫ sp j := by
    rw [P.property, ← sp_comp, hj]
    rfl
  let S : ValuativeCommSq Y.π := ⟨D, L, P.val, sp j, ⟨hc⟩⟩
  have hproper : IsProper Y.π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hproper
  have h : ValuativeCriterion Y.π := hproper.1.1.1
  obtain ⟨u⟩ := h S
  let Z : Spec (CommRingCat.of D) ⟶ Y.X := u.default.l
  have hl : sp (algebraMap D L) ≫ Z = P.val := u.default.fac_left
  have hr : Z ≫ Y.π = sp j := u.default.fac_right
  refine ⟨Z, hl, hr, ?_⟩
  have hl' : sp (algebraMap D L) ≫ Z ≫ Y.ψ b = P.val := by
    rw [← Category.assoc, hl]
    exact congrArg Subtype.val hp
  have hr' : (Z ≫ Y.ψ b) ≫ Y.π = sp j := by rw [Category.assoc, Y.over, hr]
  let l : S.commSq.LiftStruct := ⟨Z ≫ Y.ψ b, hl', hr'⟩
  exact congrArg CommSq.LiftStruct.l (u.uniq l)

omit [IsProper Y.π] in
/-- Work in the localization at `w`, with fraction field `L`. The congruence
on integers makes the Galois action extend to this local ring. -/
lemma compare_at_integral (P : Y.Pt L) (v : Place K) (w : Place L) (σ : Gal(L/K))
    (hσ : FrobAt v w σ) (a : Id K)
    (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra (𝓞 L) D] [IsLocalization.AtPrime D w.asIdeal] [Algebra D L]
    [IsScalarTower (𝓞 L) D L] [IsFractionRing D L]
    (Z : Spec (CommRingCat.of D) ⟶ Y.X) (hl : sp (algebraMap D L) ≫ Z = P.val)
    (hr : Z ≫ Y.π = sp ((algebraMap (𝓞 L) D).comp (algebraMap (𝓞 K) (𝓞 L))))
    (hret : Z ≫ Y.ψ (primeId v * a) = Z) :
    Y.act (primeId v) P = Y.change σ.toAlgHom P := by
  let i := algebraMap (𝓞 L) D
  let j := i.comp (algebraMap (𝓞 K) (𝓞 L))
  let k := algebraMap D L
  have hki : ∀ z, k (i z) = algebraMap (𝓞 L) L z := fun z =>
    (IsScalarTower.algebraMap_apply (𝓞 L) D L z).symm
  have hv : ∀ z ∈ v.asIdeal, j z ∈ maximalIdeal D := by
    have : w.asIdeal.LiesOver v.asIdeal := hσ.1
    intro z hz
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff D w.asIdeal _).mpr
      ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal z).mp hz)
  let σ₀ := MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) σ
  have hσ₀ : w.asIdeal.primeCompl ≤ w.asIdeal.primeCompl.comap σ₀ := by
    intro z hz h
    apply hz
    apply w.isPrime.mem_of_pow_mem (norm v)
    have h' := w.asIdeal.sub_mem (show σ • z ∈ w.asIdeal from h) (hσ.2 z)
    rwa [sub_sub_cancel] at h'
  let τ : D →+* D := IsLocalization.map D σ₀ hσ₀
  have hτ : ∀ z, τ (i z) = i (σ • z) := fun z => IsLocalization.map_eq hσ₀ z
  have hτj : τ.comp j = j := by
    refine RingHom.ext fun z => ?_
    change τ (i (algebraMap (𝓞 K) (𝓞 L) z)) = i _
    rw [hτ]
    exact congrArg i (IsFractionRing.injective (𝓞 L) L (σ.commutes (algebraMap (𝓞 K) K z)))
  have hkτ : k.comp τ = σ.toAlgHom.toRingHom.comp k := by
    apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    refine RingHom.ext fun z => ?_
    change k (τ (i z)) = σ (k (i z))
    rw [hτ, hki, hki]
    rfl
  have he : Z ≫ Y.ψ (primeId v) = sp τ ≫ Z := by
    apply compare_integral Y v j hv Z hr a hret τ hτj
    intro F hF
    apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    refine RingHom.ext fun z => ?_
    change residue D (τ (i z)) = F (residue D (i z))
    rw [hτ, hF, ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub,
      residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff D w.asIdeal _).mpr (hσ.2 z)
  apply Subtype.ext
  change P.val ≫ Y.ψ (primeId v) = sp σ.toAlgHom.toRingHom ≫ P.val
  rw [← hl, Category.assoc, he, ← Category.assoc, ← sp_comp, hkτ, sp_comp, Category.assoc]

end ReturnComparison

/-- At every finite place, a returning point on a proper model has the
prescribed arithmetic Frobenius action. No unramifiedness is needed. -/
theorem Model.compares_of_returns (Y : Model K) [IsProper Y.π] (P : Y.Pt L) (v : Place K) :
    Y.Returns P v → Y.Compares P v := by
  rintro ⟨n, hn, hp⟩ w σ hσ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at hp
  let D := Localization.subalgebra L w.asIdeal.primeCompl w.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) w.ne_bot D
  let j := (algebraMap (𝓞 L) D).comp (algebraMap (𝓞 K) (𝓞 L))
  have hj : (algebraMap D L).comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K) :=
    RingHom.ext fun z => (IsScalarTower.algebraMap_apply (𝓞 L) D L
      (algebraMap (𝓞 K) (𝓞 L) z)).symm
  obtain ⟨Z,hl,hr,hret⟩ := ReturnComparison.extend_return Y P j hj _ hp
  exact ReturnComparison.compare_at_integral Y P v w σ hσ _ D Z hl hr hret

#print axioms Model.compares_of_returns
end TorsionFields.Geometry
