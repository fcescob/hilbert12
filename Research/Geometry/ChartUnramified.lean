import Research.Geometry.DiskChartPoint
import Research.Geometry.StalkFinite
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Unramifiedness on the generic part of a completed residue disk. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum ReturnComparison

section Algebra

/-- Localizing the base as well as the source gives the usual local-ring criterion. -/
theorem localRingHom_formallyUnramified_iff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Ideal S) [P.IsPrime] :
    (Localization.localRingHom (P.comap f) P f rfl).FormallyUnramified ↔
      letI := f.toAlgebra
      Algebra.IsUnramifiedAt R P := by
  let := f.toAlgebra
  have he : (Localization.localRingHom (P.comap f) P f rfl).comp
      (algebraMap R (Localization.AtPrime (P.comap f))) = algebraMap R (Localization.AtPrime P) :=
    RingHom.ext (Localization.localRingHom_to_map _ _ f rfl)
  rw [Algebra.IsUnramifiedAt, ← RingHom.formallyUnramified_algebraMap, ← he]
  exact ⟨fun h => .comp (RingHom.formallyUnramified_algebraMap.mpr inferInstance) h, .of_comp⟩

/-- Base change preserves unramifiedness at a source prime. First base change
`B` localized at the contracted prime, then localize further at `P`. -/
theorem isUnramifiedAt_pushout {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D] [h : Algebra.IsPushout A C B D]
    (P : Ideal D) [P.IsPrime]
    (he : Algebra.IsUnramifiedAt A (P.comap (algebraMap B D))) :
    Algebra.IsUnramifiedAt C P := by
  let M := (P.comap (algebraMap B D)).primeCompl
  let N := Algebra.algebraMapSubmonoid D M
  let E := Localization N
  have : IsScalarTower A (Localization M) E := .to₁₃₄ A B _ _
  have : IsScalarTower A C E := .to₁₂₄ A C D E
  have : Algebra.IsPushout A B C D := h.symm
  have : Algebra.IsPushout A C (Localization M) E := by
    rw [Algebra.IsPushout.comm, Algebra.IsPushout.comp_iff A B C D, Algebra.IsPushout.comm]
    exact Algebra.isPushout_of_isLocalization M _ _ _
  have : Algebra.FormallyUnramified A (Localization M) := he
  have : Algebra.FormallyUnramified C E :=
    .of_equiv (Algebra.IsPushout.equiv A C (Localization M) E)
  have hn : N ≤ P.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  let L := Localization.AtPrime P
  let : Algebra E L := IsLocalization.localizationAlgebraOfSubmonoidLe E L _ _ hn
  have : IsScalarTower D E L := IsLocalization.localization_isScalarTower_of_submonoid_le E L _ _ hn
  have : IsScalarTower C E L := .to₁₃₄ C D E L
  have := IsLocalization.isLocalization_of_submonoid_le E L _ _ hn
  have : Algebra.FormallyUnramified E L := .of_isLocalization (P.primeCompl.map (algebraMap D E))
  exact Algebra.FormallyUnramified.comp C E L

universe u
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsNoetherianRing R] {f : R →+* S} [IsLocalHom f]
local notation "R̂" => AdicCompletion (maximalIdeal R) R
local notation "Ŝ" => AdicCompletion (maximalIdeal S) S

/-- Completion of a finite local homomorphism is unramified at every prime
above a prime where the original local homomorphism is unramified. -/
theorem map_formallyUnramified (hf : f.Finite) (P : Ideal Ŝ) [P.IsPrime]
    (he : let q := P.comap (algebraMap S Ŝ)
          (Localization.localRingHom (q.comap f) q f rfl).FormallyUnramified) :
    (Localization.localRingHom (P.comap (map f)) P (map f) rfl).FormallyUnramified := by
  let := f.toAlgebra
  let := (map f).toAlgebra
  have : IsScalarTower R S Ŝ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R R̂ Ŝ := .of_algebraMap_eq fun a => (map_algebraMap f a).symm
  have := map_isPushout hf
  apply (localRingHom_formallyUnramified_iff _ P).mpr
  exact isUnramifiedAt_pushout (A := R) (B := S) (C := R̂) P
    ((localRingHom_formallyUnramified_iff f _).mp he)

end Algebra

section Scheme
variable {X Y : Scheme.{0}}

/-- The scheme and algebra formulations at a source prime agree. -/
theorem stalkMap_sp_formallyUnramified_iff {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (P : PrimeSpectrum B) :
    ((sp f).stalkMap P).hom.FormallyUnramified ↔
      (Localization.localRingHom (P.asIdeal.comap f) P.asIdeal f rfl).FormallyUnramified :=
  RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom f) P)

/-- For an equivariant map surjective on stalks, unramifiedness of the ambient
endomorphism implies unramifiedness of the induced endomorphism. -/
private theorem formallyUnramified_of_square (i : X ⟶ Y) [SurjectiveOnStalks i]
    (f : X ⟶ X) (g : Y ⟶ Y) (e : f ≫ i = i ≫ g) (x : X)
    (h : (g.stalkMap (i x)).hom.FormallyUnramified) : (f.stalkMap x).hom.FormallyUnramified := by
  suffices hh : ((f ≫ i).stalkMap x).hom.FormallyUnramified by
    rw [Scheme.Hom.stalkMap_comp] at hh
    exact RingHom.FormallyUnramified.of_comp (f := (i.stalkMap (f x)).hom) hh
  rw [e, Scheme.Hom.stalkMap_comp]
  exact h.comp (g := (i.stalkMap x).hom) (.of_surjective (i.stalkMap_surjective x))

/-- Restrict to the generizations of `y` using the canonical map from the
spectrum of the local ring. No finiteness assumption is needed at this step. -/
theorem loop_formallyUnramified {u : X ⟶ X} {y : X} (hy : u y = y)
    (q : PrimeSpectrum (X.presheaf.stalk y))
    (h : (u.stalkMap (X.fromSpecStalk y q)).hom.FormallyUnramified) :
    (Localization.localRingHom (q.asIdeal.comap (loop u y hy)) q.asIdeal
      (loop u y hy) rfl).FormallyUnramified :=
  (stalkMap_sp_formallyUnramified_iff _ q).mp
    (formallyUnramified_of_square (X.fromSpecStalk y) _ u (loop_fromSpecStalk u y hy) q h)

end Scheme

namespace Chart
variable {O J : Type} [CommRing O] {X : Scheme.{0}} {π : X ⟶ Spec (.of O)} {y : X}
  (C : Chart π y J) {u : X ⟶ X}
local notation "A" => (X.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

/-- The ordinary spectrum of the series ring maps to the generizations of `y`. -/
def specMap : Spec (.of (MvPowerSeries J O)) ⟶ X :=
  sp C.ringEquiv.toRingHom ≫ sp j ≫ X.fromSpecStalk y

theorem specMap_specializes (P : PrimeSpectrum (MvPowerSeries J O)) : C.specMap P ⤳ y := by
  change C.specMap P ∈ {x | x ⤳ y}
  rw [← Scheme.range_fromSpecStalk]
  exact ⟨sp j (sp C.ringEquiv.toRingHom P), rfl⟩

theorem specMap_over : C.specMap ≫ π = sp MvPowerSeries.C := by
  rw [specMap, Category.assoc, Category.assoc, ← sp_stalkBase, ← sp_comp, ← sp_comp]
  exact congrArg sp (RingHom.ext C.apply_base)

/-- At each prime of the chart one only needs unramifiedness at the corresponding
scheme point. The singleton fiber ensures finiteness of the stalk endomorphism. -/
theorem coordEnd_stalkMap_formallyUnramified [IsNoetherianRing A] [IsFinite u]
    (hu : u ≫ π = π) (hy : u y = y) (hs : u ⁻¹' {y} = {y})
    (P : PrimeSpectrum (MvPowerSeries J O)) (h : (u.stalkMap (C.specMap P)).hom.FormallyUnramified) :
    ((sp (C.coordEnd hu hy).toRingHom).stalkMap P).hom.FormallyUnramified := by
  let i := sp C.ringEquiv.toRingHom
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ C.ringEquiv.surjective
  have he : sp (C.coordEnd hu hy).toRingHom ≫ i = i ≫ sp (map (loop u y hy)) := by
    unfold i
    rw [← sp_comp, ← sp_comp]
    apply congrArg sp
    apply RingHom.ext
    intro a
    change C.coordEnd hu hy (C.ringEquiv a) = _
    rw [coordEnd_apply, RingEquiv.symm_apply_apply]
    rfl
  apply formallyUnramified_of_square i _ _ he P
  apply (stalkMap_sp_formallyUnramified_iff _ (comap C.ringEquiv.toRingHom P)).mpr
  apply map_formallyUnramified (loop_finite u y hy hs)
  exact loop_formallyUnramified hy (comap j (comap C.ringEquiv.toRingHom P)) h

section Padic
variable {p : ℕ} [Fact p.Prime] {π : X ⟶ Spec (.of ℤ_[p])} (C : Chart π y J)

theorem specMap_generic (P : PrimeSpectrum (MvPowerSeries J ℤ_[p]))
    (hp : (p : MvPowerSeries J ℤ_[p]) ∉ P.asIdeal) :
    π (C.specMap P) = (⊥ : PrimeSpectrum ℤ_[p]) := by
  change (C.specMap ≫ π) P = _
  rw [specMap_over]
  apply PrimeSpectrum.ext
  change P.asIdeal.comap MvPowerSeries.C = ⊥
  by_contra hn
  have he := eq_maximalIdeal ((Ideal.comap_isPrime MvPowerSeries.C P.asIdeal).isMaximal hn)
  have hm : (p : ℤ_[p]) ∈ P.asIdeal.comap MvPowerSeries.C := by
    rw [he, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_comap, map_natCast] at hm
  exact hp hm

/-- An endomorphism unramified at the generic-fiber generizations of the center
induces a formally unramified local ring map at every series prime away from `p`. -/
theorem coordEnd_formallyUnramified [LocallyOfFiniteType π] [IsFinite u]
    (hu : u ≫ π = π) (hy : u y = y) (hs : u ⁻¹' {y} = {y})
    (h : ∀ x : X, x ⤳ y → π x = (⊥ : PrimeSpectrum ℤ_[p]) →
      (u.stalkMap x).hom.FormallyUnramified)
    (P : Ideal (MvPowerSeries J ℤ_[p])) [P.IsPrime] (hp : (p : MvPowerSeries J ℤ_[p]) ∉ P) :
    (Localization.localRingHom (P.comap (C.coordEnd hu hy).toRingHom) P
      (C.coordEnd hu hy).toRingHom rfl).FormallyUnramified := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let Q : PrimeSpectrum (MvPowerSeries J ℤ_[p]) := ⟨P, inferInstance⟩
  exact (stalkMap_sp_formallyUnramified_iff _ Q).mp
    (C.coordEnd_stalkMap_formallyUnramified hu hy hs Q
      (h _ (C.specMap_specializes Q) (C.specMap_generic Q hp)))

end Padic
end Chart

#print axioms localRingHom_formallyUnramified_iff
#print axioms isUnramifiedAt_pushout
#print axioms map_formallyUnramified
#print axioms loop_formallyUnramified
#print axioms Chart.coordEnd_stalkMap_formallyUnramified
#print axioms Chart.specMap_generic
#print axioms Chart.coordEnd_formallyUnramified
end TorsionFields.Geometry.Disk
