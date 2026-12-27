import Research.Geometry.BranchAtPlace
import Research.Geometry.TangentDiskLimit

/-! Generization from a section's closed point to its point in the generic fiber. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing PrimeSpectrum
open ReturnComparison

namespace Disk
variable {X S : Scheme.{0}} {x : S} {y : X} (i : S ⟶ X)
  (q : PrimeSpectrum (X.presheaf.stalk y))
local notation "R" => (X.presheaf.stalk y)
local notation "B" => (S.presheaf.stalk x)
local notation "L" => Localization.AtPrime q.asIdeal

/-- Restrict a germ at `y` by first generizing, then pulling back to the chart. -/
def stalkRestriction (h : i x ⤳ y) : R →+* B :=
  (X.presheaf.stalkSpecializes h ≫ i.stalkMap x).hom

theorem sp_stalkRestriction (h : i x ⤳ y) :
    sp (stalkRestriction i h) ≫ X.fromSpecStalk y = S.fromSpecStalk x ≫ i := by
  rw [stalkRestriction, sp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The stalk on the open chart is the localization at `q`. For the inverse,
`Spec R_q` lies in the chart since its closed point does. -/
theorem stalkRestriction_isLocalization [IsOpenImmersion i] (h : i x ⤳ y)
    (hq : X.fromSpecStalk y q = i x) :
    letI := (stalkRestriction i h).toAlgebra
    IsLocalization.AtPrime B q.asIdeal := by
  let T := stalkRestriction i h
  let j := algebraMap R L
  have hT : sp T ≫ X.fromSpecStalk y = S.fromSpecStalk x ≫ i := sp_stalkRestriction i h
  have hqT : comap T (closedPoint B) = q := by
    apply (X.fromSpecStalk y).isEmbedding.injective
    change (sp T ≫ X.fromSpecStalk y) (closedPoint B) = _
    rw [hT, hq]
    exact congrArg i Scheme.fromSpecStalk_closedPoint
  have hu (a : q.asIdeal.primeCompl) : IsUnit (T a.val) := by
    rw [← notMem_maximalIdeal, ← Ideal.mem_comap]
    exact (show (maximalIdeal B).comap T = q.asIdeal from congrArg asIdeal hqT).symm ▸ a.property
  let l : L →+* B := IsLocalization.lift hu
  have hl : l.comp j = T := IsLocalization.lift_comp hu
  let f := sp j ≫ X.fromSpecStalk y
  have hf : f (closedPoint L) = i x := by
    have hj : comap j (closedPoint L) = q := PrimeSpectrum.ext
      (IsLocalization.AtPrime.under_maximalIdeal L q.asIdeal)
    exact (congrArg (X.fromSpecStalk y) hj).trans hq
  have hr : Set.range f ⊆ Set.range i := Set.range_subset_iff.mpr fun t =>
    ((specializes_closedPoint t).map f.continuous).mem_open (IsOpenImmersion.isOpen_range i)
      ⟨x, hf.symm⟩
  let g := IsOpenImmersion.lift i f hr
  have hg : g ≫ i = f := IsOpenImmersion.lift_fac ..
  have hx : g (closedPoint L) = x := i.isOpenEmbedding.injective
    ((congrArg (fun m : Spec (.of L) ⟶ X => m (closedPoint L)) hg).trans hf)
  let k := sectionEval g x hx
  have hk : k.comp T = j := by
    apply sp_inj
    rw [← cancel_mono (X.fromSpecStalk y), sp_comp, Category.assoc, hT, ← Category.assoc,
      show sp k ≫ S.fromSpecStalk x = g from sp_sectionEval hx, hg]
  have hlk : l.comp k = RingHom.id B := by
    apply sp_inj
    rw [← cancel_mono (S.fromSpecStalk x ≫ i), ← hT, ← Category.assoc, ← Category.assoc,
      ← sp_comp, ← sp_comp, RingHom.comp_assoc, hk, hl, RingHom.id_comp]
  have hkl : k.comp l = RingHom.id L := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    rw [RingHom.comp_assoc, RingHom.id_comp]
    change k.comp (l.comp j) = j
    rw [hl, hk]
  let := T.toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom l k hlk hkl)
      (fun a => RingHom.congr_fun hl a))

end Disk

namespace Model
open Disk
variable {K O F : Type} [Field K] [NumberField K] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
  (Y : Model K) {Z : Y.Pt F} {g : Spec (.of O) ⟶ Base K} {z : Spec (.of O) ⟶ pullback Y.π g}
  (hg : sp (algebraMap O F) ≫ g = genericMap K F)
  (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
  (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)

local notation "X" => (pullback Y.π g)
local notation "S" => (Y.geometricFiber F)
local notation "y" => (z (closedPoint O))
local notation "x" => (Y.geometricPoint Z)
local notation "q" => (sectionPrime z y rfl)
local notation "L" => Localization.AtPrime (PrimeSpectrum.asIdeal q)
local notation "ξ" => (Y.chartInclusion hg)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
include hz hZ in
theorem geometricSection_chartInclusion : Y.geometricSection Z ≫ ξ = sp (algebraMap O F) ≫ z := by
  apply pullback.hom_ext
  · rw [Category.assoc, Y.chartInclusion_fst, Category.assoc, hZ]
    exact pullback.lift_fst ..
  · rw [Category.assoc, Y.chartInclusion_snd, ← Category.assoc, geometricSection,
      pullback.lift_snd, Category.id_comp, Category.assoc, hz, Category.comp_id]

include hz hZ in
theorem sectionPrime_chartInclusion : (X).fromSpecStalk y q = ξ x := by
  have h := congrArg (fun m : Spec (.of F) ⟶ X => m (closedPoint F))
    (Y.geometricSection_chartInclusion hg hz hZ)
  have hb : sp (algebraMap O F) (closedPoint F) = (⊥ : PrimeSpectrum O) := by
    rw [Subsingleton.elim (closedPoint F) (⊥ : PrimeSpectrum F)]
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F))
  change ξ x = z (sp (algebraMap O F) (closedPoint F)) at h
  rw [hb] at h
  exact (congrArg (fun m : Spec (.of O) ⟶ X => m (⊥ : PrimeSpectrum O))
    (sp_sectionEval (z := z) rfl)).trans h.symm

/-- The restriction from integral germs to germs in the generic fiber. -/
def jetRestriction : (X).presheaf.stalk y →+* (S).presheaf.stalk x :=
  stalkRestriction ξ (by
    rw [← Y.sectionPrime_chartInclusion hg hz hZ]
    have h : (X).fromSpecStalk y q ∈ Set.range ((X).fromSpecStalk y) := Set.mem_range_self q
    rw [Scheme.range_fromSpecStalk] at h
    exact h)

theorem sp_jetRestriction :
    sp (Y.jetRestriction hg hz hZ) ≫ (X).fromSpecStalk y = (S).fromSpecStalk x ≫ ξ :=
  sp_stalkRestriction _ _

theorem jetRestriction_isLocalization :
    letI := (Y.jetRestriction hg hz hZ).toAlgebra
    IsLocalization.AtPrime ((S).presheaf.stalk x) (q).asIdeal := by
  have := Y.chartInclusion_open hg
  exact stalkRestriction_isLocalization ξ q _ (Y.sectionPrime_chartInclusion hg hz hZ)

/-- The actual local ring of the horizontal point, not its completion. -/
def jetRestrictionEquiv : L ≃+* (S).presheaf.stalk x := by
  let := (Y.jetRestriction hg hz hZ).toAlgebra
  have := Y.jetRestriction_isLocalization hg hz hZ
  exact (IsLocalization.algEquiv (q).asIdeal.primeCompl L ((S).presheaf.stalk x)).toRingEquiv

@[simp] theorem jetRestrictionEquiv_algebraMap (r : (X).presheaf.stalk y) :
    Y.jetRestrictionEquiv hg hz hZ (algebraMap ((X).presheaf.stalk y) L r) =
      Y.jetRestriction hg hz hZ r := by
  let := (Y.jetRestriction hg hz hZ).toAlgebra
  have := Y.jetRestriction_isLocalization hg hz hZ
  exact (IsLocalization.algEquiv (q).asIdeal.primeCompl L ((S).presheaf.stalk x)).commutes r

theorem jetRestriction_base :
    (Y.jetRestriction hg hz hZ).comp (stalkBase (pullback.snd Y.π g) y) =
      (stalkBase (pullback.snd Y.π (genericMap K F)) x).comp (algebraMap O F) := by
  apply sp_inj
  rw [sp_comp, sp_stalkBase, ← Category.assoc, sp_jetRestriction, Category.assoc,
    Y.chartInclusion_snd, sp_comp, sp_stalkBase, Category.assoc]

theorem jetRestriction_loop (a : Id K) (hza : z ≫ Y.baseEnd g a = z) (ha : Y.act a Z = Z) :
    (Y.jetRestriction hg hz hZ).comp (loop (Y.baseEnd g a) y (fixed_reduction hza rfl)) =
      (loop (Y.geometricEnd F a) x (by rw [← Y.geometricPoint_act, ha])).comp
        (Y.jetRestriction hg hz hZ) := by
  apply sp_inj
  rw [← cancel_mono ((X).fromSpecStalk y), sp_comp, sp_comp, Category.assoc,
    loop_fromSpecStalk, ← Category.assoc, sp_jetRestriction, Category.assoc,
    Category.assoc, sp_jetRestriction, loop_fromSpecStalk_assoc, Y.chartInclusion_comm]

theorem jetRestrictionEquiv_loop (a : Id K) (hza : z ≫ Y.baseEnd g a = z)
    (ha : Y.act a Z = Z) (t : L) :
    Y.jetRestrictionEquiv hg hz hZ (Localization.localRingHom (q).asIdeal (q).asIdeal
      (loop (Y.baseEnd g a) y (fixed_reduction hza rfl))
      (congrArg asIdeal (sectionPrime_fixed hza rfl (fixed_reduction hza rfl)).symm) t) =
    loop (Y.geometricEnd F a) x (by rw [← Y.geometricPoint_act, ha])
      (Y.jetRestrictionEquiv hg hz hZ t) := by
  let e := (Y.jetRestrictionEquiv hg hz hZ).toRingHom
  let f := Localization.localRingHom (q).asIdeal (q).asIdeal
    (loop (Y.baseEnd g a) y (fixed_reduction hza rfl))
    (congrArg asIdeal (sectionPrime_fixed hza rfl (fixed_reduction hza rfl)).symm)
  let u := loop (Y.geometricEnd F a) x (by rw [← Y.geometricPoint_act, ha])
  suffices e.comp f = u.comp e from RingHom.congr_fun this t
  apply IsLocalization.ringHom_ext (q).asIdeal.primeCompl
  apply RingHom.ext
  intro r
  change Y.jetRestrictionEquiv hg hz hZ (f (algebraMap ((X).presheaf.stalk y) L r)) =
    u (Y.jetRestrictionEquiv hg hz hZ (algebraMap ((X).presheaf.stalk y) L r))
  have hf : f (algebraMap ((X).presheaf.stalk y) L r) =
      algebraMap ((X).presheaf.stalk y) L (loop (Y.baseEnd g a) y (fixed_reduction hza rfl) r) :=
    Localization.localRingHom_to_map _ _ _ _ _
  rw [hf, jetRestrictionEquiv_algebraMap, jetRestrictionEquiv_algebraMap]
  exact RingHom.congr_fun (Y.jetRestriction_loop hg hz hZ a hza ha) r

#print axioms jetRestriction_isLocalization
#print axioms jetRestrictionEquiv
#print axioms jetRestriction_base
#print axioms jetRestriction_loop
#print axioms jetRestrictionEquiv_loop
end Model
end TorsionFields.Geometry
