import Research.Geometry.IdealIdeles
import Research.Geometry.PointFiber
import Research.Geometry.IdelicIndex

/-! Moving ideals act on each finite orbit by the prescribed idelic Artin
symbol, eventually and pointwise. One family works for all inverse towers. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IntermediateField Filter AlgebraicGeometry
open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open ClassFieldTheory.GlobalClassFieldComparison
open scoped Classical IsMulCommutative nonZeroDivisors TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] {u : IdeleGroup K}

namespace MovingIdeals
variable (M : MovingIdeals u)

/-- Every multiplicative property holding at almost all prime ideals holds
on the moving ideals from some level on. -/
lemma eventually_of_primes (Q : Id K → Prop) (h1 : Q 1)
    (hm : ∀ a b, Q a → Q b → Q (a*b)) (hp : ∀ᶠ v in cofinite, Q (primeId v)) :
    ∀ᶠ n in atTop, Q (M.a n) := by
  let S := {v : Place K | ¬ Q (primeId v)}
  have hf : S.Finite := hp
  filter_upwards [(eventually_all_finite hf).mpr fun v _ => M.eventually_avoids v] with n hn
  suffices ∀ a : Id K, (∀ v ∈ S, ¬ a.val ≤ v.asIdeal) → Q a from this (M.a n) hn
  intro a
  induction a using Id.induction with
  | one => exact fun _ => h1
  | step a v ih =>
    intro h
    exact hm _ _ (ih fun w hw he => h w hw (Ideal.mul_le_left.trans he))
      (not_not.mp (fun hv => h v hv Ideal.mul_le_right))

variable (E : Type) [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]

/-- The idèle error tends into the Artin kernel on every fixed finite layer.
At infinity use the narrow modulus, not convergence in the archimedean topology. -/
theorem eventually_globalArtin : ∀ᶠ n in atTop,
    globalArtinMonoidHom (L := E) (idealIdele K (M.a n)) = globalArtinMonoidHom (L := E) u := by
  let H := ideleClassNormConductorialSubgroup (K := K) (L := E)
  filter_upwards [eventually_ge_atTop H.fullConductor.finitePart] with n hn
  have hle : H.fullConductor ≤ RayClass.Modulus.narrowOfFinite n :=
    ⟨hn,fun _ _ => Finset.mem_univ _⟩
  let t := idealIdele K (M.a n) / u / IdeleGroup.principalIdele K (M.α n)
  have h : globalArtinMonoidHom (L := E) t = 1 := by
    rw [← globalIdeleClassArtinMonoidHom_mk,globalIdeleClassArtinMonoidHom_eq_one_iff]
    apply H.fullConductor_isDefiningModulus
    apply RayClass.Modulus.congruenceSubgroup_antitone hle
    exact Subgroup.mem_map.mpr ⟨t,Subgroup.mem_sup.mpr
      ⟨t,M.congruent n,1,Subgroup.one_mem _,mul_one _⟩,rfl⟩
  unfold t at h
  rwa [map_div,map_div,globalArtinMonoidHom_principalIdele,div_one,div_eq_one] at h

end MovingIdeals

variable [Algebra K ℂ]

theorem restrict_recK (σ : Gal(ℂ/K)) (hσ : σ.restrictNormal (KAb K) = recK K u)
    (E : IntermediateField K ℂ) [NumberField E] [IsAbelianGalois K E] :
    σ.restrictNormal E = (globalArtinMonoidHom (L := E) u)⁻¹ := by
  let j := inclusion (abelian_le_KAb E)
  let : Algebra E (KAb K) := j.toRingHom.toAlgebra
  let : IsScalarTower K E (KAb K) := .of_algebraMap_eq fun x => (j.commutes x).symm
  have hh : AlgEquiv.restrictNormalHom E (recK K u) = (globalArtinMonoidHom (L := E) u)⁻¹ := by
    change AlgEquiv.restrictNormalHom E ((infiniteGlobalArtinMonoidHom K (KAb K) u)⁻¹) = _
    rw [map_inv,restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower]
  rw [← hh,← hσ]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.restrictNormal_apply]
  exact (AlgEquiv.restrictNormal_apply (KAb K) σ (j x)).symm.trans
    (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (σ.restrictNormal (KAb K)) E x).symm)

namespace Model
variable (Y : Model K)

/-- No requirement that this ideal be prime, and the same approximation works
on any finitely many orbits simultaneously. Properness is not used. -/
theorem eventually_act (M : MovingIdeals u) (σ : Gal(ℂ/K))
    (hσ : σ.restrictNormal (KAb K) = recK K u) {P : Y.Pt ℂ} (hd : Y.Defined P) (hP : Y.FiniteOrbit P) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = Y.change σ.toAlgHom P := by
  let E := Y.pointField P
  have he : FiniteDimensional K E := (Y.defined_iff P).mp hd
  have hE : NumberField E := NumberField.of_module_finite K E
  have hA : IsAbelianGalois K E := Y.finiteOrbit_abelian P hd hP
  obtain ⟨Q,hQ⟩ := Y.descends_pointField P
  have ho : Y.FiniteOrbit (Y.change E.val Q) := by rwa [hQ]
  have hcmp := Y.eventually_compares Q ((Y.finite_orbit_change E.val Q).mp ho)
  obtain ⟨m,hm⟩ := Ray.cofinal E
  let φ : Id K →* Gal(E/K) := (MulEquiv.inv _).toMonoidHom.comp
    ((globalArtinMonoidHom (K := K) (L := E)).comp (idealIdele K))
  have hp : ∀ᶠ n in atTop, Y.act (M.a n) Q = Y.change (φ (M.a n)).toAlgHom Q := by
    refine M.eventually_of_primes (fun a => Y.act a Q = Y.change (φ a).toAlgHom Q) ?_ ?_ ?_
    · rw [map_one,Y.act_one,Y.change_one]
    · intro a b ha hb
      rw [Y.act_mul,ha,← Y.change_act,hb,map_mul,Y.change_mul]
    filter_upwards [hcmp,(NyllBridge.finiteExponents m).support.eventually_cofinite_notMem]
      with v hv hvm
    have hle : ¬ m.finite ≤ v.asIdeal :=
      fun h => hvm ((NyllBridge.mem_finiteExponents_support m v).mpr (Ideal.dvd_iff_le.mpr h))
    have hp : v.asIdeal ⊔ m.finite = ⊤ := by
      by_contra ht
      exact hle (le_sup_right.trans (v.isMaximal.eq_of_le ht le_sup_left).ge)
    let p : PrimeTo m := ⟨v.asIdeal,v.ne_bot,hp⟩
    obtain ⟨w,hw⟩ := exists_place_above E v
    have hram := (Ray.frobenius hm p v.isPrime w.asIdeal w.isPrime hw.over.symm).1
    have har : φ (primeId v) = _root_.ClassFieldTheory.arithmeticFrobeniusAt (K := K) w := by
      change (globalArtinMonoidHom (L := E) (idealIdele K (primeId v)))⁻¹ = _
      rw [idealIdele_primeId,← arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v w hw
        (Ideal.ramificationIdx_eq_one_iff.mp hram),arithmeticPrimeArtin_eq_inverse]
      rfl
    apply hv w
    rw [har]
    refine ⟨hw,fun x => ?_⟩
    have h := _root_.ClassFieldTheory.arithmeticFrobeniusAt_isArithFrobAt (K := K) w x
    rwa [← w.asIdeal.over_def v.asIdeal] at h
  filter_upwards [hp,M.eventually_globalArtin E] with n hn heq
  rw [← hQ,← Y.change_act,hn,Y.change_restrict,restrict_recK σ hσ E]
  change Y.change E.val (Y.change ((globalArtinMonoidHom (L := E) (idealIdele K (M.a n)))⁻¹).toAlgHom Q) = _
  rw [heq]

lemma fixes_iff_eventually_act (M : MovingIdeals u) :
    Fixes (recK K u) Y.finiteField ↔
      ∀ P : Y.Pt ℂ, Y.Defined P → Y.FiniteOrbit P → ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  obtain ⟨σ,hσ⟩ := complex_restrict_surjective (KAb K) (recK K u)
  have he (x : KAb K) : (recK K u x : ℂ) = σ (x : ℂ) := by
    rw [← hσ,AlgEquiv.restrictNormalHom_apply]
  constructor
  · intro h P hd hp
    refine (Y.eventually_act M σ hσ hd hp).mono fun n hn => hn.trans ((Y.change_eq_iff σ P).mpr ?_)
    intro z hz
    have hz' := (Y.fieldOf_le_iff Y.FiniteOrbit _).mp le_rfl P hd hp hz
    let x : KAb K := ⟨z,Y.finiteField_le_KAb hz'⟩
    exact (he x).symm.trans (congrArg Subtype.val (h x hz'))
  · intro h
    have hf : Y.finiteField ≤ FixedBy.intermediateField K ℂ σ := by
      refine (Y.fieldOf_le_iff _ _).mpr fun P hd hp z hz => ?_
      obtain ⟨n,ha,hb⟩ := ((Y.eventually_act M σ hσ hd hp).and (h P hd hp)).exists
      exact (Y.change_eq_iff σ P).mp (ha.symm.trans hb) z hz
    exact fun x hx => Subtype.ext ((he x).trans (hf hx))

end Model
#print axioms MovingIdeals.eventually_globalArtin
#print axioms Model.eventually_act
#print axioms Model.fixes_iff_eventually_act
end TorsionFields.Geometry
