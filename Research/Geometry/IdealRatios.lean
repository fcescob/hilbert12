import Research.Geometry.MovingAction

/-! A principal ratio with the prescribed components at a finite level yields
an actual pair of integral ideals away from that level. We keep both the
fractional ideal and its precise ray label. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge Filter NumberField
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K]

def ideleLabel (m : Modulus K) : IdeleGroup K →* Hilbert12.RayClass m :=
  (rayIdeleEquiv m).symm.toMonoidHom.comp ((QuotientGroup.mk' (ideleModulus m).congruenceSubgroup).comp
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)))

@[simp] theorem ideleLabel_idealIdele (m : Modulus K) (a : PrimeTo m) :
    ideleLabel m (idealIdele K (awayId a)) = idealClass m a := by
  have h := rayIdeleEquiv_idealClass m a
  exact ((congrArg (rayIdeleEquiv m).symm h.symm).trans
    ((rayIdeleEquiv m).symm_apply_apply _))

lemma ideleLabel_of_congruent (m : Modulus K) {u : IdeleGroup K}
    (hu : u ∈ (ideleModulus m).ideleCongruenceSubgroup) : ideleLabel m u = 1 := by
  have h : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) u ∈
      (ideleModulus m).congruenceSubgroup := Subgroup.mem_map.mpr
    ⟨u,Subgroup.mem_sup.mpr ⟨u,hu,1,Subgroup.one_mem _,mul_one _⟩,rfl⟩
  exact (congrArg (rayIdeleEquiv m).symm ((QuotientGroup.eq_one_iff _).mpr h)).trans
    (map_one (rayIdeleEquiv m).symm)

@[simp] theorem ideleLabel_principal (m : Modulus K) (α : Kˣ) :
    ideleLabel m (IdeleGroup.principalIdele K α) = 1 := by
  have h : QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.principalIdele K α) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨α,rfl⟩
  simp only [ideleLabel,MonoidHom.comp_apply,h,map_one]

lemma ideleLabel_mono {m n : Modulus K} (hmn : m.Divides n) (u : IdeleGroup K) :
    rayClassMap hmn (ideleLabel n u) = ideleLabel m u := by
  obtain ⟨a,_,ha⟩ := idealClass_exists_integral_coprime_aux n 1 one_ne_zero (ideleLabel n u)
  let t := idealIdele K (awayId a)
  have he : ideleLabel n (t/u) = 1 := by rw [map_div,div_eq_one]; exact (ideleLabel_idealIdele _ a).trans ha
  have ht : t/u ∈ (ideleModulus n).ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K := by
    have hh : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (t/u) ∈
        (ideleModulus n).congruenceSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      exact (rayIdeleEquiv n).symm.injective (he.trans (map_one (rayIdeleEquiv n).symm).symm)
    rwa [RayClass.Modulus.congruenceSubgroup,← Subgroup.mem_comap,Subgroup.comap_map_eq,
      QuotientGroup.ker_mk',sup_assoc,sup_idem] at hh
  obtain ⟨x,hx,_,⟨b,rfl⟩,heq⟩ := Subgroup.mem_sup.mp ht
  have hi : ideleModulus m ≤ ideleModulus n := (divides_iff_toNyllModulus_le _ _).mp hmn
  have h : ideleLabel m (t/u) = 1 := by
    rw [← heq,map_mul,ideleLabel_principal]
    exact (mul_one _).trans (ideleLabel_of_congruent _
      (RayClass.Modulus.ideleCongruenceSubgroup_antitone hi hx))
  rw [map_div,div_eq_one] at h
  rw [← ha,← h]
  exact ideleLabel_idealIdele m (primeToOfDivides hmn a) |>.symm

private lemma exists_fraction {m : Modulus K} {I : (Fractional K)ˣ} (h : I ∈ FractionalAway m) :
    ∃ a b : PrimeTo m, fractionalize m a / fractionalize m b = I := by
  induction h using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨a,1,by rw [map_one,div_one]⟩
  | one => exact ⟨1,1,div_self' _⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a*c,b*d,by rw [map_mul,map_mul,mul_div_mul_comm]⟩
  | inv _ _ hx =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨b,a,(inv_div _ _).symm⟩

lemma idealIdele_mem_primeTo (m : Modulus K) (a : PrimeTo m) :
    idealIdele K (awayId a) ∈ RayClass.idelePrimeToModulusSubgroup (ideleModulus m) := by
  refine primeTo_induction_on_prime (Q := fun b => idealIdele K (awayId b) ∈
    RayClass.idelePrimeToModulusSubgroup (ideleModulus m)) a ?_ ?_
  · rw [show awayId (1 : PrimeTo m) = 1 from rfl, map_one]
    exact Subgroup.one_mem _
  intro p b hp hb
  let v : Place K := ⟨p.val,hp,p.property.1⟩
  rw [show awayId (p*b) = primeId v * awayId b from rfl,map_mul,idealIdele_primeId]
  exact Subgroup.mul_mem _ (GlobalClassFieldTheory.GlobalClassFields.finitePrimeIdele_mem_idelePrimeToModulusSubgroup
    _ v (prime_not_mem_finiteExponents m v p.property.2)) hb

/-- The order map on idèles prime to the level determines the exact ideal ray
class, not just its image after taking a class-number power. -/
theorem exists_ideal_pair (m : Modulus K) {t : IdeleGroup K}
    (ht : t ∈ RayClass.idelePrimeToModulusSubgroup (ideleModulus m)) :
    ∃ a b : PrimeTo m, fractionalize m a / fractionalize m b = IdeleGroup.fractionalIdeal t ∧
      idealClass m a / idealClass m b = ideleLabel m t := by
  have h : IdeleGroup.fractionalIdeal t ∈ FractionalAway m := by
    rw [fractionalAway_eq_valuationAway]
    exact RayClass.fractionalIdeal_mem_primeToModulusIdeals (ideleModulus m) t ht
  obtain ⟨a,b,he⟩ := exists_fraction h
  let y := idealIdele K (awayId a) / idealIdele K (awayId b)
  have hy : y ∈ RayClass.idelePrimeToModulusSubgroup (ideleModulus m) :=
    Subgroup.div_mem _ (idealIdele_mem_primeTo _ _) (idealIdele_mem_primeTo _ _)
  have hc : y/t ∈ (ideleModulus m).ideleCongruenceSubgroup := by
    let z : RayClass.idelePrimeToModulusSubgroup (ideleModulus m) := ⟨y/t, Subgroup.div_mem _ hy ht⟩
    suffices z ∈ RayClass.congruenceSubgroupInPrimeTo (ideleModulus m) from this
    rw [← RayClass.primeToIdealMap_ker,MonoidHom.mem_ker]
    apply Subtype.ext
    change IdeleGroup.fractionalIdeal (y/t) = 1
    rw [map_div,div_eq_one,← he]
    unfold y
    rw [map_div,show IdeleGroup.fractionalIdeal (idealIdele K (awayId a)) = fractionalize m a from
      Units.ext (idealIdele_fractionalIdeal _),show IdeleGroup.fractionalIdeal (idealIdele K (awayId b)) =
        fractionalize m b from Units.ext (idealIdele_fractionalIdeal _)]
  have hlabel := ideleLabel_of_congruent _ hc
  rw [map_div,div_eq_one] at hlabel
  refine ⟨a,b,he,?_⟩
  simpa only [y,map_div,ideleLabel_idealIdele] using hlabel

#print axioms exists_ideal_pair
#print axioms ideleLabel_mono
end TorsionFields.Geometry
