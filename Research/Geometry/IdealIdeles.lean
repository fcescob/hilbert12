import Research.Geometry.IdealAction
import Research.Geometry.DiagonalKernelLocal

/-! Simultaneous moving-ideal approximation. Using all integral ideals instead
of single primes removes the need for a prime representative theorem. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge ClassFieldTheory.GlobalClassFieldComparison Filter Topology
open scoped Classical NumberField IsMulCommutative nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Use a fixed uniformizer at each prime, including for nonprincipal ideals. -/
def idealIdele (K : Type) [Field K] [NumberField K] : Id K →* IdeleGroup K where
  toFun a := ((Id.primes a).map IdeleGroup.finitePrimeIdele).prod
  map_one' := by simp
  map_mul' a b := by simp [Id.primes_mul]

@[simp] lemma idealIdele_primeId (v : Place K) :
    idealIdele K (primeId v) = IdeleGroup.finitePrimeIdele v := by
  simp [idealIdele]

lemma idealIdele_fractionalIdeal (a : Id K) :
    ((IdeleGroup.fractionalIdeal (idealIdele K a)).val : FractionalIdeal (𝓞 K)⁰ K) =
      (a.val : FractionalIdeal (𝓞 K)⁰ K) := by
  induction a using Id.induction with
  | one => rw [map_one,map_one,Units.val_one,OneMemClass.coe_one,Ideal.one_eq_top,
      FractionalIdeal.coeIdeal_top]
  | step a v ih =>
    rw [map_mul,map_mul,Units.val_mul,ih,idealIdele_primeId,
      IdeleGroup.fractionalIdeal_finitePrimeIdele,Submonoid.coe_mul,FractionalIdeal.coeIdeal_mul]
    rfl

lemma idealIdele_trivial (a : Id K) (v : Place K) (h : ¬ a.val ≤ v.asIdeal) :
    IdeleGroup.finiteComponent v (idealIdele K a) = 1 := by
  induction a using Id.induction with
  | one => rw [map_one,map_one]
  | step a w ih =>
    have ha : ¬ a.val ≤ v.asIdeal := fun e => h (Ideal.mul_le_left.trans e)
    have hw : v ≠ w := fun e => h (by subst w; exact Ideal.mul_le_right)
    rw [map_mul,map_mul,ih ha,one_mul,idealIdele_primeId,IdeleGroup.finitePrimeIdele,
      IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ hw]

abbrev ideleModulus (m : Modulus K) := rayClassModulusToOriginal K (toNyllModulus m)

/-- The arithmetic signed-ray classes and the original idelic ray quotient
agree on arbitrary prime-to-modulus integral ideals. -/
def rayIdeleEquiv (m : Modulus K) : Hilbert12.RayClass m ≃* RayClass.RayClassGroup (ideleModulus m) :=
  (rayClassEquivNyll m).trans (rayClassGroupEquivOriginalIdele K (toNyllModulus m))

lemma rayIdeleEquiv_idealClass (m : Modulus K) (a : PrimeTo m) :
    rayIdeleEquiv m (idealClass m a) = QuotientGroup.mk' (ideleModulus m).congruenceSubgroup
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (idealIdele K (awayId a))) := by
  refine primeTo_induction_on_prime (Q := fun b => rayIdeleEquiv m (idealClass m b) =
    QuotientGroup.mk' (ideleModulus m).congruenceSubgroup
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (idealIdele K (awayId b)))) a ?_ ?_
  · rw [map_one,map_one,show awayId (1 : PrimeTo m) = 1 from rfl,map_one,map_one,map_one]
  intro p b hp hb
  let v : Place K := ⟨p.val,hp,p.property.1⟩
  have hv := prime_not_mem_finiteExponents m v p.property.2
  rw [map_mul,map_mul,hb,show awayId (p*b) = primeId v * awayId b from rfl,
    map_mul,map_mul,map_mul,idealIdele_primeId]
  congr 1
  have he : rayClassEquivNyll m (idealClass m p) =
      _root_.ClassFieldTheory.rayClassOfFinitePrime (toNyllModulus m) v hv :=
    rayClassEquivNyll_of_local_finitePrime localCongruenceComparison_holds _ _ _ rfl hv
  rw [rayIdeleEquiv,MulEquiv.trans_apply,he]
  exact rayClassGroupEquivOriginalIdele_prime K (toNyllModulus m) v hv

abbrev Level (K : Type) [Field K] [NumberField K] := RayClass.FiniteModulus K

/-- At each level move a given idèle into a product of positive powers of
uniformizers outside the requested support. The sign of the principal
correction is controlled by the archimedean part of the idèle. -/
theorem exists_idealIdele_congruent (u : IdeleGroup K) (n : Level K) :
    ∃ (a : Id K) (α : Kˣ), (∀ v ∈ n.support, ¬ a.val ≤ v.asIdeal) ∧
      idealIdele K a / u / IdeleGroup.principalIdele K α ∈
        (RayClass.Modulus.narrowOfFinite n).ideleCongruenceSubgroup := by
  let m₀ := RayClass.Modulus.narrowOfFinite n
  let m := fromNyllModulus (K := K) ⟨m₀.finitePart,m₀.infinitePart⟩
  have hem : ideleModulus m = m₀ := by
    unfold ideleModulus m
    rw [toNyll_fromNyll]
    rfl
  let c := QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  let q := QuotientGroup.mk' (ideleModulus m).congruenceSubgroup
  obtain ⟨a,_,ha⟩ := idealClass_exists_integral_coprime_aux m 1 one_ne_zero
    ((rayIdeleEquiv m).symm (q (c u)))
  have h : q (c (idealIdele K (awayId a))) = q (c u) :=
    (rayIdeleEquiv_idealClass m a).symm.trans ((congrArg (rayIdeleEquiv m) ha).trans
      ((rayIdeleEquiv m).apply_symm_apply _))
  have he : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (idealIdele K (awayId a) / u) ∈
      (ideleModulus m).congruenceSubgroup := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_div, map_div, div_eq_one]
    exact h
  rw [RayClass.Modulus.congruenceSubgroup,← Subgroup.mem_comap,Subgroup.comap_map_eq,
    QuotientGroup.ker_mk',sup_assoc,sup_idem,Subgroup.mem_sup] at he
  obtain ⟨t,ht,_,⟨α,rfl⟩,ht'⟩ := he
  refine ⟨awayId a,α,fun v hv hle => ?_,?_⟩
  · have hs : n = finiteExponents m := congrArg RayClass.Modulus.finitePart hem.symm
    have hv' := (mem_finiteExponents_support m v).mp (hs ▸ hv)
    exact v.isPrime.ne_top (top_le_iff.mp (a.property.2 ▸ sup_le hle (Ideal.dvd_iff_le.mp hv')))
  · rw [← ht',mul_div_cancel_right]
    rw [hem] at ht
    exact ht

/-- A directed family, with no choice depending on a model, point or field layer. -/
structure MovingIdeals (u : IdeleGroup K) where
  a : Level K → Id K
  α : Level K → Kˣ
  avoids : ∀ n, ∀ v ∈ n.support, ¬ (a n).val ≤ v.asIdeal
  congruent : ∀ n, idealIdele K (a n) / u / IdeleGroup.principalIdele K (α n) ∈
    (RayClass.Modulus.narrowOfFinite n).ideleCongruenceSubgroup

theorem movingIdeals_nonempty (u : IdeleGroup K) : Nonempty (MovingIdeals u) := by
  choose a α ha hα using exists_idealIdele_congruent u
  exact ⟨⟨a,α,ha,hα⟩⟩

namespace MovingIdeals
variable {u : IdeleGroup K} (M : MovingIdeals u)

lemma eventually_avoids (v : Place K) : ∀ᶠ n in atTop, ¬ (M.a n).val ≤ v.asIdeal := by
  filter_upwards [eventually_ge_atTop (Finsupp.single v 1 : Level K)] with n hn
  exact M.avoids n v (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Finsupp.single_le_iff.mp hn)))

theorem tendsto_error : Tendsto (fun n =>
    (idealIdele K (M.a n) / u / IdeleGroup.principalIdele K (M.α n)).2) atTop (𝓝 1) := by
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V,hV,ho,h1⟩ := mem_nhds_iff.mp hU
  obtain ⟨m,hm⟩ := RayClass.exists_finiteCongruenceSubgroup_subset ho h1
  refine eventually_atTop.mpr ⟨m,fun n hn => hV (hm (RayClass.finiteCongruenceSubgroup_antitone hn ?_))⟩
  have h := M.congruent n
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at h
  exact h.2

theorem eventually_component (v : Place ℚ) : ∀ᶠ n in atTop, component K v (idealIdele K (M.a n)) = 1 := by
  have : Finite (DiagonalKernel.Above K v) := (finite_finitePlaceBelow_fibre (L := K) v).to_subtype
  filter_upwards [eventually_all.mpr fun w : DiagonalKernel.Above K v => M.eventually_avoids w.val]
    with n hn
  apply Units.ext
  apply (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v).injective
  funext w
  rw [component_block,← IdeleGroup.finiteComponent_apply,
    idealIdele_trivial (M.a n) w.val (hn w),Units.val_one,Units.val_one,map_one]
  rfl

end MovingIdeals
#print axioms movingIdeals_nonempty
#print axioms MovingIdeals.tendsto_error
#print axioms MovingIdeals.eventually_component
end TorsionFields.Geometry
