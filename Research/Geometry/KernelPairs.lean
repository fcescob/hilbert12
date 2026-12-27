import Research.Geometry.KernelApprox
import Research.Geometry.IdealRatios

/-! Projecting to a power of the kernel is enough at a fixed rational prime.
The exponent is independent of every test layer and all points in the model. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField Filter Topology TorsionFields.Rigidity.CM
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} {u : IdeleGroup K}

/-- A principal ratio satisfying every character relation integrally. -/
def KernelRatio (S : Set (Row K)) (a b : Id K) : Prop :=
  ∃ α : Kˣ, IdeleGroup.fractionalIdeal (idealIdele K a / idealIdele K b) =
    IdeleGroup.fractionalIdeal (IdeleGroup.principalIdele K α) ∧
    ∀ n ∈ rowLattice S, character (fun i : Emb K => Units.map i.toMonoidHom α) n = 1

namespace KernelProjector
variable (P : KernelProjector S)

/-- First clear denominators of the projector, then remove the possible real signs. -/
def exponent : ℕ := P.c * (RayClass.narrowInfiniteCongruenceSubgroup (K := K)).index

theorem exponent_pos : 0 < P.exponent :=
  Nat.mul_pos P.pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)

lemma exists_principal_correction (hu : u ∈ localKernel S) (m : Modulus K) :
    ∃ α : Kˣ, IdeleGroup.principalIdele K α * u ^ P.exponent ∈
      RayClass.idelePrimeToModulusSubgroup (ideleModulus m) ∧
      ∀ n ∈ rowLattice S, character (fun i : Emb K => Units.map i.toMonoidHom α) n = 1 := by
  obtain ⟨M⟩ := movingIdeals_nonempty u
  let r := (RayClass.narrowInfiniteCongruenceSubgroup (K := K)).index
  let x (n : Level K) := IdeleGroup.principalIdele K (P.globalMap (M.α n)) * u ^ P.c
  let f := (ideleModulus m).finitePart
  have ht (w : Place K) : Tendsto (fun n => IdeleGroup.finiteComponent w (x n)) atTop (𝓝 1) := by
    have h := (P.tendsto_globalMap M hu w).mul_const (IdeleGroup.finiteComponent w (u ^ P.c))
    rw [← IdeleGroup.finiteComponent_apply,inv_pow,map_inv,inv_mul_cancel] at h
    simp only [x,map_mul,IdeleGroup.finiteComponent_apply] at h ⊢
    exact h
  have hh : ∀ᶠ n in atTop, ∀ w ∈ f.support, IdeleGroup.finiteComponent w (x n) ∈
      RayClass.localHigherUnitGroup w (f w) := by
    apply (eventually_all_finset _).mpr
    exact fun w _ => (ht w).eventually ((RayClass.isOpen_localHigherUnitGroup _ _).mem_nhds
      (Subgroup.one_mem _))
  obtain ⟨n,hn⟩ := hh.exists
  refine ⟨P.globalMap ((M.α n)^r),?_,fun _ h => P.globalMap_kernel _ h⟩
  rw [map_pow,map_pow,exponent,pow_mul,← mul_pow]
  change x n ^ r ∈ _
  refine ⟨?_,fun w hw => ?_⟩
  · rw [Prod.pow_fst]
    have he := (RayClass.narrowInfiniteCongruenceSubgroup (K := K)).pow_index_mem (x n).1
    exact (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff _ _).mpr fun v _ =>
      (RayClass.mem_narrowInfiniteCongruenceSubgroup_iff _).mp he v.val
  · rw [← IdeleGroup.finiteComponent_apply,map_pow]
    exact Subgroup.pow_mem _ (hn _ hw) _

/-- Pass from exact character identities and local sign and unit conditions
to an actual pair of integral ideals in the prescribed ray class ratio. -/
theorem pair_of_principal_correction (hu : u ∈ localKernel S) (m : Modulus K) {α : Kˣ}
    (hα : IdeleGroup.principalIdele K α * u ∈
      RayClass.idelePrimeToModulusSubgroup (ideleModulus m))
    (hker : ∀ n ∈ rowLattice S, character (fun i : Emb K => Units.map i.toMonoidHom α) n = 1) :
    ∃ a b : PrimeTo m, KernelRatio S (awayId a) (awayId b) ∧
      idealClass m a / idealClass m b = ideleLabel m u := by
  obtain ⟨a,b,he,hc⟩ := exists_ideal_pair _ hα
  have hid : IdeleGroup.fractionalIdeal u = 1 := by
    rw [← MonoidHom.mem_ker,IdeleGroup.fractionalIdeal_ker]
    exact (mem_localKernel.mp hu).1
  rw [map_mul,hid,mul_one] at he
  rw [map_mul,ideleLabel_principal] at hc
  refine ⟨a,b,⟨α,?_,hker⟩,hc.trans (one_mul (ideleLabel m u))⟩
  rw [map_div]
  have he' (c : PrimeTo m) : IdeleGroup.fractionalIdeal (idealIdele K (awayId c)) =
      fractionalize m c := Units.ext (idealIdele_fractionalIdeal _)
  rw [he',he',he]

/-- A single positive power of the entire product of local kernels can be
represented, at every signed level, by ideal ratios lying in the global kernel. -/
theorem exists_kernel_pair (hu : u ∈ localKernel S) (m : Modulus K) :
    ∃ a b : PrimeTo m, KernelRatio S (awayId a) (awayId b) ∧
      idealClass m a / idealClass m b = ideleLabel m (u ^ P.exponent) := by
  obtain ⟨α,hα,hker⟩ := P.exists_principal_correction hu m
  exact pair_of_principal_correction ((localKernel S).pow_mem hu _) m hα hker

end KernelProjector

/-- A finite extra agreement condition only changes the common exponent. -/
theorem exists_uniform_kernel_pairs (S : Set (Row K)) (m : Modulus K) :
    ∃ N : ℕ, 0 < N ∧ ∀ u ∈ localKernel S, ∀ n : Modulus K, ∃ a b : PrimeTo n,
      KernelRatio S (awayId a) (awayId b) ∧ idealClass n a / idealClass n b = ideleLabel n (u^N) ∧
      ideleLabel m (u^N) = 1 := by
  let P := KernelProjector.ofRows S
  let r := Nat.card (Hilbert12.RayClass m)
  refine ⟨r*P.exponent,Nat.mul_pos Nat.card_pos P.exponent_pos,fun u hu n => ?_⟩
  obtain ⟨a,b,hr,hc⟩ := P.exists_kernel_pair ((localKernel S).pow_mem hu r) n
  rw [pow_mul]
  refine ⟨a,b,hr,hc,?_⟩
  rw [map_pow,map_pow,show ideleLabel m u ^ r = 1 from pow_card_eq_one',one_pow]

#print axioms KernelProjector.exists_kernel_pair
#print axioms exists_uniform_kernel_pairs
end TorsionFields.Geometry
