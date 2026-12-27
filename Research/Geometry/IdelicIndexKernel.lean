import Research.Geometry.FieldBounds
import Research.Geometry.DiagonalKernel

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity RayClass
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} {u : IdeleGroup K}

/-- The full kernel on finite unit idèles, with no restriction at infinity. -/
def localKernel (S : Set (Row K)) : Subgroup (IdeleGroup K) where
  carrier := {u | u ∈ IdeleGroup.integralAtFinitePlaces ∧
    ∀ B ∈ S, ∀ v : Place ℚ, weightNorm (indicator B) v u = 1}
  one_mem' := ⟨Subgroup.one_mem _, fun _ _ _ => map_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨Subgroup.mul_mem _ ha hb, fun B hB v => by rw [map_mul, ha' B hB, hb' B hB, one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨Subgroup.inv_mem _ ha, fun B hB v => by rw [map_inv, ha' B hB, inv_one]⟩

lemma mem_localKernel : u ∈ localKernel S ↔ u ∈ IdeleGroup.integralAtFinitePlaces ∧
    ∀ B ∈ S, ∀ v : Place ℚ, weightNorm (indicator B) v u = 1 := Iff.rfl

def jointDiagonal (S : Set (Row K)) : Subgroup (IdeleGroup K) :=
  ⨅ B ∈ S, diagonal (indicator B)

lemma mem_jointDiagonal : u ∈ jointDiagonal S ↔ ∀ B ∈ S, u ∈ diagonal (indicator B) := by
  simp only [jointDiagonal, Subgroup.mem_iInf]

lemma localKernel_le_jointDiagonal (S : Set (Row K)) : localKernel S ≤ jointDiagonal S := by
  intro u hu
  exact mem_jointDiagonal.mpr fun B hB => ⟨1, fun v => (hu.2 B hB v).trans (map_one _).symm⟩

/-- On the integral diagonal subgroup a single place detects every global scalar.
The tuple of those values ranges through a finite set even for all rows at once. -/
theorem localKernel_isFiniteRelIndex_integral (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    (localKernel S).IsFiniteRelIndex (IdeleGroup.integralAtFinitePlaces ⊓ jointDiagonal S) := by
  let U := IdeleGroup.integralAtFinitePlaces ⊓ jointDiagonal S
  let v := rationalPrime ⟨2, Nat.prime_two⟩
  let f : IdeleGroup K →* (S → (Local v ℂ)ˣ) :=
    MonoidHom.pi fun B : S => weightNorm (indicator B.val) v
  have hf : Finite (U.map f) := by
    change ((U.map f) : Set (S → (Local v ℂ)ˣ)).Finite
    apply (Set.Finite.pi' fun B : S =>
      (finite_diagonal_integral_values (hS B.val B.property)).image (diag v)).subset
    rintro _ ⟨a, ha, rfl⟩ B
    obtain ⟨b, hb⟩ := mem_jointDiagonal.mp ha.2 B.val B.property
    exact ⟨b, ⟨a, ha.1, hb⟩, (hb v).symm⟩
  have hk : f.ker.IsFiniteRelIndex U := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.relIndex_ker]
    exact Nat.card_pos.ne'
  have : (f.ker ⊓ U).IsFiniteRelIndex U := hk.inf inferInstance
  apply Subgroup.isFiniteRelIndex_of_le_left U (H := f.ker ⊓ U)
  rintro a ⟨ha, hint, hd⟩
  refine ⟨hint, fun B hB w => ?_⟩
  obtain ⟨b, hb⟩ := mem_jointDiagonal.mp hd B hB
  have hv : weightNorm (indicator B) v a = 1 := congrFun (MonoidHom.mem_ker.mp ha) ⟨B, hB⟩
  have he : b = 1 := diag_injective v ((hb v).symm.trans (hv.trans (map_one _).symm))
  rw [hb, he, map_one]

variable [Algebra K ℂ]

/-- The narrow ray field of finite modulus zero bounds the cokernel of reciprocity
on integral idèles. Principal idèles are killed before passing to the image. -/
theorem integralAtFinitePlaces_map_recK_finiteIndex (K : Type) [Field K] [NumberField K]
    [Algebra K ℂ] : (IdeleGroup.integralAtFinitePlaces.map (recK K)).FiniteIndex := by
  let m := Modulus.narrowOfFinite (0 : FiniteModulus K)
  let f := globalArtinMonoidHom (K := K) (L := rayClassField K m)
  rw [Subgroup.finiteIndex_iff, ← Subgroup.index_comap_of_surjective _ recK_surjective,
    Subgroup.comap_map_eq, ← Subgroup.finiteIndex_iff]
  apply Subgroup.finiteIndex_of_le (H := f.ker)
  intro a ha
  have hc : QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈ m.congruenceSubgroup := by
    rw [← rayClassField_ideleClassNorm_range_over_original,
      ← globalIdeleClassArtinMonoidHom_eq_one_iff, globalIdeleClassArtinMonoidHom_mk]
    exact MonoidHom.mem_ker.mp ha
  rw [Modulus.congruenceSubgroup, ← Subgroup.mem_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_assoc, sup_idem] at hc
  refine sup_le_sup narrowIdeleCongruenceSubgroup_zero_le_integral ?_ hc
  rintro _ ⟨x, rfl⟩
  change (infiniteGlobalArtinMonoidHom K (KAb K) (IdeleGroup.principalIdele K x))⁻¹ = 1
  rw [infiniteGlobalArtinMonoidHom_principalIdele, inv_one]

lemma mem_jointDiagonal_iff_fixes (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) (u : IdeleGroup K) :
    u ∈ jointDiagonal S ↔ Fixes (recK K u) (rowFields S) :=
  mem_jointDiagonal.trans (recK_fixes_rowFields_iff hS u).symm

theorem map_jointDiagonal_eq_fixingSubgroup (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    (jointDiagonal S).map (recK K) = (restrict (rowFields_le_KAb S)).fixingSubgroup := by
  have he : jointDiagonal S =
      (restrict (rowFields_le_KAb S)).fixingSubgroup.comap (recK K) := by
    ext u
    rw [mem_jointDiagonal_iff_fixes hS, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
    simp only [Fixes, mem_restrict]
  rw [he, Subgroup.map_comap_eq_self_of_surjective recK_surjective]

lemma localKernel_map_recK_le (S : Set (Row K)) :
    (localKernel S).map (recK K) ≤ (jointDiagonal S).map (recK K) :=
  Subgroup.map_mono (localKernel_le_jointDiagonal S)

/-- Full local kernels have finite index in the reciprocity image of the simultaneous
row tests. The integral representative still passes every test because those tests
are the preimage of the pointwise fixing subgroup. -/
theorem localKernel_map_recK_isFiniteRelIndex (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    ((localKernel S).map (recK K)).IsFiniteRelIndex ((jointDiagonal S).map (recK K)) := by
  let I := IdeleGroup.integralAtFinitePlaces.map (recK K)
  let J := (jointDiagonal S).map (recK K)
  have : I.FiniteIndex := integralAtFinitePlaces_map_recK_finiteIndex K
  have hi : I.IsFiniteRelIndex J := Subgroup.isFiniteRelIndex_of_finiteIndex
  have : (I ⊓ J).IsFiniteRelIndex J := hi.inf inferInstance
  refine ((localKernel_isFiniteRelIndex_integral hS).map (recK K)).trans
    (Subgroup.isFiniteRelIndex_of_le_left J (H := I ⊓ J) ?_)
  rintro _ ⟨⟨a, ha, rfl⟩, hj⟩
  refine ⟨a, ⟨ha, (mem_jointDiagonal_iff_fixes hS a).mpr ?_⟩, rfl⟩
  change recK K a ∈ (jointDiagonal S).map (recK K) at hj
  rw [map_jointDiagonal_eq_fixingSubgroup hS, IntermediateField.mem_fixingSubgroup_iff] at hj
  exact fun x hx => hj x ((mem_restrict _ x).mpr hx)

#print axioms localKernel_isFiniteRelIndex_integral
#print axioms integralAtFinitePlaces_map_recK_finiteIndex
#print axioms localKernel_map_recK_isFiniteRelIndex
end TorsionFields.Geometry
