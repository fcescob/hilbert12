import Universal.Automorphisms
import Hilbert12

/-! Concrete signed-ray reciprocity. All arithmetic maps in the construction
are the ones from the Nyll theorem, with the arithmetic Frobenius convention. -/
noncomputable section
namespace TorsionFields
open Hilbert12 IntermediateField
open scoped Classical

abbrev cft (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :=
  Hilbert12.CFTBridge.classFieldTheoryOfNyll K

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

abbrev ray (m : Modulus K) := (cft K).rayField m
abbrev quotientField (m : Modulus K) (H : Subgroup (RayClass m)) := (cft K).subgroupField m H

namespace Ray
variable (m : Modulus K) (H : Subgroup (RayClass m))

scoped instance rayFinite : FiniteDimensional K (ray m) := ((cft K).finiteAbelian m).1
scoped instance rayAbelian : IsAbelianGalois K (ray m) :=
  { toIsGalois := ((cft K).finiteAbelian m).2.1, is_comm.comm := ((cft K).finiteAbelian m).2.2 }
scoped instance quotientFinite : FiniteDimensional K (quotientField m H) :=
  ((cft K).subgroupField_finiteAbelian m H).1
scoped instance quotientAbelian : IsAbelianGalois K (quotientField m H) :=
  { toIsGalois := ((cft K).subgroupField_finiteAbelian m H).2.1,
    is_comm.comm := ((cft K).subgroupField_finiteAbelian m H).2.2 }

lemma quotient_le : quotientField m H ≤ ray m := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

/-- Read an automorphism as a ground ray class. -/
def classOf : Gal(ℂ/K) →* RayClass m :=
  ((cft K).artinEquiv m).symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom (ray m))

lemma classOf_surjective : Function.Surjective (classOf m) :=
  ((cft K).artinEquiv m).symm.surjective.comp (complex_restrict_surjective _)

lemma artin_classOf (σ : Gal(ℂ/K)) : (cft K).artinEquiv m (classOf m σ) = σ.restrictNormal (ray m) :=
  ((cft K).artinEquiv m).apply_symm_apply _

variable {m} {L : IntermediateField K ℂ} [Normal K L]

def label (h : L ≤ ray m) : RayClass m →* Gal(L/K) :=
  (restrictContained h).comp ((cft K).artinEquiv m).toMonoidHom

lemma label_classOf (h : L ≤ ray m) (σ : Gal(ℂ/K)) : label h (classOf m σ) = σ.restrictNormal L := by
  change restrictContained h ((cft K).artinEquiv m _) = _
  rw [artin_classOf]
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [restrictContained_apply_coe,AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply]
  rfl

lemma label_onto (h : L ≤ ray m) : Function.Surjective (label h) := by
  intro g
  obtain ⟨σ,rfl⟩ := complex_restrict_surjective L g
  exact ⟨_,label_classOf h σ⟩

lemma frobenius [FiniteDimensional K L] (h : L ≤ ray m) (v : PrimeTo m) (hv : v.val.IsPrime) :
    IsArithmeticFrobenius L v.val (label h (idealClass m v)) :=
  restrictContained_frobenius h ((cft K).frobenius m v hv)

lemma classOf_map {n : Modulus K} (h : m.Divides n) (σ : Gal(ℂ/K)) :
    rayClassMap h (classOf n σ) = classOf m σ := by
  have hn := (cft K).rayField_mono_verified h
  have he : label hn (classOf n σ) = (cft K).artinEquiv m (rayClassMap h (classOf n σ)) :=
    DFunLike.congr_fun ((cft K).artinEquiv_restrictContained h hn) _
  apply ((cft K).artinEquiv m).injective
  rw [← he,label_classOf,artin_classOf]

lemma label_eq_one (h : L ≤ ray m) (g : RayClass m) : label h g = 1 ↔
    ∀ z ∈ L, ∀ hz : z ∈ ray m, (cft K).artinEquiv m g ⟨z,hz⟩ = ⟨z,hz⟩ := by
  change restrictContained h ((cft K).artinEquiv m g) = 1 ↔ _
  constructor
  · intro he z hz hz'
    have ht := restrictContained_apply_coe h ((cft K).artinEquiv m g) ⟨z,hz⟩
    rw [he] at ht
    exact Subtype.ext ht.symm
  · intro he
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    rw [restrictContained_apply_coe]
    exact congrArg Subtype.val (he z z.property (h z.property))

variable (m)

lemma label_kernel : (label (quotient_le m H)).ker = H := by
  let S := H.map ((cft K).artinEquiv m).toMonoidHom
  ext g
  rw [MonoidHom.mem_ker,label_eq_one]
  constructor
  · intro h
    have hmem : (cft K).artinEquiv m g ∈ (fixedField S).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      exact h (y:ℂ) ⟨y,hy,rfl⟩ y.property
    rw [fixingSubgroup_fixedField] at hmem
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hmem
    exact ((cft K).artinEquiv m).injective he ▸ ha
  · rintro hg _ ⟨y,hy,rfl⟩ _
    exact (mem_fixedField_iff S y).mp hy _ (Subgroup.mem_map.mpr ⟨g,hg,rfl⟩)

lemma cofinal (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ m : Modulus K, L ≤ ray m :=
  (cft K).cofinal L ⟨inferInstance,inferInstance,fun _ _ => mul_comm' _ _⟩

end Ray
end TorsionFields
