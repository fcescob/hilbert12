import Research.Geometry.OrbitFamilies
import Lib.General.NumberTheory.CMFields
import Lib.General.NumberTheory.StablyUnramified
import Lib.Shimura.Uniformisation.AdelicFrames

/-! CM types from half rows and their induction to a stably unramified cyclotomic extension. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel

open NumberField TorsionFields.Rigidity.CM

section HalfRow

variable {E : Type} [Field E] [NumberField E] {B : Row E}

private theorem exists_rowEmbedding (hB : HalfRow B) (w : InfinitePlace E) :
    ∃ φ : E →+* ℂ, InfinitePlace.mk φ = w ∧ φ.toRatAlgHom ∈ B := by
  by_cases h : w.embedding.toRatAlgHom ∈ B
  · exact ⟨w.embedding, InfinitePlace.mk_embedding w, h⟩
  · exact ⟨ComplexEmbedding.conjugate w.embedding,
      (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w),
      (hB.isHalf w.embedding.toRatAlgHom).mpr h⟩

variable [IsCMField E]

/-- The embedding selected at each place is the one belonging to the prescribed half row. -/
@[instance_reducible]
def cmTypeOfHalfRow (hB : HalfRow B) : New.CMType E where
  Φ w := (exists_rowEmbedding hB w).choose
  mk_Φ w := (exists_rowEmbedding hB w).choose_spec.1

theorem range_Φ_cmTypeOfHalfRow (hB : HalfRow B) :
    letI := cmTypeOfHalfRow hB
    Set.range (fun w : InfinitePlace E => (New.Φ w).toRatAlgHom) = B := by
  let := cmTypeOfHalfRow hB
  have h (w : InfinitePlace E) : (New.Φ w).toRatAlgHom ∈ B :=
    (exists_rowEmbedding hB w).choose_spec.2
  ext i
  constructor
  · rintro ⟨w, rfl⟩
    exact h w
  · intro hi
    let w := InfinitePlace.mk i.toRingHom
    refine ⟨w, ?_⟩
    rcases InfinitePlace.mk_eq_iff.mp (New.mk_Φ w).symm with he | he
    · exact AlgHom.ext fun x => DFunLike.congr_fun he.symm x
    · have hnot : (ComplexEmbedding.conjugate i.toRingHom).toRatAlgHom ∉ B :=
        fun hb => (hB.isHalf i).mp hb hi
      rw [he] at hnot
      exact (hnot (h w)).elim

end HalfRow

-- Adapted from AxiomMath/erh-totally-real, New/Reduction/Data/FieldsAndPlaces.lean:
-- conjugation on the cyclotomic generator works over any CM field, independently of the type.
private theorem cyclotomic_isCMField (E F : Type) [Field E] [NumberField E] [IsCMField E]
    [Field F] [NumberField F] [Algebra E F] {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} E F] {ζ : F} (hζ : IsPrimitiveRoot ζ m) : IsCMField F := by
  refine New.isCMField_of_forall_exists_conj E fun x => ?_
  have hx : x ∈ Algebra.adjoin E ({ζ} : Set F) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro a ha
    rw [show a = ζ from ha]
    refine ⟨ζ⁻¹, fun φ => ?_⟩
    have hn : ‖φ ζ‖ = 1 := (hζ.map_of_injective φ.injective).norm'_eq_one (NeZero.ne m)
    rw [map_inv₀, Complex.inv_eq_conj hn]
    rfl
  · exact fun a => ⟨algebraMap E F (star a), fun φ =>
      New.map_star_complex (φ.comp (algebraMap E F)) a⟩
  · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun φ => by rw [map_add, ha, hb, map_add, star_add]⟩
  · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun φ => by rw [map_mul, ha, hb, map_mul, star_mul']⟩

private theorem exists_embedding_above (E F : Type) [Field E] [New.CMType E] [Field F]
    [Algebra E F] (w : InfinitePlace F) :
    ∃ φ : F →+* ℂ, InfinitePlace.mk φ = w ∧
      ∃ v : InfinitePlace E, φ.comp (algebraMap E F) = New.Φ v := by
  let v := InfinitePlace.mk (w.embedding.comp (algebraMap E F))
  rcases InfinitePlace.mk_eq_iff.mp (New.mk_Φ v).symm with he | he
  · exact ⟨w.embedding, InfinitePlace.mk_embedding w, v, he⟩
  · exact ⟨ComplexEmbedding.conjugate w.embedding,
      (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w), v, he⟩

/-- Adjoining the 5040th roots of unity supplies the local conditions and a trace-one integer.
The induced type restricts to the given type at every infinite place. -/
theorem exists_extension (E : Type) [Field E] [New.CMType E] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra E F) (_ : New.CMBase F)
      (_ : New.StablyUnramified F) (β : 𝓞 F), star β = 1 - β ∧
      ∀ w : InfinitePlace F, ∃ v : InfinitePlace E, (New.Φ w).comp (algebraMap E F) = New.Φ v := by
  let F := CyclotomicField 5040 E
  have hζ := IsCyclotomicExtension.zeta_spec 5040 E F
  let : IsCMField F := cyclotomic_isCMField E F hζ
  let : New.HasPrimitiveRoot5040 F := ⟨⟨_, hζ⟩⟩
  obtain ⟨β, hβ, _⟩ := New.StablyUnramified.exists_add_star_eq_one_and_two_dvd (E := F)
  choose φ hφ hagree using exists_embedding_above E F
  let : New.CMBase F := { Φ := φ, mk_Φ := hφ, v₀ := Classical.ofNonempty }
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, β,
    eq_sub_of_add_eq' hβ, hagree⟩

#print axioms cmTypeOfHalfRow
#print axioms range_Φ_cmTypeOfHalfRow
#print axioms exists_extension

end TorsionFields.Geometry.CMModel
