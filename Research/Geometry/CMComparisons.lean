import Research.Geometry.CMRelative
import Research.Geometry.CMSpreadLineGood
import Research.Geometry.CMConjugate
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny

/-! Simultaneous integral comparisons between the marked fibre and its
conjugates. The comparisons are isogenies, not asserted to form an action. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- The arithmetic automorphism of the base. The multiplication convention
is chosen so that a point over η is sent to one over η ∘ σ. -/
def baseAut (σ : Gal(L/K)) : Base L ⟶ Base L :=
  specMap (RingOfIntegers.mapRingHom σ.toRingHom)

omit [NumberField L] in
@[simp] lemma baseAut_one : baseAut (1 : Gal(L/K)) = 𝟙 _ := Spec.map_id _

omit [NumberField L] in
lemma baseAut_mul (σ τ : Gal(L/K)) : baseAut (σ * τ) = baseAut σ ≫ baseAut τ := by
  symm
  exact ModelDescent.spMap_comp_eq rfl

omit [NumberField L] in
lemma baseAut_over (σ : Gal(L/K)) : baseAut σ ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) =
    specMap (algebraMap (𝓞 K) (𝓞 L)) := by
  apply ModelDescent.spMap_comp_eq
  exact RingHom.ext fun x => Subtype.ext (σ.commutes (x : K))

lemma complexPoint_baseAut (η : L →+* ℂ) (σ : Gal(L/K)) :
    complexPoint η ≫ baseAut σ = complexPoint (η.comp σ.toRingHom) :=
  ModelDescent.spMap_comp_eq rfl

variable {E : Type} [Field E] [CMType E] {η : L →+* ℂ}

/-- `back σ` carries the σ-conjugate fibre to the original fibre. Its
companion goes the other way. Both are morphisms over the entire number ring. -/
structure Comparisons (K : Type) [Field K] [Algebra K L] (G : GoodModel E L η) where
  back : Gal(L/K) → (G.A.left ⟶ G.A.left)
  forth : Gal(L/K) → (G.A.left ⟶ G.A.left)
  m : Gal(L/K) → ℕ
  pos : ∀ σ, 0 < m σ
  back_linear : ∀ σ, RelativeLinear (𝓞 E) G.A G.A (baseAut σ⁻¹) (back σ)
  forth_linear : ∀ σ, RelativeLinear (𝓞 E) G.A G.A (baseAut σ) (forth σ)
  back_forth : ∀ σ, back σ ≫ forth σ = (m σ • 𝟙 G.A).left
  forth_back : ∀ σ, forth σ ≫ back σ = (m σ • 𝟙 G.A).left

namespace Comparisons
variable {G : GoodModel E L η} (C : Comparisons K G)

lemma back_epi (σ : Gal(L/K)) : Epi (C.back σ) := by
  have := Variety.isIsogeny_globalOrderScalar G.A (C.m σ : 𝓞 E)
    (Nat.cast_ne_zero.mpr (C.pos σ).ne')
  rw [Nat.cast_smul_eq_nsmul] at this
  have : Epi (C.forth σ ≫ C.back σ) := by rw [C.forth_back]; exact Flat.epi_of_flat_of_surjective _
  exact epi_of_epi (C.forth σ) _

lemma forth_epi (σ : Gal(L/K)) : Epi (C.forth σ) := by
  have := Variety.isIsogeny_globalOrderScalar G.A (C.m σ : 𝓞 E)
    (Nat.cast_ne_zero.mpr (C.pos σ).ne')
  rw [Nat.cast_smul_eq_nsmul] at this
  have : Epi (C.back σ ≫ C.forth σ) := by rw [C.back_forth]; exact Flat.epi_of_flat_of_surjective _
  exact epi_of_epi (C.back σ) _

end Comparisons
end TorsionFields.Geometry.CMModel
