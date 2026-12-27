import Research.Geometry.CMDefect
import Research.Geometry.CMTransfer
import Research.Geometry.CMResidues
import Research.Geometry.CMNormDivisorPrincipal

/-! Projective Frobenius data, with a bound independent of the length of a
word. `Balanced` is imposed on the normalized scalar, not on the adelic input. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped Classical

section Arch
variable {E : Type} [Field E] [NumberField E]

def Balanced (u : Eˣ) : Prop := ∀ i j : Emb E, ‖i u.val‖ = ‖j u.val‖

lemma Balanced.one : Balanced (1 : Eˣ) := fun _ _ => by rw [Units.val_one,map_one,map_one]

lemma Balanced.mul {u v : Eˣ} (hu : Balanced u) (hv : Balanced v) : Balanced (u*v) := by
  intro i j
  simp only [Units.val_mul,map_mul,norm_mul,hu i j,hv i j]

lemma Balanced.div {u v : Eˣ} (hu : Balanced u) (hv : Balanced v) : Balanced (u/v) := by
  intro i j
  simp only [Units.val_div_eq_div_val,map_div₀,norm_div,hu i j,hv i j]

lemma Balanced.pow {u : Eˣ} (hu : Balanced u) (n : ℕ) : Balanced (u^n) := by
  intro i j
  simp only [Units.val_pow_eq_pow_val,map_pow,norm_pow,hu i j]

/-- The factor left after dividing by the scalar of the return comparison. -/
def Certificate (h : ℕ) (b : 𝓞 E) (x : FiniteIdeleGroup E) (a : Eˣ) : Prop :=
  ∃ d : Eˣ, a.val ^ h = (b : E) * d.val ∧
    toPrincipalIdeal (𝓞 E) E d = FiniteIdeleGroup.fractionalIdeal x ^ h ∧ Balanced d

end Arch

section Norm
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (B : Row K)

/-- The finite idèle used on torsion is allowed to be corrected by a global
scalar of constant absolute value. This includes the case where the reflex
norm, but not the original idèle, is principal. -/
def Corrects (γ : Gal(ℂ/K)) (x : FiniteIdeleGroup (field B)) : Prop :=
  ∃ (t : IdeleGroup K) (y : (field B)ˣ), recK K t = γ.restrictNormal (KAb K) ∧
    Balanced y ∧ x = finiteNorm B t.2 * (IdeleGroup.principalIdele (field B) y).2

end Norm

section Comparisons
variable {K E L : Type} [Field K] [NumberField K] [Field E] [CMType E] [Field L]
  [NumberField L] [Algebra K L] {η : L →+* ℂ} {G : GoodModel E L η}
  (C : Comparisons K G)

namespace Comparisons

/-- A fixed choice of comparison over each element in the finite Galois group. -/
def returnFactor (σ : Gal(L/K)) : 𝓞 E :=
  (C.exists_back_power_scalar σ pow_card_eq_one).choose

lemma returnFactor_ne (σ : Gal(L/K)) : C.returnFactor σ ≠ 0 :=
  (C.exists_back_power_scalar σ pow_card_eq_one).choose_spec.1

lemma returnFactor_spec (σ : Gal(L/K)) :
    End.of (C.back σ) ^ Fintype.card Gal(L/K) = G.mulMap (C.returnFactor σ) :=
  (C.exists_back_power_scalar σ pow_card_eq_one).choose_spec.2

lemma defect_pow (σ τ : Gal(L/K)) : C.defect σ τ ^ Fintype.card Gal(L/K) *
    toUnit (C.returnFactor (σ*τ)) (C.returnFactor_ne _) =
    toUnit (C.returnFactor σ) (C.returnFactor_ne _) * toUnit (C.returnFactor τ) (C.returnFactor_ne _) :=
  cocycle_transfer (k := C.defect) (b := fun ρ => toUnit (C.returnFactor ρ) (C.returnFactor_ne _))
    C.cocycle (fun ρ => C.scalar_as_product ρ pow_card_eq_one (C.returnFactor_ne ρ)
      (C.returnFactor_spec ρ)) σ τ

end Comparisons
end Comparisons

namespace Comparisons
open scoped MonoidalCategory
variable {K E : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel E L L.val.toRingHom} (C : Comparisons K G)

/-- The congruence is simultaneous at all levels avoiding `m`. -/
def ActsAway (γ : Gal(ℂ/K)) (m : ℕ) (a : 𝓞 E) : Prop :=
  ∀ n : ℕ, n ≠ 0 → n.Coprime m → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
    specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ C.back (γ.restrictNormal L) = (a • P).left ≫ G.q.left

/-- A single scalar and its bounded return witness for an entire positive word. -/
def Word (γ : Gal(ℂ/K)) (m : ℕ) (x : FiniteIdeleGroup E) : Prop :=
  Integral x ∧ ∃ (a : 𝓞 E) (ha : a ≠ 0),
    Certificate (Fintype.card Gal(L/K)) (C.returnFactor (γ.restrictNormal L)) x (toUnit a ha) ∧
      C.ActsAway γ m a

end Comparisons
#print axioms Comparisons.defect_pow
end TorsionFields.Geometry.CMModel
