import Universal.ValueOrbit
import Universal.RealSignature
import Universal.FiniteImage
import Universal.MeanSpectrum
import OrbitField

noncomputable section
namespace TorsionFields
open IntermediateField
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]

def trivialAt (x : K) (n : ℕ) (σ : Gal(ℂ/K)) : Prop :=
  eps σ.toRingEquiv = 1 ∧ ∀ k ≤ n, ∀ p : Block k,
    p.phase (algebraMap K ℂ x) σ.toRingEquiv = 1

/-- The kernel intersection of the actual phase characters through n, including i. -/
def levelKernel (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (n : ℕ) : Subgroup Gal(ℂ/K) :=
  (epsHom.comp (lifted K)).ker ⊓ ⨅ k, ⨅ _ : k ≤ n, ⨅ p : Block k, (p.phaseHom x hx).ker

lemma mem_levelKernel (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (n : ℕ) (σ : Gal(ℂ/K)) :
    σ ∈ levelKernel x hx n ↔ trivialAt x n σ := by
  simp only [levelKernel, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker, trivialAt]
  rfl

/-- The field cut out by the sign and all primitive-order characters, not by F. -/
def levelField (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (n : ℕ) : IntermediateField K ℂ :=
  algebraicClosure K ℂ ⊓ fixedField (levelKernel x hx n)

/-- The maximal abelian extension viewed as a set in the specified embedding. -/
def abelianValues (K : Type) [Field K] [Algebra K ℂ] : Set ℂ :=
  {z | ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧ IsAbelianGalois K L ∧ z ∈ L}

/-- The fixed set of products of any two conjugations at the small real places.
For an involution, equality of the two images is precisely the fixed condition. -/
def signedValues (x : K) : Set ℂ :=
  {z | z ∈ abelianValues K ∧ EvenAtSmall x (fun σ => σ z)}

structure ExactFields (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) (n : ℕ) [NeZero n] : Prop where
  mean : K⟮primitiveMean (algebraMap K ℂ x) n⟯ = levelField x hx n
  joint : ∀ q : ℂ, IsPrimitiveRoot q n →
    IntermediateField.adjoin K ({q,F (algebraMap K ℂ x) q} : Set ℂ) = levelField x hx n ⊔ K⟮q⟯
  single : K⟮F (algebraMap K ℂ x) (principal n)⟯ = levelField x hx n ⊔ K⟮principal n⟯

end TorsionFields
