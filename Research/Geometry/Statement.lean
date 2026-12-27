import Research.Geometry.Periodic
import Research.Types
import Research.TypeDimension
import Universal.FixedField
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.AdeleBaseChange
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteGlobalArtinSurjectivity

/-! Statement of the exact proper-field problem, with actual scheme morphisms,
standard signed ray groups, arithmetic idelic reciprocity and an integral
dimension bound. The rows are viewed on the embeddings of K itself: a CM row
chooses one embedding in each pair for *every* conjugate of conjugation.
No choice of a list of CM extensions, or even a splitting field, is needed. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField AlgebraicGeometry GlobalClassFieldTheory.Reciprocity
open scoped Classical TensorProduct Pointwise IsMulCommutative
open TorsionFields.Rigidity.CM

abbrev Emb (K : Type) [Field K] [NumberField K] := K →ₐ[ℚ] ℂ
abbrev Aut := Gal(ℂ/ℚ)
abbrev cc : Aut := Complex.conjAe.restrictScalars ℚ

variable {K : Type} [Field K] [NumberField K]

scoped instance embAction : MulAction Aut (Emb K) where
  smul g τ := g.toAlgHom.comp τ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma emb_smul_apply (g : Aut) (τ : Emb K) (x : K) : (g • τ) x = g (τ x) := rfl

scoped instance embTransitive : MulAction.IsPretransitive Aut (Emb K) where
  exists_smul_eq i j := by
    obtain ⟨σ,hσ⟩ := exists_complex_aut_between i j
    exact ⟨σ,AlgHom.ext hσ⟩

lemma cc_mul : cc * cc = 1 := by
  exact AlgEquiv.ext fun z => starRingEnd_self_apply z

abbrev Row (K : Type) [Field K] [NumberField K] := Set (Emb K)

def HalfRow (B : Row K) : Prop := ∀ g : Aut, IsHalf (MulAut.conj g cc • ·) B

def Allowed (d : ℕ) (B : Row K) : Prop :=
  B = Set.univ ∨ (HalfRow B ∧ (MulAction.orbit Aut B).ncard ≤ 2*d)

/-- On this tensor product use the same scalar structure as the relative
idèle decomposition (completion of the identity map on the base field). -/
scoped instance (priority := high) adicRatAlgebra (v : Place ℚ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  @IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion _ _ _ ℚ ℚ _ _ _ _ v (Algebra.id ℚ)

abbrev Local (v : Place ℚ) (L : Type) [Field L] [Algebra ℚ L] := v.adicCompletion ℚ ⊗[ℚ] L

/-- The rational-place tensor decomposition keeps all primes above `v` together. -/
def component (K : Type) [Field K] [NumberField K] (v : Place ℚ) :
    IdeleGroup K →* (Local v K)ˣ :=
  (RelativeIdeleGroup.finiteComponent (K := ℚ) (L := K) v).comp
    (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K)).symm.toMonoidHom

def atEmbedding (v : Place ℚ) (τ : Emb K) : (Local v K)ˣ →* (Local v ℂ)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) τ).toMonoidHom

/-- The tensor factor ℂ is used just as a splitting algebra. No archimedean
completion or choice of one prolongation of `v` enters the test. -/
def weightNorm (n : Emb K → ℤ) (v : Place ℚ) : IdeleGroup K →* (Local v ℂ)ˣ where
  toFun t := character (fun τ => atEmbedding v τ (component K v t)) n
  map_one' := by simp [character]
  map_mul' t s := by simp [character,mul_zpow,Finset.prod_mul_distrib]

def diag (v : Place ℚ) : ℂˣ →* (Local v ℂ)ˣ := localFieldIdeleInclusion (K := ℚ) (L := ℂ) v

/-- The scalar must be the same global element at every rational place. -/
def diagonal (n : Emb K → ℤ) : Subgroup (IdeleGroup K) where
  carrier := {t | ∃ b : ℂˣ, ∀ v, weightNorm n v t = diag v b}
  one_mem' := ⟨1,fun v => by rw [map_one,map_one]⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,fun v => by rw [map_mul,map_mul,hx,hy]⟩
  inv_mem' := by
    rintro a ⟨x,hx⟩
    exact ⟨x⁻¹,fun v => by rw [map_inv,map_inv,hx]⟩

variable [Algebra K ℂ]

def recK (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : IdeleGroup K →* Gal(KAb K/K) :=
  (MulEquiv.inv (Gal(KAb K/K))).toMonoidHom.comp
    (infiniteGlobalArtinMonoidHom K (KAb K)).toMonoidHom

lemma recK_surjective : Function.Surjective (recK K) :=
  (MulEquiv.inv _).surjective.comp (infiniteGlobalArtinMonoidHom_surjective K (KAb K))

def rowField (B : Row K) : IntermediateField K ℂ :=
  IntermediateField.lift (F := KAb K) (fixedField ((diagonal (indicator B)).map (recK K)))

def rowFields (S : Set (Row K)) : IntermediateField K ℂ := ⨆ B ∈ S, rowField B

def realCyclotomic (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : IntermediateField K ℂ :=
  adjoin K {z | ∃ t : ℂ, IsOfFinOrder t ∧ z = t + t⁻¹}

def Realizes (d : ℕ) (L : IntermediateField K ℂ) : Prop :=
  ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.dim ≤ ↑d ∧ Y.periodicField = L

def Classified (d : ℕ) (L : IntermediateField K ℂ) : Prop :=
  ∃ (H : IntermediateField K ℂ) (_ : FiniteDimensional K H) (_ : IsAbelianGalois K H)
    (S : Set (Row K)), S.Nonempty ∧ (∀ B ∈ S, Allowed d B) ∧ L = H ⊔ rowFields S

/-- The main equivalence, with no geometric, transcendence, or CM background
assumptions placed on the input. -/
def ExactProperFields (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : Prop :=
  (∀ Y : Model K, IsProper Y.π → Y.periodicField = Y.finiteField) ∧
  (∀ L : IntermediateField K ℂ,
    (∃ Y : Model K, IsProper Y.π ∧ Y.dim = 0 ∧ Y.periodicField = L) ↔
      FiniteDimensional K L ∧ IsAbelianGalois K L) ∧
  rowField (Set.univ : Row K) = realCyclotomic K ∧
  ∀ (d : ℕ), 0 < d → ∀ L : IntermediateField K ℂ, Realizes d L ↔ Classified d L

end TorsionFields.Geometry
