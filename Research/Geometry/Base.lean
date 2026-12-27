import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic

/-! Integral Frobenius systems and their fields of values. The test for
Frobenius is on *all* affine test schemes over the residue field, including
nonreduced ones. We use complex geometric points descending to a number field
so that the resulting intermediate fields live in the same ambient field as
the signed ray class theory. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IntermediateField
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]
abbrev Place := IsDedekindDomain.HeightOneSpectrum (𝓞 K)
abbrev Id := (Ideal (𝓞 K))⁰
abbrev Base := Spec (CommRingCat.of (𝓞 K))

variable {K}

def primeId (v : Place K) : Id K :=
  ⟨v.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩

abbrev norm (v : Place K) := Nat.card (𝓞 K ⧸ v.asIdeal)

def genericMap (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] :
    Spec (CommRingCat.of F) ⟶ Base K :=
  Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap (𝓞 K) K)))

/-- The restriction to the fiber over `v` is its absolute norm-power
Frobenius. This is the Yoneda test on affine schemes in that fiber. -/
def FrobeniusAt {X : Scheme.{0}} (π : X ⟶ Base K) (ψ : X ⟶ X) (v : Place K) : Prop :=
  ∀ (R : Type) [CommRing R] (i : 𝓞 K →+* R), v.asIdeal ≤ RingHom.ker i →
    ∀ (F : R →+* R), (∀ x, F x = x ^ norm v) →
    ∀ (P : Spec (CommRingCat.of R) ⟶ X), P ≫ π = Spec.map (CommRingCat.ofHom i) →
      P ≫ ψ = Spec.map (CommRingCat.ofHom F) ≫ P

/-- A flat separated finite-type scheme with a commuting ideal action. The
operators are indexed by the free commutative monoid of nonzero ideals, not
by the invertible elements of any particular ray class monoid. -/
structure Model (K : Type) [Field K] [NumberField K] where
  X : Scheme.{0}
  π : X ⟶ Base K
  [flat : Flat π]
  [separated : IsSeparated π]
  [finiteType : LocallyOfFiniteType π]
  [qc : QuasiCompact π]
  ψ : Id K → (X ⟶ X)
  over : ∀ a, ψ a ≫ π = π
  one : ψ 1 = 𝟙 X
  mul : ∀ a b, ψ (a*b) = ψ a ≫ ψ b
  frobenius : ∀ v, FrobeniusAt π (ψ (primeId v)) v

attribute [instance] Model.flat Model.separated Model.finiteType Model.qc

namespace Model
variable (Y : Model K)

abbrev genericFiber := pullback Y.π (genericMap K K)

def dim := topologicalKrullDim Y.genericFiber

abbrev Pt (F : Type) [Field F] [Algebra K F] :=
  {P : Spec (CommRingCat.of F) ⟶ Y.X // P ≫ Y.π = genericMap K F}

lemma commute (a b : Id K) : Y.ψ a ≫ Y.ψ b = Y.ψ b ≫ Y.ψ a := by
  rw [← Y.mul,← Y.mul,mul_comm]

def act {F : Type} [Field F] [Algebra K F] (a : Id K) (P : Y.Pt F) : Y.Pt F :=
  ⟨P.val ≫ Y.ψ a,by rw [Category.assoc,Y.over,P.property]⟩

@[simp] lemma act_one {F : Type} [Field F] [Algebra K F] (P : Y.Pt F) : Y.act 1 P = P := by
  apply Subtype.ext
  simp [act,Y.one]

lemma act_mul {F : Type} [Field F] [Algebra K F] (a b : Id K) (P : Y.Pt F) :
    Y.act (a*b) P = Y.act b (Y.act a P) := by
  apply Subtype.ext
  simp only [act,Y.mul,Category.assoc]

def change {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    (i : F →ₐ[K] E) (P : Y.Pt F) : Y.Pt E :=
  ⟨Spec.map (CommRingCat.ofHom i.toRingHom) ≫ P.val,by
    rw [Category.assoc,P.property,genericMap,genericMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => i.commutes _))⟩

lemma change_act {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    (i : F →ₐ[K] E) (a : Id K) (P : Y.Pt F) : Y.change i (Y.act a P) = Y.act a (Y.change i P) := by
  apply Subtype.ext
  exact (Category.assoc ..).symm

variable [Algebra K ℂ]

def Defined (P : Y.Pt ℂ) : Prop := ∃ L : IntermediateField K ℂ,
  FiniteDimensional K L ∧ ∃ Q : Y.Pt L, Y.change L.val Q = P

def FiniteOrbit (P : Y.Pt ℂ) : Prop := (Set.range fun a => Y.act a P).Finite

/-- All functions regular near the image of the geometric point, not just
functions on the (possibly proper) whole scheme. -/
def coords (P : Y.Pt ℂ) : Set ℂ :=
  {z | ∃ (U : Y.X.Opens) (h : ⊤ ≤ P.val ⁻¹ᵁ U) (s : Γ(Y.X,U)),
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom ((P.val.appLE U ⊤ h).hom s) = z}

def pointField (P : Y.Pt ℂ) : IntermediateField K ℂ := adjoin K (Y.coords P)

def fieldOf (p : Y.Pt ℂ → Prop) : IntermediateField K ℂ :=
  ⨆ P : Y.Pt ℂ, ⨆ (_ : Y.Defined P ∧ p P), Y.pointField P

def finiteField : IntermediateField K ℂ := Y.fieldOf Y.FiniteOrbit

theorem fieldOf_le_iff (p : Y.Pt ℂ → Prop) (E : IntermediateField K ℂ) :
    Y.fieldOf p ≤ E ↔ ∀ P, Y.Defined P → p P → Y.pointField P ≤ E := by
  simp only [fieldOf,iSup_le_iff,and_imp]

end Model
end TorsionFields.Geometry
