import Research.Geometry.TowerWeightLaw
import Research.Geometry.ChartDiagonalGlobal
import Research.Geometry.GridWeights
import Research.Geometry.MovingWeight
import Research.Geometry.LinearizedJets

/-! Data of an arithmetic anchor, and the differential convergence condition
used to pass from the anchor to other finite orbits. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Hilbert12 Filter DiagonalKernel
open TorsionFields.Rigidity.CM
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  (Y : Model K)

/-- The arithmetic support, on the generic fibre over the original field. -/
abbrev supportPoint (P : Y.Pt D) : Y.genericFiber := Y.genericPoint P (IsLocalRing.closedPoint D)

/-- Fixing the point is an eventual assertion. Only these returns need to
be fed to its tangent representation. -/
def onReturns (P : Y.Pt D) (A : Level K → Id K) : Filter (Y.returnSubmonoid P) :=
  comap Subtype.val (map A atTop)

lemma eventually_onReturns_iff (P : Y.Pt D) (A : Level K → Id K) (p : Y.returnSubmonoid P → Prop) :
    (∀ᶠ a in Y.onReturns P A, p a) ↔ ∀ᶠ n in atTop, ∀ h : A n ∈ Y.returnSubmonoid P, p ⟨A n,h⟩ := by
  rw [onReturns,eventually_comap,eventually_map]
  apply eventually_congr
  refine Eventually.of_forall fun n => ⟨fun h h' => h ⟨A n,h'⟩ rfl,?_⟩
  rintro h ⟨a,ha⟩ (e : a = A n)
  subst a
  exact h ha

variable [NumberField D]

/-- Convergence in one frame at all places over a rational block. -/
def FirstOrder (P : Y.Pt D) (ℓ : Place ℚ) (A : Level K → Id K) : Prop :=
  (∀ᶠ n in atTop, Y.act (A n) P = P) ∧
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Module.Basis J D (Y.TangentSpace P)),
    ∀ w : Above D ℓ, Tendsto (fun a => (Y.tangentMatrix P B a).map
      (algebraMap D (w.val.adicCompletion D))) (Y.onReturns P A) (𝓝 1)

variable [Algebra K ℂ]

/-- All the local calculations may use the same coefficient field, but
subsequent points are allowed to require a larger one. -/
def DiffId (P : Y.Pt ℂ) (ℓ : Place ℚ) (A : Level K → Id K) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
    (i : E →ₐ[K] ℂ) (Z : Y.Pt E), Y.change i Z = P ∧ Y.FirstOrder Z ℓ A

/-- The size of the row set is not the dimension: repeated labels count
with multiplicity in the frame and only once in the product of fields. -/
structure WeightedFrame (Z : Y.Pt D) (i : D →ₐ[K] ℂ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  basis : Module.Basis J D (Y.TangentSpace Z)
  χ : J → Y.returnSubmonoid Z →* Dˣ
  eigen : ∀ k, (Y.tangentVector Z (basis k)).Eigen (IdealCharacter.ofSubmonoid (χ k))
  j : Emb K → K →ₐ[ℚ] D
  labels : ∀ τ, (i.restrictScalars ℚ).comp (j τ) = τ
  m : Modulus K
  b : J → ℕ
  pos : ∀ k, 0 < b k
  row : J → Row K
  allowed : ∀ k, Allowed (Fintype.card J) (row k)
  law : ∀ k, ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k)
    ((b k : ℤ) • indicator (row k))
  p : ℕ
  [prime : Fact p.Prime]
  ι : D →+* ℚ_[p]
  v : Place K
  support : Y.UnramifiedTower (Y.change i Z) v m
  converges : ∀ k, Tendsto (fun a => ι (χ k a).val)
    (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1)

attribute [instance] WeightedFrame.fin WeightedFrame.dec WeightedFrame.prime

/-- The coefficient field is required to split both the frame and the
embeddings of the original field. -/
def HasRows (P : Y.Pt ℂ) (S : Set (Row K)) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
    (i : E →ₐ[K] ℂ) (Z : Y.Pt E) (C : Y.WeightedFrame Z i), Y.change i Z = P ∧ Set.range C.row = S

/-- All the primes of the original field over the rational place. -/
def ReturnsAbove (P : Y.Pt ℂ) (ℓ : Place ℚ) : Prop :=
  ∀ v : Place K, finitePlaceBelow (K := ℚ) v = ℓ → Y.Returns P v

/-- One ordinary return in some frame; the arithmetic place witnessing
nonresonance need not be the place where germs will be compared. -/
def HasNonresonantReturn (P : Y.Pt D) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Module.Basis J D (Y.TangentSpace P))
    (a : Y.returnSubmonoid P) (d : J → D),
    Y.tangentMatrix P B a = Matrix.diagonal d ∧ LinearizedJets.Nonresonant d

#print axioms eventually_onReturns_iff
end TorsionFields.Geometry.Model
