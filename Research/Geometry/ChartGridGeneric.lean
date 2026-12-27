import Research.Geometry.ChartTransport
import Research.Geometry.ChartGrid
import Research.Geometry.SplitFieldGrid
import Research.Geometry.TameOrbitIntegers

/-! The inverse level in the generic fiber, and its size and Galois exponent
at any embedding of the center. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart.Diagonal
open AlgebraicGeometry IsLocalRing LubinCoordinates
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [hp : Fact p.Prime] {Y : Model K} [IsProper Y.π] {P : Y.Pt D}
  {ι : D →+* ℚ_[p]} {v : Place K} {J : Type} [Fintype J] [DecidableEq J]
  {C : Y.SplitChart P ι v J} (B : C.Diagonal)
  {E : Type} [Field E] [Algebra K E]

section Local
variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Algebra ℤ_[p] R]
  [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap ℤ_[p] R)]
  {F : Type} [Field F] [Algebra K F] [Algebra R F] [IsFractionRing R F]
  [Algebra ℤ_[p] F] [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] R F] [IsScalarTower ℤ_[p] ℚ_[p] F]
  (i : D →ₐ[K] F) (hi : i.toRingHom = (algebraMap ℚ_[p] F).comp ι)

/-- The whole generic first level, even before adjoining all the roots. -/
def genericFirstEquiv :
    {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P} ≃ (∀ j, B.FirstRoot R j) :=
  (C.firstFiberEquiv R i hi).symm.trans (B.firstEquiv R)

theorem genericFirstEquiv_act (a : Y.returnSubmonoid P)
    (Q : {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P}) (j : J) :
    B.genericFirstEquiv R i hi (Y.actOnFiber (primeId v)
      (show Y.act a.val (Y.change i P) = Y.change i P from (Y.changeReturn P i a).property) Q) j =
      B.firstAction a j (B.genericFirstEquiv R i hi Q j) := by
  have he : (C.firstFiberEquiv R i hi).symm (Y.actOnFiber (primeId v)
      (show Y.act a.val (Y.change i P) = Y.change i P from (Y.changeReturn P i a).property) Q) =
      C.firstPostcomp a ((C.firstFiberEquiv R i hi).symm Q) :=
    Subtype.ext (C.firstFiberEquiv_symm_act R i hi a Q)
  rw [genericFirstEquiv, Equiv.trans_apply, he, B.firstEquiv_postcomp]
  rfl

variable [CharP (ResidueField R) p]
  (hs : ∀ j, ((firstPoly (B.unit j)).map (algebraMap ℚ_[p] F)).Splits)

/-- All returns act coordinatewise, including those divisible by the split prime. -/
def finiteGrid : Y.FiniteGrid (primeId v) (Y.change i P) ∅ p := by
  have hc (j : J) : Nat.card (B.FirstRoot R j) = p := natCard_firstRoots R (B.isUnit j) (hs j)
  refine ⟨J, B.FirstRoot R, fun j => Nat.finite_of_card_ne_zero ((hc j).trans_ne hp.out.ne_zero),
    hc, B.firstZero R, B.genericFirstEquiv R i hi, (B.genericFirstEquiv R i hi).injective, ?_⟩
  intro a _ ha j
  let b : Y.returnSubmonoid P := ⟨a, Y.change_injective i (by rw [Y.change_act, ha])⟩
  exact ⟨B.firstAction b j, B.firstAction_zero b j, fun Q => B.genericFirstEquiv_act R i hi b Q j⟩

include R hi hs

/-- The count over the fraction field requires splitting of the first polynomials only. -/
theorem card_firstFiber_inter (S : Set (Y.returnSubmonoid P)) :
    Nat.card {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P ∧
      ∀ a ∈ S, Y.act a.val Q = Y.change i P} =
        p ^ (Finset.univ.filter fun j => ∀ a ∈ S, (p : ℤ_[p]) ∣ B.value a j).card := by
  refine Eq.trans ?_ (B.card_firstLevel_killed R hs S)
  apply Nat.card_congr
  let u (Q : Y.Pt F) := ∀ a ∈ S, Y.act a.val Q = Y.change i P
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ u).symm.trans
    ((C.firstFiberEquiv R i hi).symm.subtypeEquiv ?_)
  intro Q
  exact forall_congr' fun a => forall_congr' fun _ => by
    rw [← C.firstFiberEquiv_symm_toGeneric R i hi Q, C.toGeneric_act_iff]

/-- If the field represents the geometric inverse level, the count is unchanged
under an arbitrary embedding of `D` in an algebraically closed field. -/
theorem card_firstFiber_inter_of_split [Algebra.IsAlgebraic K D] [IsAlgClosed E]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (hP : (Set.range fun a => Y.act a P).Finite) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act (primeId v) Q = Y.change (l.comp i) P →
      ∃ U : Y.Pt F, Y.change l U = Q) (t : D →ₐ[K] E) (S : Set (Y.returnSubmonoid P)) :
    Nat.card {Q : Y.Pt E // Y.act (primeId v) Q = Y.change t P ∧
      ∀ a ∈ S, Y.act a.val Q = Y.change t P} =
        p ^ (Finset.univ.filter fun j => ∀ a ∈ S, (p : ℤ_[p]) ∣ B.value a j).card := by
  have he := Y.card_act_fiber_inter_of_split hP i l hsplit t (Subtype.val '' S)
  simp only [Set.forall_mem_image] at he
  exact he.symm.trans (B.card_firstFiber_inter R i hi hs S)

end Local

open scoped PadicExtension
variable [Algebra.IsAlgebraic K D] (hP : (Set.range fun a => Y.act a P).Finite)
include hP

/-- In particular, this counts the simultaneous inverse fiber at every complex
embedding, without a chosen embedding of the local splitting field into `ℂ`. -/
theorem card_firstFiber_inter_over [IsAlgClosed E] (t : D →ₐ[K] E)
    (S : Set (Y.returnSubmonoid P)) :
    Nat.card {Q : Y.Pt E // Y.act (primeId v) Q = Y.change t P ∧
      ∀ a ∈ S, Y.act a.val Q = Y.change t P} =
        p ^ (Finset.univ.filter fun j => ∀ a ∈ S, (p : ℤ_[p]) ∣ B.value a j).card := by
  obtain ⟨F, hF, -, hs, -, _, i, hi, _, l, -, hsplit⟩ :=
    Y.exists_galois_split_lubin_fiber hP ι (primeId v) B.unit
  exact B.card_firstFiber_inter_of_split (PadicExtension.Integers p F) i hi hs hP l hsplit t S

include B in
/-- The first grid at one split place bounds the Galois exponent at every
other embedding of the center, with no restriction on the target field. -/
theorem change_pow_factorial (t : D →ₐ[K] E) (γ : Gal(E/K)) (hγ : ∀ x, γ (t x) = t x)
    {Q : Y.Pt E} (hQ : Y.act (primeId v) Q = Y.change t P) :
    Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q := by
  obtain ⟨F, hF, -, hs, -, _, i, hi, _, l, -, hsplit⟩ :=
    Y.exists_galois_split_lubin_fiber hP ι (primeId v) B.unit
  exact (B.finiteGrid (PadicExtension.Integers p F) i hi hs).change_pow_factorial_of_split
    Set.finite_empty hP l hsplit t γ hγ hQ

#print axioms genericFirstEquiv
#print axioms genericFirstEquiv_act
#print axioms finiteGrid
#print axioms card_firstFiber_inter
#print axioms card_firstFiber_inter_of_split
#print axioms card_firstFiber_inter_over
#print axioms change_pow_factorial
end TorsionFields.Geometry.Model.SplitChart.Diagonal
