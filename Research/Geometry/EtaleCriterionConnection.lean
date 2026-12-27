import Mathlib.RingTheory.Kaehler.Basic

/-! Lie differentiation of relative Kähler differentials along a derivation on the
source which lies over a derivation on the base. -/

noncomputable section
namespace TorsionFields.Geometry.EtaleCriterion

open KaehlerDifferential Finsupp

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra A B] [Algebra k B]
  {d : A → A} (δ : Derivation k B B)

/-- Differentiate a formal sum of terms `b dc`, before imposing the relations. -/
private def onSums (A : Type*) [CommRing A] [Algebra A B] : (B →₀ B) →+ Ω[B⁄A] :=
  liftAddHom fun c =>
    { toFun := fun b => δ b • D A B c + b • D A B (δ c)
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, add_smul, add_add_add_comm] }

private lemma onSums_single (b c : B) :
    onSums δ A (single c b) = δ b • D A B c + b • D A B (δ c) := by
  unfold onSums
  rw [liftAddHom_apply_single]
  rfl

private lemma onSums_smul (b : B) (v : B →₀ B) :
    onSums δ A (b • v) = δ b • linearCombination B (D A B) v + b • onSums δ A v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, map_add, smul_add, smul_add,
      add_add_add_comm]
  | single c a =>
    rw [smul_single, smul_eq_mul, onSums_single, onSums_single, linearCombination_single,
      Derivation.leibniz, add_smul, smul_add, smul_eq_mul, smul_eq_mul, mul_comm a,
      smul_smul, smul_smul, smul_smul, add_comm (_ • D A B c), add_assoc]

variable {δ} (hδ : ∀ a, δ (algebraMap A B a) = algebraMap A B (d a))

include hδ in
private lemma onSums_ker :
    (linearCombination B (D A B)).toAddMonoidHom.ker ≤ (onSums δ A).ker := by
  intro v hv
  change v ∈ LinearMap.ker (linearCombination B (D A B)) at hv
  rw [kerTotal_eq, kerTotal] at hv
  rw [AddMonoidHom.mem_ker]
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hv
  · rintro _ ((⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨a, rfl⟩)
    · simp [onSums_single]
    · simp only [map_sub, map_add, onSums_single, Derivation.map_one_eq_zero, zero_smul,
        one_smul, zero_add, Derivation.leibniz, smul_eq_mul, sub_eq_zero]
      ac_rfl
    · simp [onSums_single, hδ]
  · intro v w _ _ hv hw
    rw [map_add, hv, hw, zero_add]
  · intro b v hv hv'
    change v ∈ kerTotal A B at hv
    rw [← kerTotal_eq, LinearMap.mem_ker] at hv
    rw [onSums_smul, hv, hv', smul_zero, smul_zero, zero_add]

/-- The additive connection induced by a compatible derivation of `B`. -/
def connection : Ω[B⁄A] →+ Ω[B⁄A] :=
  AddMonoidHom.liftOfRightInverse (linearCombination B (D A B)).toAddMonoidHom _
    (Function.rightInverse_surjInv (linearCombination_surjective A B))
    ⟨onSums δ A, onSums_ker hδ⟩

private lemma connection_sum (v : B →₀ B) :
    connection hδ (linearCombination B (D A B) v) = onSums δ A v :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

lemma connection_smul (b : B) (ω : Ω[B⁄A]) :
    connection hδ (b • ω) = δ b • ω + b • connection hδ ω := by
  obtain ⟨v, rfl⟩ := linearCombination_surjective A B ω
  rw [← map_smul, connection_sum, onSums_smul, connection_sum]

lemma connection_smul_D (b c : B) :
    connection hδ (b • D A B c) = δ b • D A B c + b • D A B (δ c) := by
  rw [← linearCombination_single B b c, connection_sum, onSums_single]

lemma connection_smul_base (a : A) (ω : Ω[B⁄A]) :
    connection hδ (a • ω) = d a • ω + a • connection hδ ω := by
  rw [← IsScalarTower.algebraMap_smul B a ω, connection_smul, hδ,
    IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]

include hδ in
lemma derivation_smul_base (a : A) (b : B) : δ (a • b) = d a • b + a • δ b := by
  rw [Algebra.smul_def, Derivation.leibniz, hδ, IsScalarTower.algebraMap_smul,
    smul_eq_mul, mul_comm, ← Algebra.smul_def, add_comm]

#print axioms connection_smul_D
#print axioms connection_smul_base
end TorsionFields.Geometry.EtaleCriterion
