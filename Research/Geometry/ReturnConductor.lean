import Research.Geometry.OrbitAction
import Research.Geometry.ReturnComparison
import DivisionPoints.Ray.Unramified

/-! Return at a finite place kills the full inertia of the point's field.
The point is taken over its own field, so its conjugates there are distinct. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 AlgebraicGeometry IntermediateField NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

namespace Model
variable (Y : Model K)

lemma change_self_injective (E : IntermediateField K ℂ) [Normal K E] (Q : Y.Pt E)
    (he : Y.pointField (Y.change E.val Q) = E) :
    Function.Injective (fun σ : Gal(E/K) => Y.change σ.toAlgHom Q) := by
  intro σ τ
  obtain ⟨g,rfl⟩ := complex_restrict_surjective E σ
  obtain ⟨h,rfl⟩ := complex_restrict_surjective E τ
  intro e
  have hpt : Y.change g.toAlgHom (Y.change E.val Q) = Y.change h.toAlgHom (Y.change E.val Q) := by
    rw [Y.change_restrict,Y.change_restrict]
    exact congrArg (Y.change E.val) e
  have hfix := (Y.change_eq_change_iff _ _ _).mp hpt
  rw [he] at hfix
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply]
  exact hfix a a.property

/-- Comparison for every lift of Frobenius kills inertia in the point field.
The model need not be proper once comparison at `v` is known. -/
theorem conductor_avoids_compares {P : Y.Pt ℂ} [NumberField (Y.pointField P)]
    (hd : Y.Defined P) (h : Y.FiniteOrbit P)
    {f : Modulus K} (hf : (cft K).IsConductor (Y.pointField P) f)
    (Q : Y.Pt (Y.pointField P)) (hQ : Y.change (Y.pointField P).val Q = P)
    {v : Place K} (hc : Y.Compares Q v) : ¬ f.finite ≤ v.asIdeal := by
  let E := Y.pointField P
  have hE : FiniteDimensional K E := (Y.defined_iff _).mp hd
  have hA : IsAbelianGalois K E := Y.finiteOrbit_abelian P hd h
  refine DivisionPoints.Ray.not_finite_le_of_ramificationIdx_eq_one (cft K) E
    ⟨hE,hA.toIsGalois,fun _ _ => mul_comm' _ _⟩ hf v.asIdeal v.isPrime v.ne_bot ?_
  intro J hJ hJv
  have hv : J.LiesOver v.asIdeal := ⟨hJv.symm⟩
  let w : Place E := ⟨J,hJ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩
  obtain ⟨τ,hτ⟩ := exists_frobAt v w hv
  apply DivisionPoints.Ray.ramificationIdx_eq_one_of_inertia E v.asIdeal J hJ hJv
  intro σ hσ
  have he : FrobAt v w (σ * τ) := by
    refine ⟨hv,fun z => ?_⟩
    rw [mul_smul]
    have h₁ : σ • (τ • z) - τ • z ∈ J := hσ (τ • z)
    simpa only [sub_add_sub_cancel] using J.add_mem h₁ (hτ.2 z)
  have heq : σ * τ = τ := Y.change_self_injective E Q (by rw [hQ])
    ((hc w _ he).symm.trans (hc w _ hτ))
  exact mul_right_cancel (heq.trans (one_mul τ).symm)

/-- On a proper scheme, a return forces the point field to be unramified at
that place. This uses all Frobenius lifts at a single prolongation. -/
theorem conductor_avoids_return [IsProper Y.π] {P : Y.Pt ℂ} (hd : Y.Defined P)
    (h : Y.FiniteOrbit P) {f : Modulus K} (hf : (cft K).IsConductor (Y.pointField P) f)
    {v : Place K} (hr : Y.Returns P v) : ¬ f.finite ≤ v.asIdeal := by
  have := (Y.defined_iff _).mp hd
  have : NumberField (Y.pointField P) := NumberField.of_module_finite K _
  obtain ⟨Q,hQ⟩ := Y.descends_pointField P
  exact Y.conductor_avoids_compares hd h hf Q hQ (Y.compares_of_returns Q v
    ((Y.returns_change (Y.pointField P).val Q v).mp (by rwa [hQ])))

#print axioms conductor_avoids_compares
#print axioms conductor_avoids_return

end Model
end TorsionFields.Geometry
