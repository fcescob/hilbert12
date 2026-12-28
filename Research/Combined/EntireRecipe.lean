import Research.Combined.SelectedOrbit
import Research.Combined.SeriesSinc

/-! One affine line. The input of the entire function is a ground-record label.
The analytic coordinate does not contain the value to be recovered. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Atlas.PointAssembly IntermediateField
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

/-- The arithmetic record determines the argument by a fixed five-scalar expression.
The function on the line has a convergent expression at every complex input. -/
structure Realization (x : K) where
  coordinate : AnalyticExpression 5 0
  label : (Σ m : Modulus K, (exposedRayPointModel (cft K) m).Points) → ℕ
  injective : Function.Injective label
  reads : ∀ (m : Modulus K) (p : exposedRayProgram.Admissible m),
    coordinate.EvaluatesAt (fun i => algebraMap K ℂ (p.val.1 i))
      (label ⟨m,Quotient.mk _ p⟩ : ℂ)
  recordAt : ∀ (m : Modulus K) (p : (exposedRayPointModel (cft K) m).Points),
    ∃ a : PrimeTo m, Reads (label ⟨m,p⟩) m a.val ∧ idealClass m a = exposedRayPointClassEquiv (cft K) m p
  coefficients : ℕ → ℂ
  formula : Row coefficients
  bounded : ∃ B : ℝ, ∀ n, ‖coefficients n‖ ≤ B
  input : ∀ n (m : Modulus K) I, Reads n m I → coefficients n = selected (samples x) m I
  expression : AnalyticExpression 1 0
  evaluates : ∀ w : Fin 1 → ℂ, expression.EvaluatesAt w (sincInterpolation coefficients (w 0))

theorem exists_realization (h : Good x) : Nonempty (Realization x) := by
  obtain ⟨e,l,hi,hr,hd⟩ := exists_rayLabels (cft K)
  obtain ⟨w,hw,hb,hs⟩ := ground_coefficients h
  obtain ⟨a,ha⟩ := hw.sincInterpolation_expression hb
  exact ⟨⟨e,l,hi,hr,hd,w,hw,hb,hs,a,ha⟩⟩

namespace Realization
variable (D : Realization x)

def value (z : ℂ) := sincInterpolation D.coefficients z

theorem entire : Differentiable ℂ D.value := differentiable_sincInterpolation D.bounded

theorem stationary (n : ℕ) : deriv D.value n = 0 := deriv_sincInterpolation_natCast D.bounded n

private theorem analytic (z : Fin 1 → ℂ) : AnalyticAt ℂ (fun w : Fin 1 → ℂ => D.value (w 0)) z := by
  have h : AnalyticAt ℂ (fun w : Fin 1 → ℂ => w 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z
  exact (D.entire.analyticAt (z 0)).comp (f := fun w : Fin 1 → ℂ => w 0) h

def recipe : Recipe where
  points := exposedRayProgram
  geometry := affineIdentityPresentation 1
  coordinates := fun _ => D.coordinate
  functionCount := 1
  expressions := fun _ => D.expression

def functions : D.recipe.Functions where
  function _ := fun z : Fin 1 → ℂ => D.value (z 0)
  meromorphic _ := affineIdentity_isMeromorphic _ D.analytic
  agrees _ z _ _ hw _ := (D.evaluates z).functional hw
  dense_evaluation _ z _ := subset_closure ⟨Set.mem_univ _,(affineIdentity_regularAt _ _).mpr
    (D.analytic z),_, D.evaluates z⟩

def specialize (m : Modulus K) : D.recipe.Specialization D.functions m where
  model := exposedRayPointModel (cft K) m
  point p := fun _ : Fin 1 => (D.label ⟨m,p⟩ : ℂ)
  regular _ _ := (affineIdentity_regularAt _ _).mpr (D.analytic _)
  uniformization p := by
    let z : Fin 1 → ℂ := fun _ => (D.label ⟨m,Quotient.mk _ p⟩ : ℂ)
    exact ⟨z,Set.mem_univ _,fun _ => D.reads m p,rfl,fun _ => ⟨_,D.evaluates z⟩⟩

theorem at_label (h : Good x) (m : Modulus K) (p : (exposedRayPointModel (cft K) m).Points) :
    D.value (D.label ⟨m,p⟩) =
      ((cft K).artinEquiv m (exposedRayPointClassEquiv (cft K) m p) (seed x m) : ℂ) := by
  obtain ⟨a,hr,he⟩ := D.recordAt m p
  rw [value, sincInterpolation_natCast, D.input _ _ _ hr, selected_artin h a, he]

theorem contract (h : Good x) (m : Modulus K) : RayValueContract (cft K) m (D.specialize m) := by
  let M := exposedRayPointModel (cft K) m
  let e := exposedRayPointClassEquiv (cft K) m
  have he (i : Fin 1) (p : M.Points) :
      (D.specialize m).value i p = ((cft K).artinEquiv m (e p) (seed x m) : ℂ) :=
    D.at_label h m p
  have hm (i : Fin 1) (p : M.Points) : (D.specialize m).value i p ∈ ray m :=
    (he i p).symm ▸ ((cft K).artinEquiv m (e p) (seed x m)).property
  refine ⟨hm,le_antisymm ?_ ?_,?_⟩
  · apply adjoin_le_iff.mpr
    rintro _ ⟨⟨i,p⟩,rfl⟩
    exact hm i p
  · change ray m ≤ _
    have hb : (D.specialize m).value (0 : Fin 1) (e.symm 1) = seed x m := by
      rw [he,e.apply_symm_apply,map_one]
      rfl
    have hs : (seed x m : ℂ) ∈ (D.specialize m).values := ⟨⟨(0:Fin 1), e.symm 1⟩,hb⟩
    exact (seed_primitive h m).ge.trans (adjoin.mono K _ _ (Set.singleton_subset_iff.mpr hs))
  · intro a i p
    have hpt : (⟨(D.specialize m).value i p, hm i p⟩ : ray m) =
        (cft K).artinEquiv m (e p) (seed x m) := Subtype.ext (he i p)
    have hact : e (M.action a p) = idealClass m a * e p := exposedRayPointClassEquiv_action _ _ _ _
    change ((cft K).artinEquiv m (idealClass m a) (⟨_,hm i p⟩ : ray m) : ℂ) =
      (D.specialize m).value i (M.action a p)
    rw [hpt]
    refine Eq.trans ?_ (he i (M.action a p)).symm
    rw [hact,map_mul,AlgEquiv.mul_apply]

end Realization

/-- A single expression and one arithmetic point program over the whole ray tower. -/
theorem entire_recipe (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ (R : Recipe) (F : R.Functions) (S : ∀ m : Modulus K, R.Specialization F m),
      ∀ m, RayValueContract (cft K) m (S m) := by
  obtain ⟨x,hx⟩ := exists_good K
  obtain ⟨D⟩ := exists_realization hx
  exact ⟨D.recipe,D.functions,D.specialize,D.contract hx⟩

#print axioms entire_recipe
end TorsionFields.Combined
