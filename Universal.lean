import Universal.Effective
import Universal.WindCongruences
import Universal.Example
import Universal.Prime.Acceleration
import Universal.Coefficients
import Universal.PrimitiveUnit
import Universal.TaylorArithmetic
import Universal.CyclicFactors
import Universal.RationalArguments

/-! One universal analytic formula. All parameters of the function are the
literal ones in `Universal.Core`; no extension, modulus or existence theorem
enters it. The ground recipe takes an ordinary quotient, not an Artin isomorphism.
Only the separate acceleration field uses the critical-line theorem. -/
noncomputable section
namespace TorsionFields
open IntermediateField Hilbert12 Ground Budget Module Filter
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

structure SpecialValues (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) : Prop where
  fields : Result x hx
  periods : ∀ k (p : Block k), (∀ a, p.R (algebraMap K ℂ x) 1 a ∈ KAb K) ∧
    p.C (algebraMap K ℂ x) 1 ∈ KAb K
  cyclic : ∀ k (p : Block k), let L := K⟮p.C (algebraMap K ℂ x) 1⟯;
    FiniteDimensional K L ∧ IsAbelianGalois K L ∧ IsCyclic Gal(L/K)
  compositum : ∀ n, levelField x hx n = adjoin K (periodGenerators x n)
  representatives : ∀ m, 2 ≤ m → ∀ U : (AdjoinRoot (Polynomial.cyclotomic m K))ˣ,
    (∀ h : m = 2, ∀ v : K →+* ℝ, |v x| ≤ 1 → 0 < v (quadraticValue h U)) →
    ∀ᶠ k in Filter.atTop, ∃ p : Block k, p.m = m ∧ ∃ V : (AdjoinRoot (Polynomial.cyclotomic m K))ˣ,
      1 + AdjoinRoot.mk (Polynomial.cyclotomic m K) (p.polynomial x) =
        ↑U * (V : AdjoinRoot (Polynomial.cyclotomic m K)) ^ m
  coefficients : Fourier.Coefficients x hx
  motion : ∀ n [NeZero n] (σ : Gal(ℂ/K)), ∃ D : ℂ → ℤ, WindCongruences x hx n σ D ∧
    (∀ c, 0 ≤ D c ∧ D c < ((max n 2).factorial : ℤ)) ∧ (Function.support D).Finite ∧
    ∃ γ : Path (1 : ℂ) 1, Winds (algebraMap K ℂ x) γ D ∧ ∀ q : ℂ, q^n = 1 →
      let q' := q ^ (cyc n σ.toRingEquiv).val.val
      Continues γ (germ (algebraMap K ℂ x) q') (rolled n (algebraMap K ℂ x) q' D) ∧
        σ (F (algebraMap K ℂ x) q) = rolled n (algebraMap K ℂ x) q' D 1
  inputs : Nonempty (Data x)
  effective : ∀ (A : Data x) (L : IntermediateField K ℂ) [FiniteDimensional K L]
    [IsAbelianGalois K L], L ≤ signedField x → ∀ (m : Modulus K), L ≤ ray m →
      (∀ n ≥ sufficientOrder A m (finrank K L), ∀ z : ℂ, IsPrimitiveRoot z n →
        TraceConclusion L (F (algebraMap K ℂ x) z)) ∧
      (∀ n [NeZero n], level A m (finrank K L) ≤ n → TraceConclusion L (primitiveMean (algebraMap K ℂ x) n)) ∧
      (∀ n ≥ level A m (finrank K L), L ≤ K⟮F (algebraMap K ℂ x) (principal n)⟯)
  quotient : ∀ (A : Data x) (m : Modulus K) (G : Type) [Group G] [Fintype G]
    (q : RayClass m →* G) (hq : Function.Surjective q),
    Ray.target q ≤ signedField x → Ray.Arithmetic q hq A

theorem specialValues (x : K) (hgen : ℚ⟮x⟯ = ⊤) (hx : ‖algebraMap K ℂ x‖ < 1) : SpecialValues x hx := by
  refine ⟨specialization x hgen hx,fun _ p => period_abelian_values x hx p,
    fun _ p => p.cyclic_C x hx,level_compositum x hx,primitive_representatives hgen hx,
    Fourier.coefficients hgen hx,?_,nonempty_data hgen,
    fun A _ _ _ hl _ hm => arbitrary_target A hx hl hm,
    fun A _ _ _ _ q hq hl => Ray.arithmetic q hq A hx hl⟩
  intro n _ σ
  obtain ⟨D,hD,hbound,_,hf⟩ := exists_windCongruences x hx n σ
  exact ⟨D,hD,hbound,hf,hD.point_rule hf⟩

/-- The precise analytic formulation of the manuscript, not a claim about
additional automorphy, Stark units, or a historical criterion of naturality. -/
structure Manuscript : Prop where
  analytic : AnalyticConclusion
  taylor : ∀ i j k, algebraMap ℚ ℂ (taylorCoefficient i j k) =
    iteratedDeriv i (fun X => iteratedDeriv k (fun w => iteratedDeriv j
      (fun q => germ X q w) 1) 0) 0 / ((i.factorial : ℂ) * j.factorial * k.factorial)
  meanWeights : ∀ n [NeZero n], (1 ≤ primitiveConstant n ∧ ∃ r : ℚ, (r:ℂ) = primitiveConstant n) ∧
    ∀ k ≤ n, 0 < primitiveWeight n k ∧ ∃ r : ℚ, (r:ℂ) = primitiveWeight n k
  signed : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (x : K),
    ℚ⟮x⟯ = ⊤ → ∀ hx : ‖algebraMap K ℂ x‖ < 1, SpecialValues x hx
  every_field : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], ∃ x : K, Unrestricted x
  acceleration : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (x : K),
    ‖algebraMap K ℂ x‖ < 1 → ∀ (A : Data x) (m : Modulus K) n [NeZero n],
      ∃ p : Plan A m n, Short p
  concrete : Five.Example

theorem manuscript : Manuscript :=
  ⟨analytic_conclusion,taylorArithmetic,fun n _ =>
    ⟨⟨one_le_primitiveConstant n,Fourier.rational_primitiveConstant n⟩,
      fun k hk => ⟨primitiveWeight_pos hk,Fourier.rational_primitiveWeight n k⟩⟩,
    fun _ _ _ _ x => specialValues x,universal_generation,
    fun _ _ _ _ _ => short_plan,Five.example_verified⟩

#print axioms manuscript
end TorsionFields
