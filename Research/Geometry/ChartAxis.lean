import Research.Geometry.ChartAxisLocal
import Research.Geometry.ChartGridGeneric
import Research.Geometry.TameOrbit

/-! A prime-to-`p` exponent bound on the inverse level rules out any coordinate
of valuation at least two, by the primitive second roots on that axis. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry LubinCoordinates
open scoped PadicExtension

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] {C : Y.SplitChart P ι v J}

lemma finite_range_act [IsProper Y.π] (C : Y.SplitChart P ι v J) :
    (Set.range fun b => Y.act b P).Finite := by
  refine (Y.finite_return_points v (n := 1) Nat.one_pos).subset ?_
  rintro _ ⟨b, rfl⟩
  change Y.act (primeId v ^ 1) (Y.act b P) = Y.act b P
  rw [pow_one, Y.act_comm, C.fixed]

namespace Diagonal
variable [DecidableEq J] (B : C.Diagonal)

/-- Over a finite normal local field, only the primitive second polynomial
of the chosen axis needs to split. Use the integral closure in that field. -/
theorem not_sq_dvd_value_of_split {F : Type} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] [Normal ℚ_[p] F] [Algebra K F]
    (i : D →ₐ[K] F) (hi : i.toRingHom = (algebraMap ℚ_[p] F).comp ι)
    (a : Y.returnSubmonoid P)
    (hfix : ∀ γ : Gal(F/K), (∀ d, γ (i d) = i d) → ∀ {Q : Y.Pt F},
      Y.act a.val Q = Y.change i P → Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q)
    (j : J) (hs : ((secondPoly (B.unit j)).map (algebraMap ℚ_[p] F)).Splits) :
    ¬ (p : ℤ_[p]) ^ 2 ∣ B.value a j := by
  obtain ⟨x, σ, τ, hx, -, hστ, hm⟩ :=
    exists_moved_secondRoot (PadicExtension.Integers p F) F (B.isUnit j) hs
  exact B.not_sq_dvd_value_of_moved i hi a j x σ τ hx hστ hm hfix

variable [IsProper Y.π]

/-- A uniform exponent bound after field extension controls all diagonal
entries. The auxiliary extension and the integral model of its field are chosen here. -/
theorem not_sq_dvd_value_of_change_pow_factorial (a : Y.returnSubmonoid P)
    (hfix : ∀ (E : Type) [Field E] [Algebra K E] (i : D →ₐ[K] E) (γ : Gal(E/K)),
      (∀ d, γ (i d) = i d) → ∀ {Q : Y.Pt E}, Y.act a.val Q = Y.change i P →
        Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q) :
    ∀ j, ¬ (p : ℤ_[p]) ^ 2 ∣ B.value a j := by
  obtain ⟨F, hF, hg, -, hs, hKF, i, hi, -⟩ :=
    Y.exists_galois_split_lubin_fiber C.finite_range_act ι a.val B.unit
  exact fun j => B.not_sq_dvd_value_of_split i hi a (hfix F i) j (hs j)

/-- A grid for this return's entire geometric inverse level can be taken
at another embedding of `D`. Its exponent bound transfers to the local field. -/
theorem not_sq_dvd_value_of_split_grid [Algebra.IsAlgebraic K D]
    {F Ω : Type} [Field F] [Algebra K F] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (a : Y.returnSubmonoid P) {S : Set (Place K)} {i : D →ₐ[K] F}
    (G : Y.FiniteGrid a.val (Y.change i P) S p) (hS : S.Finite) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act a.val Q = Y.change (l.comp i) P →
      ∃ U : Y.Pt F, Y.change l U = Q) :
    ∀ j, ¬ (p : ℤ_[p]) ^ 2 ∣ B.value a j := by
  apply B.not_sq_dvd_value_of_change_pow_factorial a
  intro E _ _ k γ hγ Q hQ
  exact G.change_pow_factorial_of_split hS C.finite_range_act l hsplit k γ hγ hQ

/-- The prime of any other split chart for the same point has valuation
at most one on every axis here. The two coefficient embeddings may differ. -/
theorem not_sq_dvd_value_prime [Algebra.IsAlgebraic K D]
    {ι' : D →+* ℚ_[p]} {v' : Place K} {J' : Type} [Fintype J'] [DecidableEq J']
    {C' : Y.SplitChart P ι' v' J'} (B' : C'.Diagonal) :
    ∀ j, ¬ (p : ℤ_[p]) ^ 2 ∣ B.value C'.prime j := by
  apply B.not_sq_dvd_value_of_change_pow_factorial C'.prime
  intro E _ _ i γ hγ Q hQ
  exact B'.change_pow_factorial C.finite_range_act i γ hγ hQ

#print axioms not_sq_dvd_value_of_split
#print axioms not_sq_dvd_value_of_change_pow_factorial
#print axioms not_sq_dvd_value_of_split_grid
#print axioms not_sq_dvd_value_prime
end Diagonal
end TorsionFields.Geometry.Model.SplitChart
