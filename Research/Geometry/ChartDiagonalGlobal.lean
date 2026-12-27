import Research.Geometry.ChartDiagonalGlobalRank
import Research.Geometry.ChartTangentSeparateGlobal
import Research.Geometry.SplitChartExistence
import Research.Geometry.SplitChartUnramifiedUnit
import Research.Geometry.ChartBasisChange

/-! Simultaneous diagonal split charts at a smooth finite-orbit point.
The labels, including multiplicities, are the prescribed global geometric
characters. Only coordinates change, not the section or base morphism. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter IsLocalRing
open ReturnComparison Disk SplitPlaceTransport

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {I J : Type} [Fintype I] [Fintype J]

namespace SplitChart
variable {Y : Model K} {Z : Y.Pt D} {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K}
  (C : Y.SplitChart Z ι v I)

lemma g_eq_integerMap : C.g = sp (integerMap (ι.comp (algebraMap K D))) := by
  have h := C.section_over
  rw [Category.assoc, projection, pullback.condition, ← Category.assoc, C.section_eq,
    Category.id_comp] at h
  exact h

/-- Use generators of the section ideal as parameters before reindexing.
The isomorphism on generic first jets proves that there are precisely as
many parameters as prescribed basis vectors. -/
theorem exists_with_index (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    (hU : C.projection C.y ∈ U) (B : Module.Basis J D (Y.TangentSpace Z)) :
    ∃ C' : Y.SplitChart Z ι v J, C'.g = C.g ∧ C'.z ≫ C'.projection = C.z ≫ C.projection ∧
      C'.projection C'.y ∈ U := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have hs := formallySmooth_snd_of_mem U (g := C.g) (y := C.y) hU
  obtain ⟨r, φ, hr, hx⟩ := exists_smoothAt_chart C.section_eq rfl hs
  let C₀ : Y.SplitChart Z ι v (Fin _) :=
    ⟨C.g, C.center, C.norm_eq, C.z, C.section_eq, C.generic_eq, C.fixed, φ,
      φ.pointEquiv_section ℤ_[p] C.section_eq rfl hr hx⟩
  let e := Fintype.equivOfCardEq (C₀.card_eq_of_parameters r hr hx B)
  exact ⟨C₀.reindex e, rfl, rfl, hU⟩

end SplitChart

variable [NumberField D] (Y : Model K) [IsProper Y.π] (Z : Y.Pt D)
  (hZ : (Set.range fun a => Y.act a Z).Finite)
  (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)] (hU : Y.tangentPoint Z ∈ U) (he : Y.GenericEtaleOn U)
  [DecidableEq J] (B : Module.Basis J D (Y.TangentSpace Z))
  (χ : J → Y.returnSubmonoid Z →* Dˣ)
  (heig : ∀ j, (Y.tangentVector Z (B j)).Eigen (IdealCharacter.ofSubmonoid (χ j)))

include hZ hU he heig

/-- At every sufficiently large rational prime and every coefficient
embedding, obtain the diagonal chart over the given integral map, with
reduction in the specified smooth open. -/
theorem eventually_exists_diagonal_splitChart_over :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ (C : Y.SplitChart Z ι (center (ι.comp (algebraMap K D))) J) (A : C.Diagonal),
        C.g = sp (integerMap (ι.comp (algebraMap K D))) ∧ C.projection C.y ∈ U ∧
        ∀ a j, (A.value a j : ℚ_[p]) = ι (χ j a).val := by
  let d (a : Y.returnSubmonoid Z) (j : J) := (χ j a).val
  have hd := Y.tangentMatrix_of_geometric_eigen Z B χ heig
  filter_upwards [Y.eventually_exists_splitChart Z hZ U hU,
    Y.eventually_split_diagonal Z B d hd] with p hex hdiag _ ι
  obtain ⟨_, C₀, h₀⟩ := hex ι
  obtain ⟨C, hbase, _, hC⟩ := C₀.exists_with_index U h₀ B
  obtain ⟨W, μ, hμ⟩ := hdiag ι _ C
  obtain ⟨A, hA⟩ := C.exists_diagonal_changeBasis W μ (fun a => (hμ a).2)
    (C.jacobian_prime_eq_p_smul he hC)
  refine ⟨C.changeBasis W, A, hbase.trans C₀.g_eq_integerMap, hC, fun a j => ?_⟩
  rw [hA]
  exact (hμ a).1 j

theorem eventually_exists_diagonal_splitChart :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ (C : Y.SplitChart Z ι (center (ι.comp (algebraMap K D))) J) (A : C.Diagonal),
        ∀ a j, (A.value a j : ℚ_[p]) = ι (χ j a).val := by
  filter_upwards [Y.eventually_exists_diagonal_splitChart_over Z hZ U hU he B χ heig]
    with p hp _ ι
  obtain ⟨C, A, _, _, h⟩ := hp ι
  exact ⟨C, A, h⟩

#print axioms SplitChart.exists_with_index
#print axioms eventually_exists_diagonal_splitChart_over
#print axioms eventually_exists_diagonal_splitChart
end TorsionFields.Geometry.Model
