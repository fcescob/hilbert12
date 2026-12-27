import Research.Geometry.TowerCharacters
import Research.Geometry.TangentMatrixCoordinates
import Research.Geometry.SemisimpleFamilyContinuity

/-! Simultaneous semisimplicity. The auxiliary ordinary place is allowed to
depend on the finite coefficient extension and a single operator. Its residue
prime has to avoid the support of that operator, not of the entire monoid. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 NumberField Filter Multiplicative Module SemisimpleFamily
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  {S : Submonoid (Id K)} (Y : Model K) [AlgebraicGeometry.IsProper Y.π]
  (P : Y.Pt ℂ) {n : Type} [Fintype n] [DecidableEq n] (M : S →* Matrix n n D)

/-- The arithmetic and matrix data needed at one auxiliary prime. -/
structure TowerTest (E : Type) [Field E] [Algebra D E] (a : S) where
  L : Type
  [field : Field L]
  [number : NumberField L]
  [galois : IsGalois ℚ L]
  e : E →+* L
  p : ℕ
  [prime : Fact p.Prime]
  odd : 2 < p
  ι : L →+* ℚ_[p]
  j : Emb K → K →ₐ[ℚ] L
  inj : Function.Injective j
  m : Modulus K
  level : m.finite ≤ Ideal.span {(p : 𝓞 K)}
  realPlaces : m.realPlaces = Finset.univ
  covers : ContainsRay S m
  away : a.val.val ∈ PrimeTo m
  v : Place K
  support : Y.UnramifiedTower P v m
  converges : Tendsto (fun b => (M b).map ((ι.comp e).comp (algebraMap D E)))
    (Y.towerFilter P v S) (𝓝 1)

attribute [instance] TowerTest.field TowerTest.number TowerTest.galois TowerTest.prime

variable {Y P M}

omit [NumberField D] in
theorem TowerTest.additive_zero {E : Type} [Field E] [Algebra D E] {a : S}
    (T : Y.TowerTest P M E a) (ho : Y.FiniteOrbit P)
    (χ : S →* Eˣ) (ψ : S →* Multiplicative E) (w z : n → E) (k : n)
    (hw : w k = 1) (hz : z k = 0)
    (hχ : ∀ b, (χ b).val = extend E (M b) w k)
    (hψ : ∀ b, (ψ b).toAdd = extend E (M b) z k / (χ b).val) : (ψ a).toAdd = 0 := by
  have hw' := tendsto_embedded_entry (T.ι.comp T.e) w k T.converges
  have hz' := tendsto_embedded_entry (T.ι.comp T.e) z k T.converges
  rw [hw,map_one] at hw'
  rw [hz,map_zero] at hz'
  let φ : S →* Multiplicative T.L := T.e.toAddMonoidHom.toMultiplicative.comp ψ
  have ht : Tendsto (fun b => T.ι (φ b).toAdd) (Y.towerFilter P T.v S) (𝓝 0) := by
    have hl := hz'.div hw' one_ne_zero
    rw [zero_div] at hl
    refine hl.congr fun b => ?_
    change _ = (T.ι.comp T.e) (ψ b).toAdd
    rw [hψ,hχ,map_div₀]; rfl
  have he := Y.additive_zero_of_tendsto ho T.support T.realPlaces T.covers T.ι T.j
    T.level T.odd T.inj φ ht a T.away
  exact T.e.injective (he.trans (map_zero T.e).symm)

/-- Neither a global splitting field for the family nor an a priori
semisimplicity assumption on each prime is used. -/
theorem semisimple_of_towerTests (ho : Y.FiniteOrbit P) (hu : ∀ a, IsUnit (M a))
    (h : ∀ (E : IntermediateField D (AlgebraicClosure D)), FiniteDimensional D E →
      ∀ a : S, Nonempty (Y.TowerTest P M E a)) :
    ∀ a, Module.End.IsSemisimple (Matrix.toLin' (M a)) := by
  by_contra! hbad
  obtain ⟨E,hE,χ,ψ,w,z,k,hw,hz,_,_,hχ,hψ,a,ha⟩ := finite_additive_character M hu hbad
  obtain ⟨T⟩ := h E hE a
  exact ha (T.additive_zero ho χ ψ w z k hw hz hχ hψ)

/-- Existence of an actual basis of tangent eigenvectors, after a single
finite scalar extension. -/
theorem eigenbasis_of_towerTests [Algebra K D] (Z : Y.Pt D) (ho : Y.FiniteOrbit P)
    (hu : ∀ a, IsUnit (Y.tangentAction Z a))
    (h : ∀ (E : IntermediateField D (AlgebraicClosure D)), FiniteDimensional D E →
      ∀ a : Y.returnSubmonoid Z, Nonempty (Y.TowerTest P
        (Y.tangentMatrix Z (Module.finBasis D (Y.TangentSpace Z))) E a)) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧ NumberField E ∧
      ∃ (C : Basis (Fin (finrank D (Y.TangentSpace Z))) E
          (Y.TangentSpace (Y.change (IsScalarTower.toAlgHom K D E) Z)))
        (χ : Fin (finrank D (Y.TangentSpace Z)) → Y.returnSubmonoid Z →* Eˣ),
        ∀ j, (Y.tangentVector _ (C j)).Nonzero ∧
          (Y.tangentVector _ (C j)).Eigen (IdealCharacter.ofSubmonoid (χ j)) := by
  let B := Module.finBasis D (Y.TangentSpace Z)
  have hs := semisimple_of_towerTests ho (M := Y.tangentMatrix Z B)
    (fun a => Y.tangentMatrix_isUnit Z B (hu a)) h
  exact Y.exists_tangent_eigenbasis Z hu (fun a =>
    (isSemisimple_toMatrix_iff B _).mp (hs a))

#print axioms semisimple_of_towerTests
#print axioms eigenbasis_of_towerTests
end TorsionFields.Geometry.Model
