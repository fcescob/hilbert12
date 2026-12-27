import Research.Geometry.CMAffineCoverGeneration
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-! Affine neighborhoods of finite subsets of abelian schemes over Dedekind
rings, and invariant affine covers for arbitrary finite group actions. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.WeakNeron.TorsionPolarization
open TauCeti.InvariantQuotient AffineCover
open scoped Classical
set_option maxHeartbeats 600000

universe v
variable {R : Type} [CommRing R] [IsDedekindDomain R]
  (A : Over (Spec (.of R))) [IsAbelianScheme A]

omit [IsDedekindDomain R] in
private theorem separated_abelian : A.left.IsSeparated := by
  rw [A.left.isSeparated_iff, ← terminal.comp_from A.hom]
  infer_instance

/-- Each point has an affine neighborhood cut out by a section of a
line generated everywhere: take the square of the reduced complement. -/
private theorem affineGenerated (x : A.left) :
    ∃ (I : Type) (L : LineBundle A.left I),
      (∀ y : A.left, ∃ U : A.left.Opens, Cut A L U ∧ y ∈ U) ∧
      ∃ U : A.left.Opens, x ∈ U ∧ IsAffineOpen U ∧ Cut A L U := by
  have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
  have : A.left.IsSeparated := separated_abelian A
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨L,u,cut,_⟩ := exists_affine_section R U hu ⟨x,hx⟩ (uniqueFactorizationMonoid_stalk_of_smooth A.hom)
  have cu : Cut A L U := ⟨u,cut⟩
  exact ⟨_,L.mul L,generatedSquare cu ⟨x,hx⟩,U,hx,hu,cu.sq⟩

/-- Tensor the finitely many generated lines. At each point retain its
own affine cut as one factor, using any nonvanishing sections for the rest. -/
private theorem commonLine (F : Finset A.left) :
    ∃ (I : Type) (L : LineBundle A.left I),
      (∀ y : A.left, ∃ U : A.left.Opens, Cut A L U ∧ y ∈ U) ∧
      ∀ x ∈ F, ∃ U : A.left.Opens, x ∈ U ∧ IsAffineOpen U ∧ Cut A L U := by
  induction F using Finset.induction_on with
  | empty =>
    have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
    obtain ⟨I,L,gen,_⟩ := affineGenerated A (genericPoint A.left)
    exact ⟨I,L,gen,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨I,L,genL,cover⟩ := ih
    obtain ⟨J,M,genM,V,ha,hv,cv⟩ := affineGenerated A a
    refine ⟨_,L.mul M,fun y ↦ ?_,fun x hx ↦ ?_⟩
    · obtain ⟨U,cu,hu⟩ := genL y
      obtain ⟨W,cw,hw⟩ := genM y
      exact ⟨_,cu.mul cw,hu,hw⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · obtain ⟨U,cu,hu⟩ := genL x
        exact ⟨U ⊓ V,⟨hu,ha⟩,inf_comm V U ▸ cu.affineInf hv,cu.mul cv⟩
      · obtain ⟨U,hxU,hu,cu⟩ := cover x hx
        obtain ⟨W,cw,hw⟩ := genM x
        exact ⟨U ⊓ W,⟨hxU,hw⟩,cw.affineInf hu,cu.mul cw⟩

/-- Every finite set of points of an abelian scheme over a Dedekind domain
has a common affine open neighborhood. Points may lie in different fibres. -/
theorem exists_affineOpen_of_finite (F : Set A.left) (hF : F.Finite) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ F ⊆ U := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
    obtain ⟨U,hu,_,_⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (genericPoint A.left))
    exact ⟨U,hu,Set.empty_subset _⟩
  obtain ⟨_,L,_,h⟩ := commonLine A hF.toFinset
  obtain ⟨U,hu,hit⟩ := affineOfCuts hF.toFinset (Set.Finite.toFinset_nonempty hF |>.mpr ne) L h
  exact ⟨U,hu,fun x hx ↦ hit x (hF.mem_toFinset.mpr hx)⟩

/-- No compatibility with the base or the group law is needed. In
particular the finite action can permute primes over the smaller field. -/
theorem hasInvariantAffineCover {G : Type v} [Group G] [Finite G] (σ : G →* Aut A.left) :
    HasInvariantAffineCover σ := by
  have : A.left.IsSeparated := separated_abelian A
  intro x
  obtain ⟨U,hu,hx⟩ := exists_affineOpen_of_finite A _ (Set.finite_range fun a : G ↦ (σ a).hom x)
  let W := ⨅ a : G, (σ a).hom ⁻¹ᵁ U
  have mem {y : A.left} : y ∈ W ↔ ∀ a : G, (σ a).hom y ∈ U := by
    simp [W, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  have aff (a : G) : IsAffineOpen ((σ a).hom ⁻¹ᵁ U) := by
    have : IsIso (σ a).hom := (σ a).isIso_hom
    exact hu.preimage (σ a).hom
  refine ⟨⟨W, IsAffineOpen.iInf aff,
    Scheme.Opens.isInvariant_iff.mpr fun b ↦ ?_⟩,mem.mpr (fun a ↦ hx ⟨a,rfl⟩)⟩
  ext y
  change (σ b).hom y ∈ W ↔ y ∈ W
  rw [mem,mem, ← (Equiv.mulRight b).forall_congr_right (q := fun a ↦ (σ a).hom y ∈ U)]
  simp [Aut.Aut_mul_def]
  rfl

#print axioms exists_affineOpen_of_finite
#print axioms hasInvariantAffineCover
end TorsionFields.Geometry.CMModel
