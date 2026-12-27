import Research.Geometry.TransientLocusSupport
import Research.Geometry.ComponentPowers

/-! A least closed exceptional locus for the cofinite block test. Unlike a
closed subsystem it need be invariant only at almost all primes. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter StableImage

/-- Isolate a component in the relative topology of a nonempty closed set. -/
private lemma exists_relative_component_open {X : Scheme.{0}} [NoetherianSpace X]
    {B : Set X} (hB : IsClosed B) (hb : B.Nonempty) :
    ∃ x ∈ B, closure {x} ∈ componentsIn B ∧
      ∃ V : X.Opens, x ∈ V ∧ B ∩ V ⊆ closure {x} := by
  obtain ⟨y, hy⟩ := hb
  have : QuasiSober B := hB.isClosedEmbedding_subtypeVal.quasiSober
  let p := genericPoints.ofComponent
    ⟨_, irreducibleComponent_mem_irreducibleComponents (⟨y, hy⟩ : B)⟩
  obtain ⟨O, ho, ⟨q, hq⟩, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure {p.val}) p.property
  obtain ⟨V, hV, e⟩ := hB.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.isOpen_iff.mp ho
  have hp : p.val ∈ O := (specializes_iff_mem_closure.mpr (hsub hq)).mem_open ho hq
  refine ⟨p.val.val, p.val.property, closure_mem_componentsIn_of_genericPoint hB p.property,
    ⟨V, hV⟩, show p.val ∈ Subtype.val ⁻¹' V by rwa [e], ?_⟩
  rintro z ⟨hz, hzV⟩
  have hzO : (⟨z, hz⟩ : B) ∈ O := by rw [← e]; exact hzV
  exact specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr (hsub hzO)).map continuous_subtype_val)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K) (S : Set (Row K))

private def testOff (B : Set Y.genericFiber) : Prop :=
  ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ, Y.FiniteOrbit P →
    Y.supportPoint P ∉ B → Y.BlockTest S ℓ 1 P

/-- The intersection of any two exceptional sets is exceptional, so a minimal
closed exceptional set is least. -/
private lemma exists_least_testOff :
    ∃ B : Set Y.genericFiber, IsClosed B ∧ Y.testOff S B ∧
      ∀ C : Set Y.genericFiber, IsClosed C → Y.testOff S C → B ⊆ C := by
  have : NoetherianSpace Y.genericFiber := Y.geometricFiber_noetherian K
  let A : Set (Closeds Y.genericFiber) := {B | Y.testOff S B}
  have ht : ⊤ ∈ A := by
    change Y.testOff S Set.univ
    unfold testOff
    exact Eventually.of_forall fun _ _ _ h ↦ (h trivial).elim
  obtain ⟨B, hb, hmin⟩ := wellFounded_lt.has_min A ⟨⊤, ht⟩
  change Y.testOff S B at hb
  refine ⟨B, B.2, hb, fun C hc hC ↦ ?_⟩
  let D : Closeds Y.genericFiber := ⟨(B : Set Y.genericFiber) ∩ C, B.2.inter hc⟩
  have hD : D ∈ A := by
    change Y.testOff S D
    filter_upwards [hb, hC] with ℓ h₁ h₂ P ho hP
    by_cases h : Y.supportPoint P ∈ B
    · exact h₂ P ho fun h' ↦ hP ⟨h, h'⟩
    · exact h₁ P ho h
  have hle : D ≤ B := Set.inter_subset_left
  have he := hle.eq_or_lt.resolve_right (hmin D hD)
  exact fun _ hx ↦ (show _ ∈ D from he.ge hx).2

variable [IsProper Y.π]

/-- If the generic map is onto, every failure has a finite-orbit predecessor
which also fails the same test. -/
private lemma testOff_image {B : Set Y.genericFiber} (hb : Y.testOff S B) (a : Id K)
    (ha : Function.Surjective (Y.geometricEnd K a)) : Y.testOff S (Y.geometricEnd K a '' B) := by
  filter_upwards [hb] with ℓ hℓ P ho hP
  obtain ⟨Q, rfl⟩ := Y.act_surjective_of_genericEnd a ha P
  refine (hℓ Q ((Y.finiteOrbit_act_iff a Q).mp ho) ?_).act a
  exact fun hQ ↦ hP ⟨_, hQ, (Y.supportPoint_act a Q).symm⟩

/-- Local tests at the generic points fixed by almost all prime operators
suffice for a single cofinite set of rational blocks, uniformly in the point. -/
theorem eventually_blockTest_of_cofinite_fixed_open
    (hlocal : ∀ x : Y.genericFiber,
      (∀ᶠ v : Place K in cofinite, Y.geometricEnd K (primeId v) x = x) →
      ∃ U : Y.genericFiber.Opens, x ∈ U ∧ ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ,
        Y.supportPoint P ∈ U → Y.supportPoint P ∈ closure {x} → Y.FiniteOrbit P →
          Y.BlockTest S ℓ 1 P) :
    ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.BlockTest S ℓ 1 P := by
  have : NoetherianSpace Y.genericFiber := Y.geometricFiber_noetherian K
  obtain ⟨B, hB, hb, least⟩ := Y.exists_least_testOff S
  suffices B = ∅ by
    subst B
    filter_upwards [hb] with ℓ hℓ P ho
    exact hℓ P ho (Set.notMem_empty _)
  by_contra hne
  obtain ⟨x, hx, hxc, V, hxV, hV⟩ :=
    exists_relative_component_open hB (Set.nonempty_iff_ne_empty.mpr hne)
  have bad (W : Y.genericFiber.Opens) (hxW : x ∈ W) :
      ¬ ∀ᶠ ℓ : Place ℚ in cofinite, ∀ P : Y.Pt ℂ, Y.FiniteOrbit P →
        Y.supportPoint P ∈ B ∩ W → Y.BlockTest S ℓ 1 P := by
    intro good
    have hsmall : Y.testOff S (B ∩ (W : Set Y.genericFiber)ᶜ) := by
      filter_upwards [hb, good] with ℓ hℓ hW P ho hP
      by_cases h : Y.supportPoint P ∈ B
      · exact hW P ho ⟨h, by_contra fun hn ↦ hP ⟨h, hn⟩⟩
      · exact hℓ P ho h
    exact (least _ (hB.inter W.isOpen.isClosed_compl) hsmall hx).2 hxW
  have hpoint : ∃ P : Y.Pt ℂ, Y.FiniteOrbit P ∧ Y.supportPoint P ∈ B ∩ V := by
    by_contra hn
    exact bad V hxV (.of_forall fun _ P ho hP ↦ (hn ⟨P, ho, hP⟩).elim)
  obtain ⟨P, ho, hP⟩ := hpoint
  have hs : x ⤳ Y.supportPoint P := specializes_iff_mem_closure.mpr (hV hP)
  have hfix : ∀ᶠ v : Place K in cofinite, Y.geometricEnd K (primeId v) x = x := by
    filter_upwards [Y.eventually_geometricEnd_surjective K, Y.eventually_geometricEnd_supportPoint ho]
      with v hv he
    let f := Y.geometricEnd K (primeId v)
    have : IsFinite f := Y.isFinite_geometricEnd K _
    have him : f '' B = B := image_eq_of_subset_image f.continuous hB
      (least _ (f.isClosedMap _ hB) (Y.testOff_image S hb _ hv))
    have hp := Y.geometricEnd_pow_fixes_of_permutes (finite_componentsIn B)
      (permutes_components f hB him) hxc
    have hfB : f x ∈ B := him.le ⟨x, hx, rfl⟩
    have hfV : f x ∈ V := (hs.map f.continuous).mem_open V.isOpen (he.symm ▸ hP.2)
    exact Y.geometricEnd_eq_of_power_fixed (Nat.factorial_pos _) hp
      (specializes_iff_mem_closure.mpr (hV ⟨hfB, hfV⟩))
  obtain ⟨U, hxU, good⟩ := hlocal x hfix
  apply bad (V ⊓ U) ⟨hxV, hxU⟩
  filter_upwards [good] with ℓ hℓ Q hQ hmem
  exact hℓ Q hmem.2.2 (hV ⟨hmem.1, hmem.2.1⟩) hQ

#print axioms eventually_blockTest_of_cofinite_fixed_open
end TorsionFields.Geometry.Model
