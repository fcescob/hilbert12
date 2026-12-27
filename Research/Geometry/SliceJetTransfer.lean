import Research.Geometry.SliceStalk
import Research.Geometry.JetEtaleTransfer
import Research.Geometry.SchemeJets

/-! Transfer of integral jet convergence through a morphism étale at the
horizontal point of a section. No étaleness is required on the special fibre. -/
namespace TorsionFields.Geometry.Disk
open CategoryTheory AlgebraicGeometry IsLocalRing Filter
open ReturnComparison Rigidity.InverseSpectrum

variable {X Z : Scheme.{0}}

/-- A commuting square at fixed points gives a commuting square of local rings. -/
lemma loop_stalkMap {h : X ⟶ Z} {u : X ⟶ X} {v : Z ⟶ Z} {y : X}
    (hu : u y = y) (hv : v (h y) = h y) (hc : u ≫ h = h ≫ v) :
    (loop u y hu).comp (h.stalkMap y).hom = (h.stalkMap y).hom.comp (loop v (h y) hv) := by
  apply sp_inj
  rw [← cancel_mono (Z.fromSpecStalk (h y)), sp_comp, sp_comp]
  simp only [sp, CommRingCat.ofHom_hom, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
    loop_fromSpecStalk, loop_fromSpecStalk_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hc]

variable {O : Type} [CommRing O] [IsLocalRing O] [IsDomain O] [IsNoetherianRing O]
  [Finite (ResidueField O)] {π : X ⟶ Spec (.of O)} [LocallyOfFiniteType π]
  {ρ : Z ⟶ Spec (.of O)} {z : Spec (.of O) ⟶ X} {I : Type*} {l : Filter I}
  {U : I → (X ⟶ X)} {V : I → (Z ⟶ Z)}
  (h : X ⟶ Z) (ho : h ≫ ρ = π) (hz : z ≫ π = 𝟙 _)
local notation "y₀" => z (closedPoint O)
include ho hz

/-- The comparison needs only formal unramifiedness after localizing at the
section primes. The target need not be smooth, or even locally Noetherian. -/
theorem jetsTendstoId_of_localRingHom
    (het : (Localization.localRingHom (sectionPrime (z ≫ h) (h y₀) rfl).asIdeal
      (sectionPrime z y₀ rfl).asIdeal (h.stalkMap y₀).hom
      (sectionPrime_stalkMap h (z := z) rfl)).FormallyUnramified)
    (hU : ∀ i, U i y₀ = y₀) (hV : ∀ i, V i (h y₀) = h y₀)
    (hu : ∀ᶠ i in l, z ≫ U i = z) (hcomm : ∀ᶠ i in l, U i ≫ h = h ≫ V i)
    (hjets : JetsTendstoId (sectionPrime (z ≫ h) (h y₀) rfl) l
      (fun i => loop (V i) (h y₀) (hV i))) :
    JetsTendstoId (sectionPrime z y₀ rfl) l (fun i => loop (U i) y₀ (hU i)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := finite_stalk_residue (z := z) rfl
  have hw : (z ≫ h) ≫ ρ = 𝟙 _ := by rw [Category.assoc, ho, hz]
  refine jetsTendstoId_of_formallyUnramified (sectionEval z y₀ rfl) (h.stalkMap y₀).hom
    (stalkBase ρ (h y₀)) rfl (sectionPrime_stalkMap h (z := z) rfl) ?_ het
    (hu.mono fun i hi => sectionEval_loop hi rfl (hU i))
    (hcomm.mono fun i hi => loop_stalkMap (hU i) (hV i) hi) hjets
  rw [sectionEval_stalkMap]
  exact RingHom.ext fun a => sectionEval_stalkBase hw rfl a

/-- Étaleness on any open containing the generic section point suffices to
transfer jets, even when both sections meet the bad locus on the special fibre. -/
theorem jetsTendstoId_of_etale
    (het : ∃ D : X.Opens, z (⊥ : PrimeSpectrum O) ∈ D ∧ Etale (D.ι ≫ h))
    (hU : ∀ i, U i y₀ = y₀) (hV : ∀ i, V i (h y₀) = h y₀)
    (hu : ∀ᶠ i in l, z ≫ U i = z) (hcomm : ∀ᶠ i in l, U i ≫ h = h ≫ V i)
    (hjets : JetsTendstoId (sectionPrime (z ≫ h) (h y₀) rfl) l
      (fun i => loop (V i) (h y₀) (hV i))) :
    JetsTendstoId (sectionPrime z y₀ rfl) l (fun i => loop (U i) y₀ (hU i)) := by
  obtain ⟨D, hD, he⟩ := het
  exact jetsTendstoId_of_localRingHom h ho hz
    (sectionPrime_localRingHom_of_etale h rfl hD) hU hV hu hcomm hjets

#print axioms loop_stalkMap
#print axioms jetsTendstoId_of_localRingHom
#print axioms jetsTendstoId_of_etale
end TorsionFields.Geometry.Disk
