import Research.Geometry.OpenTestRay
import Research.Geometry.OpenChartPointDescent
import Research.Geometry.OpenDiskEtaleFinite
import Research.Geometry.OpenDiskLimit

/-! The return monoid contains a ray on which every operator is a formal
automorphism. One finite list of unramified tests suffices for this step. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Hilbert12
open ReturnComparison Disk OpenDisk Rigidity.InverseSpectrum PrimeSpectrum
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [complex : Algebra K ℂ] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J]
  (C : Y.OpenChart v p O J)

include complex

/-- The arithmetic center is a genuine number-field point. Extend its return
identities back over the complete DVR using separation, not properness. -/
theorem exists_ray_returning (m : Modulus K) :
    ∃ n : Modulus K, m.Divides n ∧ rayMonoid n ≤ C.returning := by
  let i := algebraMap O (FractionRing O)
  have hi := IsFractionRing.injective O (FractionRing O)
  obtain ⟨D,_,_,_,Z,e,hZ⟩ := C.root_descends i hi
  let ρ : D →ₐ[K] ℂ := IsAlgClosed.lift
  have him : Y.tangentPoint (Y.change ρ Z) = C.image (OpenDisk.origin O J) := by
    rw [Y.tangentPoint_change,← C.root_image i hi,hZ]
    exact congrArg Z.val (comap_closedPoint e).symm
  obtain ⟨ho,hd⟩ := C.preperiodic_image ⟨0,rfl⟩ _ him
  obtain ⟨n,hn,h⟩ := Y.exists_fixing_ray hd ho m
  refine ⟨n,hn,fun a ha => (C.mem_returning _).mpr ?_⟩
  apply section_fixed_of_generic (F := FractionRing O) C.section_eq (C.uπ a)
  apply C.pb.hom_ext
  · have hf : Y.act a Z = Z := Y.change_injective ρ (by rw [Y.change_act,h a ha])
    have he : Z.val ≫ Y.ψ a = Z.val := congrArg Subtype.val hf
    rw [Category.assoc,Category.assoc,C.uq,Category.assoc,← Category.assoc C.z,
      ← Category.assoc]
    change (sp i ≫ C.root) ≫ Y.ψ a = sp i ≫ C.root
    rw [hZ,Category.assoc,he]
  · simp only [Category.assoc,C.uπ]

private theorem refine_tests (t : Finset (PrimeSpectrum (R O J)))
    (ht : ↑t ⊆ inverseOrbit C.D.f (OpenDisk.origin O J)) (m : Modulus K) :
    ∃ n : Modulus K, m.Divides n ∧ ∀ a : C.returning, a.val ∈ rayMonoid n →
      ∀ P ∈ t, ∀ u, C.endo a u - u ∈ P.asIdeal := by
  induction t using Finset.induction_on with
  | empty => exact ⟨m,m.divides_reflexive,by simp⟩
  | @insert x t _ ih =>
    obtain ⟨n,hn,h⟩ := ih (fun _ hx => ht (Finset.mem_insert_of_mem hx))
    have hx := ht (Finset.mem_insert_self x t)
    obtain ⟨P,hP⟩ := C.exists_point_image hx
    obtain ⟨ho,hd⟩ := C.preperiodic_image hx P hP
    obtain ⟨l,hl,hf⟩ := Y.exists_fixing_ray hd ho n
    refine ⟨l,⟨hl.1.trans hn.1,hn.2.trans hl.2⟩,fun a ha Q hQ => ?_⟩
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact (C.image_fixed_iff a P hP).mp (hf a.val ha)
    · exact h a (rayMonoid_le hl ha) Q hQ

variable [Finite (ResidueField O)] [DecidableEq J]

theorem exists_unit_ray : ∃ (m : Modulus K) (h : rayMonoid m ≤ C.returning),
    ∀ a : rayMonoid m, IsUnit (C.linear (Submonoid.inclusion h a)) := by
  have hd := C.D.descendant_density C.D.etaleAt_origin
    (show OpenDisk.origin O J ∈ inverseOrbit C.D.f (OpenDisk.origin O J) from ⟨0,rfl⟩)
  obtain ⟨t,ht,hu⟩ := finite_tests_isUnit_jacobian hd
  obtain ⟨m,_,hm⟩ := C.exists_ray_returning (narrowModulus K)
  obtain ⟨n,hn,h⟩ := C.refine_tests t ht m
  let i := (rayMonoid_le hn).trans hm
  refine ⟨n,i,fun a => ?_⟩
  exact hu (C.endo (Submonoid.inclusion i a)) (h _ a.property)

#print axioms exists_ray_returning
#print axioms exists_unit_ray
end TorsionFields.Geometry.Model.OpenChart
