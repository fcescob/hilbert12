import Research.Geometry.OpenChartKernel
import Research.Geometry.OpenChartWitt
import Research.Geometry.KernelResiduePairs
import Research.Geometry.SplitPlaceTransport
import Research.Geometry.StableClosureImage

/-! Uniform containment for arbitrary Frobenius systems. No compactification,
surjectivity of the ideal operators, or periodicity of the points is assumed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter TopologicalSpace
open ReturnComparison SplitPlaceTransport KernelResidue
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)

/-- One congruence level controls every geometric point of the given subset. -/
private def ControlsOn (S : Set Y.X) (n : Modulus K) : Prop :=
  ∀ a b : PrimeTo n, idealClass n a = idealClass n b →
    KernelRatio (allRows K) (awayId a) (awayId b) → ∀ P : Y.Pt ℂ,
      Y.tangentPoint P ∈ S → Y.act (awayId a) P = Y.act (awayId b) P

private lemma ControlsOn.mono {Y : Model K} {S : Set Y.X} {m n : Modulus K}
    (h : Y.ControlsOn S m) (hm : m.Divides n) : Y.ControlsOn S n := by
  intro a b hab
  exact h (primeToMap hm a) (primeToMap hm b) (by rw [← rayClassMap_idealClass,← rayClassMap_idealClass,hab])

private theorem controls_component [IsReduced Y.X] {S : Set Y.X}
    (hS : S ∈ irreducibleComponents Y.X) : ∃ n : Modulus K, Y.ControlsOn S n := by
  obtain ⟨U,_,hU,_,hs,hy⟩ := Y.exists_smooth_component_open hS
  have hbad := eventually_cofinite.mp hy
  obtain ⟨p,hp,hsplit,⟨W⟩,hgood,_⟩ := SplitValuations.exists_split
    (K := K) (D := KernelResidue.D K) (Finset.range 3) hbad.toFinset ∅
  have hodd : 2 < p.val := Nat.not_lt.mp (mt Finset.mem_range.mpr hp)
  let ι := SplitPlaceTransport.embedding hsplit W.property
  let a := ι.comp (KernelResidue.j K (IsAlgClosed.lift : Emb K)).toRingHom
  let w := SplitPlaceTransport.center a
  have hw : norm w = p.val := by
    have h := absNorm_center a
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply] at h
    exact h
  have hg : sp (integerMap a) (closedPoint ℤ_[p]) = ⟨w.asIdeal,inferInstance⟩ :=
    PrimeSpectrum.ext (comap_integerMap a)
  have hpoint : ∃ y ∈ U, Y.π y = ⟨w.asIdeal,inferInstance⟩ :=
    by_contra fun h => hgood w (below_center a) (hbad.mem_toFinset.mpr h)
  obtain ⟨k,_,_,_,n,C,hz,hσ⟩ := Y.exists_openChart_witt w hw _ hg hs hpoint
  have hgen := hS.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents S hS)
  have hc : (U : Set Y.X) ⊆ closure {hS.1.genericPoint} := hU.trans hgen.def.ge
  obtain ⟨l,hl⟩ := C.exists_component_kernel hσ hz hc hodd ι (KernelResidue.j K)
    (KernelResidue.D K).val (fun i => (KernelResidue.j K).symm_apply_apply i)
  exact ⟨l,fun a b ha hk P hP => hl a b ha hk P (hgen.def.ge hP)⟩

private theorem controls_union [IsReduced Y.X] (T : Set (Set Y.X)) (ht : T.Finite)
    (hT : T ⊆ irreducibleComponents Y.X) : ∃ n, Y.ControlsOn (⋃₀ T) n := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨narrowModulus K,by simp [ControlsOn]⟩
  | @insert S T _ _ ih =>
    obtain ⟨m,hm⟩ := Y.controls_component (hT (Set.mem_insert _ _))
    obtain ⟨n,hn⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hT)
    refine ⟨m.lcm n,fun a b ha hk P hP => ?_⟩
    rw [Set.sUnion_insert] at hP
    exact hP.elim (hm.mono (m.divides_lcm_left n) a b ha hk P)
      (hn.mono (m.divides_lcm_right n) a b ha hk P)

/-- In fact the kernel equality on the reduced model holds on all geometric
points, including those without a finite orbit. -/
theorem universal_kernel [IsReduced Y.X] : ∃ m : Modulus K, ∀ a b : PrimeTo m,
    idealClass m a = idealClass m b → KernelRatio (allRows K) (awayId a) (awayId b) →
      ∀ P : Y.Pt ℂ, Y.act (awayId a) P = Y.act (awayId b) P := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have : NoetherianSpace Y.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  obtain ⟨m,hm⟩ := Y.controls_union _ NoetherianSpace.finite_irreducibleComponents (Set.Subset.refl _)
  rw [sUnion_irreducibleComponents] at hm
  exact ⟨m,fun a b ha hk P => hm a b ha hk P (Set.mem_univ _)⟩

/-- The nonproper comparison theorem, for the compositum of *all* fields
of finite-orbit points, not just for each individual finite subextension. -/
theorem finiteField_finiteOver_allRows : FiniteOver Y.finiteField (rowFields (allRows K)) := by
  rw [← Y.reduction_finiteField]
  apply Cancels.finiteField_allRows
  obtain ⟨m,hm⟩ := Y.reduction.model.universal_kernel
  exact ⟨m,fun a b h k P _ => hm a b h k P⟩

#print axioms universal_kernel
#print axioms finiteField_finiteOver_allRows
end TorsionFields.Geometry.Model
