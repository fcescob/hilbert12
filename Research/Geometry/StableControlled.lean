import Research.Geometry.BasinWindow
import Research.Geometry.BlockField

/-! Control on arbitrary reduced subsystems and the finite-over-product
bound on the stable image. The visible rows are selected from the actual
field, so the list can only grow on passing to a larger model. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K) [IsProper Y.π]
  {d : ℕ} (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (hdim : Y.dim ≤ ↑d)

include hsurj hdim in
theorem controlled_of_surjective : Y.Controlled (Y.admitted d) Set.univ := by
  apply Y.controlled_of_closedSubsystem_open _ hsurj
  intro j hj hp hs hn
  let p : j.model.genericFiber := Classical.choice hn
  let D : irreducibleComponents j.model.genericFiber := ⟨_,irreducibleComponent_mem_irreducibleComponents p⟩
  let x := genericPoints.ofComponent D
  obtain ⟨V,hV,h⟩ := j.model.controlled_basin_open hs x.property (j.dim_le.trans hdim)
  exact ⟨V,hV,h.enlarge (j.admitted_le Y d)⟩

include hsurj hdim in
/-- The nonempty row requirement of the classification comes from a
positive-dimensional component. Other components may have rank zero. -/
theorem admitted_nonempty [IsReduced Y.X] (hpos : 0 < Y.dim) : (Y.admitted d).Nonempty := by
  obtain ⟨x,hx,hne⟩ := Y.exists_nonisolated_genericPoint hpos
  obtain ⟨D,r,hD,hr,_,hpos⟩ := Y.exists_positive_tangent_open_at hx hne
  obtain ⟨m,hm,fix⟩ := Y.exists_component_power hsurj hx
  obtain ⟨U,V,hUD,_,he,hxV,H⟩ := Y.exists_basin_window fix hx hm D hD
  obtain ⟨P,ho,hP⟩ := Y.exists_finiteOrbit_in_generic_open V ⟨x,hxV⟩
  obtain ⟨hU,q,a,rfl,hb,hd⟩ := H P ho hP
  obtain ⟨T,ht,hle,_⟩ := Y.exists_normal_rows_nonempty hsurj he fix hm hb hd ⟨q,hU⟩ hdim
    (fun P hp => hr.trans_eq (hpos P (hUD hp)).symm)
  exact ht.mono hle

/-- Both bounds use the same list of rows, including the edge case where
there are no half rows on the original number field. -/
theorem stable_bounds (hpos : 0 < Y.dim) (hdim : Y.dim ≤ ↑d) :
    ∃ S : Set (Row K), S.Nonempty ∧ (∀ B ∈ S, Allowed d B) ∧
      rowFields S ≤ Y.stableSubsystem.model.finiteField ∧
      Y.stableSubsystem.model.Controlled S Set.univ := by
  let Z := Y.stableSubsystem.model
  have hs : ∀ a, Function.Surjective (Z.geometricEnd K a) :=
    Y.stableSubsystem_baseEnd_surjective (genericMap K K)
  have he : Z.dim = Y.dim := Y.stableSubsystem_dim
  have h := Z.controlled_of_surjective hs (he.le.trans hdim)
  have hZ : IsReduced Z.X := Y.imageSubsystem_reduced Y.stableIdeal
  exact ⟨Z.admitted d,Z.admitted_nonempty hs (he.le.trans hdim) (hpos.trans_eq he.symm),
    fun _ hb => hb.1,Z.admitted_le _,h⟩

theorem stable_classified (hpos : 0 < Y.dim) (hdim : Y.dim ≤ ↑d) :
    Classified d Y.stableSubsystem.model.finiteField := by
  obtain ⟨S,hs,ha,hl,h⟩ := Y.stable_bounds hpos hdim
  exact (classified_iff_bounds Y.stableSubsystem.model.finiteField_le_KAb).mpr
    ⟨S,hs,ha,hl,h.finiteOver fun B hb => (ha B hb).imp_right And.left⟩

#print axioms controlled_of_surjective
#print axioms admitted_nonempty
#print axioms stable_bounds
#print axioms stable_classified
end TorsionFields.Geometry.Model
