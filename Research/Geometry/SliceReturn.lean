import Research.Geometry.SliceStable
import Research.Geometry.SlicePoints
import Research.Geometry.SliceJetBridge
import Research.Geometry.SliceNeighborhood
import Research.Geometry.SliceOpenAt

/-! Lift a single inverse relation through the arithmetic slice of a
transient subvariety. All special fibres may be singular, and the degree
of the finite coefficient extension may be divisible by the residue prime. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Filter VerticalBranch
open ReturnComparison IsLocalRing
open scoped Classical
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
  {x y : Y.genericFiber} {v : Place K} {a : Id K}

/-- The arithmetic support used for the test lies in three ordinary
étale or smooth neighborhoods. They need not meet the special fibre. -/
def SliceRegular (ha : Y.genericEnd a x = y) (hv : Y.genericEnd (primeId v) y = y)
    (p : Y.genericFiber) : Prop :=
  ∀ t : Y.slice x, Y.sliceEmb x t = Y.arithmeticPoint p →
    (∃ U : (Y.slice x).Opens, t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow ha)) ∧
    (∃ U : (Y.slice y).Opens, Y.sliceArrow ha t ∈ U ∧ Smooth (U.ι ≫ Y.sliceBase y)) ∧
    (∃ U : (Y.slice y).Opens, Y.sliceArrow ha t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow hv))

variable [IsProper Y.π]

theorem exists_slice_regular (ha : Y.genericEnd a x = y) (hv : Y.genericEnd (primeId v) y = y) :
    ∃ V : Y.genericFiber.Opens, x ∈ V ∧ ∀ p ∈ V, Y.SliceRegular ha hv p := by
  obtain ⟨V,hV,h⟩ := Y.exists_slice_open_at ha hv
  exact ⟨V,hV,fun p hp t => h t p hp⟩

variable {D : Type} [Field D] [NumberField D] [Algebra K D] (w : Place D)
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D
local notation "g" => completionBase (K := K) w

omit [IsProper Y.π] in
lemma SliceRegular.neighborhoods {Y : Model K} {x y : Y.genericFiber}
    {ha : Y.genericEnd a x = y} {hv : Y.genericEnd (primeId v) y = y}
    {p : Y.genericFiber} (h : Y.SliceRegular ha hv p)
    (hp : Y.genericEnd (primeId v) p = p)
    {t : Y.sliceFiber g x} (ht : Y.sliceEmb x (pullback.fst (Y.sliceBase x) g t) = Y.arithmeticPoint p)
    (r : ℕ) (hr : Y.genericEnd (primeId v ^ r) y = y) :
    (∃ U : (Y.sliceFiber g x).Opens, t ∈ U ∧ Etale (U.ι ≫ Y.sliceMap g ha)) ∧
    (∃ U : (Y.sliceFiber g y).Opens, Y.sliceMap g ha t ∈ U ∧
      Smooth (U.ι ≫ pullback.snd (Y.sliceBase y) g)) ∧
    (∃ U : (Y.sliceFiber g y).Opens, Y.sliceMap g ha t ∈ U ∧ Etale (U.ι ≫ Y.sliceMap g hr)) := by
  have hs : pullback.fst (Y.sliceBase y) g (Y.sliceMap g ha t) =
      Y.sliceArrow ha (pullback.fst (Y.sliceBase x) g t) :=
    congrArg (fun u : Y.sliceFiber g x ⟶ Y.slice y => u t) (Y.sliceMap_fst g ha)
  obtain ⟨he,hsm,het⟩ := h _ ht
  have hfix : Y.sliceArrow hv (Y.sliceArrow ha (pullback.fst (Y.sliceBase x) g t)) =
      Y.sliceArrow ha (pullback.fst (Y.sliceBase x) g t) := by
    apply Y.sliceArrow_fixed_of_support hv _ (Y.genericEnd_fixed_image hp
      (show Y.genericEnd a p = Y.genericEnd a p from rfl))
    rw [← Scheme.Hom.comp_apply,Y.sliceArrow_emb,Scheme.Hom.comp_apply,ht]
    exact Y.arithmeticPoint_map rfl
  exact ⟨Y.sliceMap_etale_neighborhood g ha t he,
    Y.sliceFiber_smooth_neighborhood g _ (by rw [hs]; exact hsm),
    Y.sliceMap_etale_neighborhood g hr _ (by rw [hs]; exact Y.sliceArrow_etale_open_pow hv hfix het r hr)⟩

variable [Algebra K ℂ] {u : IdeleGroup K}

/-- The common power fixes the target and carries the given source to
it. The operator at a different prime need not preserve this slice. -/
theorem eventually_act_of_slice_return (hw : w.asIdeal.LiesOver v.asIdeal)
    (hx : ∀ᶠ l : Place K in cofinite, Y.genericEnd (primeId l) x = x)
    (hv : Y.genericEnd (primeId v) x = x) (hs : Y.genericEnd Y.stableIdeal x = y)
    {r : ℕ} (hr : 0 < r) (hdiv : w.asIdeal.inertiaDeg (𝓞 K) ∣ r)
    (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.stableSubsystem.model.finiteField)
    (P Q : Y.Pt D) (hP : Y.supportPoint P ∈ closure {x}) (hQ : Y.supportPoint Q ∈ closure {x})
    (hreg : Y.SliceRegular hs (Y.genericEnd_fixed_image hv hs) (Y.supportPoint Q))
    (hsup : Y.genericEnd (primeId v) (Y.supportPoint Q) = Y.supportPoint Q)
    (hPQ : Y.act (primeId v ^ r) P = Q) (hQQ : Y.act (primeId v ^ r) Q = Q)
    (hm : ∀ᶠ n in atTop, Y.act (M.a n) Q = Q) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  have hred (t : Y.genericFiber) : IsReduced (Y.sliceFiber g t) :=
    Geometry.pullback_reduced_of_genericMap (Y.sliceBase t) g F (completionBase_generic w)
  have := hred x
  have := hred y
  obtain ⟨j',hj',_,hj'π,hj'ψ⟩ := Y.exists_slice_into_stable g hs
  obtain ⟨z,hz,hzQ,hzU⟩ := Y.exists_slice_section Q w hQ
  obtain ⟨s,hso,hG,_⟩ := Y.exists_slice_section P w hP
  let j := Y.sliceInclusion g x
  let h := Y.sliceMap g hs
  have hx' : Y.genericEnd (primeId v ^ r) x = x := Y.geometricEnd_pow_fixed hv r
  have hy' := Y.genericEnd_fixed_image hx' hs
  let f := Y.sliceMap g hx'
  let f' := Y.sliceMap g hy'
  have hzf : z ≫ f = z := hzU _ hx' hQQ
  have hzf' : (z ≫ h) ≫ f' = z ≫ h := by
    rw [Category.assoc,show h ≫ f' = f ≫ h from (Y.sliceMap_commute g hx' hs hy').symm,
      ← Category.assoc,hzf]
  have hp := Y.slice_section_generic Q w hzQ
  rw [← Y.arithmeticPoint_supportPoint] at hp
  obtain ⟨het,hsm,hf'⟩ := hreg.neighborhoods w hsup hp r hy'
  let G := sp (algebraMap O F) ≫ s
  apply Disk.eventually_act_of_completion_slices_of_act (Y := Y)
    (Y' := Y.stableSubsystem.model) (j := j) (j' := j') (h := h) (z := z)
    (f := f) (f' := f') (G := G) w hw hdiv hr M hfix (Y.sliceMap_inclusion g hx')
    (hj'ψ _ hy') _ hz hzf hzf' het _ hf' _ _ _ hzQ hPQ
  · rw [hj'π,Y.sliceMap_snd g hs,Y.sliceInclusion_snd]
  · rw [hj'π]
    exact hsm
  · filter_upwards [Y.eventually_genericEnd_fixed M hx,hm] with n hn hnQ
    have hk := Y.genericEnd_fixed_image hn hs
    exact ⟨Y.sliceMap g hn,Y.sliceMap g hk,Y.sliceMap_inclusion _ hn,hj'ψ _ hk,
      hzU _ hn hnQ,Y.sliceMap_commute _ hn hs hk⟩
  · exact (Category.assoc ..).trans hG
  · rw [show G = _ from rfl,Category.assoc,hso,Category.comp_id]

#print axioms SliceRegular.neighborhoods
#print axioms eventually_act_of_slice_return
end TorsionFields.Geometry.Model
