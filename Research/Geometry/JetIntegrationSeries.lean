import Research.Geometry.LinearizedJets
import Research.Geometry.JetFrame
import Research.Geometry.TangentDiskLimit

/-! Passage from the tangent representation to the coefficients of functions
on a generic formal neighborhood. The source valuation establishing
nonresonance need not be the place of this neighborhood. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology IsLocalRing
open ReturnComparison MvPowerSeries

variable {F D : Type*} [Field F] [Field D] {J : Type*}

lemma LinearizedJets.Nonresonant.map {d : J → D} (h : LinearizedJets.Nonresonant d)
    (e : D →+* F) : LinearizedJets.Nonresonant (fun j => e (d j)) := by
  intro j m hm
  have he := e.injective.ne (h j m hm)
  simpa only [Finsupp.prod, map_prod, map_pow] using he

namespace Disk
variable [Fintype J] [DecidableEq J] [TopologicalSpace F] [IsTopologicalRing F]
  {R : Type*} [CommRing R] {I : Type*} {l : Filter I} {u : I → R →+* R}
  {M : I → Matrix J J F} {a₀ : I} {d : J → F}

/-- Read the action of loops on a ring of germs in a compatible formal
chart. A single nonresonant return determines all higher coefficients. -/
theorem tendsto_jet_coeff (φ : R →+* MvPowerSeries J F) (H : I → J → MvPowerSeries J F)
    (hφ : ∀ a r, φ (u a r) = (φ r).subst (H a))
    (hz : ∀ a j, constantCoeff (H a j) = 0)
    (hc : ∀ a j, (H a j).subst (H a₀) = (H a₀ j).subst (H a))
    (hM : ∀ a, Rigidity.Chart.jacobian (H a) = M a)
    (hJ : M a₀ = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    (hl : Tendsto M l (𝓝 1)) (r : R) (m : J →₀ ℕ) :
    Tendsto (fun a => MvPowerSeries.coeff m (φ (u a r))) l (𝓝 (MvPowerSeries.coeff m (φ r))) := by
  have hlim : Tendsto (fun a => (Rigidity.Chart.jacobian (H a)).map (RingHom.id F)) l (𝓝 1) := by
    change Tendsto (fun a => (Rigidity.Chart.jacobian (H a)).map id) l (𝓝 1)
    simpa only [Matrix.map_id, hM] using hl
  simp only [hφ]
  exact LinearizedJets.tendsto_subst (hz a₀) ((hM a₀).trans hJ) hn (RingHom.id F)
    (Eventually.of_forall hz) (Eventually.of_forall hc) hlim (φ r) m
end Disk

namespace Model
variable {K O F : Type} [Field K] [NumberField K] [CommRing O] [IsDomain O] [ValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K F]
  (Y : Model K) {g : Spec (CommRingCat.of O) ⟶ Base K}
  {z : Spec (CommRingCat.of O) ⟶ pullback Y.π g} (Z : Y.Pt F)

omit [IsDomain O] [ValuationRing O] [IsFractionRing O F] in
/-- Compatibility at the generic point implies compatibility of the base maps. -/
lemma integralJetSection_base (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val) :
    sp (algebraMap O F) ≫ g = genericMap K F := by
  rw [← Z.property, ← hZ, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc z, hz, Category.id_comp]

/-- Separatedness extends the return identity from the generic point to
its full integral section, including at a singular reduction. -/
lemma integralJetSection_fixed [IsProper Y.π] (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
    (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)
    (a : Y.returnSubmonoid Z) : z ≫ Y.baseEnd g a.val = z := by
  apply Disk.section_fixed_of_generic (F := F) hz (Y.baseEnd_snd g a.val)
  apply pullback.hom_ext
  · simp only [Category.assoc, Y.baseEnd_fst]
    rw [← Category.assoc z, ← Category.assoc, hZ, Y.return_map Z a]
  · simp only [Category.assoc, Y.baseEnd_snd]

section Generic
variable {J : Type} [Fintype J] [DecidableEq J] [TopologicalSpace F] [IsTopologicalRing F]
  {a₀ : Y.returnSubmonoid Z} {d : J → F} {l : Filter (Y.returnSubmonoid Z)}

/-- In a chart aligned with the given basis at a smooth field point, the
entire action on the formal local ring converges coefficientwise. -/
theorem exists_tendsto_coordEnd (B : Module.Basis J F (Y.TangentSpace Z))
    (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)] (hU : Y.tangentPoint Z ∈ U)
    (hJ : Y.tangentMatrix Z B a₀ = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    (hl : Tendsto (Y.tangentMatrix Z B) l (𝓝 1)) :
    ∃ C : Y.JetChart Z J, ∀ (f : MvPowerSeries J F) (m : J →₀ ℕ),
      Tendsto (fun a : Y.returnSubmonoid Z => MvPowerSeries.coeff m
        (C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a) f))
        l (𝓝 (MvPowerSeries.coeff m f)) := by
  obtain ⟨C, hC⟩ := Y.exists_jetFrame Z U hU B
  let u (a : Y.returnSubmonoid Z) :=
    (C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a)).toRingHom
  exact ⟨C, Disk.tendsto_jet_coeff (u := u) (RingHom.id _) (Y.jetSeries Z C)
    (Y.jetSeries_subst Z C) (Y.jetSeries_constant Z C) (fun a => Y.jetSeries_commute Z C a a₀)
    hC hJ hn hl⟩

end Generic

end Model
#print axioms LinearizedJets.Nonresonant.map
#print axioms Disk.tendsto_jet_coeff
#print axioms Model.integralJetSection_fixed
#print axioms Model.exists_tendsto_coordEnd
end TorsionFields.Geometry
