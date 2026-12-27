import Research.Geometry.DiskChartPoint
import Research.Geometry.LubinDisk
import Research.Geometry.TowerMatrixLimit
import Research.Geometry.TangentDiskLimit

/-! Integral coordinates on the base change at a split prime. The coefficient
embedding and the section identify the generic point without imposing an
algebra structure on ℚp common to different primes of the base. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReturnComparison Disk LubinCoordinates Rigidity.Chart
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] (Y : Model K) (P : Y.Pt D) (ι : D →+* ℚ_[p]) (v : Place K)
  (J : Type) [Fintype J]

/-- A fixed split-prime lift, with an actual pointed chart of the completion. -/
structure SplitChart where
  g : Spec (.of ℤ_[p]) ⟶ Base K
  center : g (closedPoint ℤ_[p]) = ⟨v.asIdeal,inferInstance⟩
  norm_eq : norm v = p
  z : Spec (.of ℤ_[p]) ⟶ pullback Y.π g
  section_eq : z ≫ pullback.snd Y.π g = 𝟙 _
  generic_eq : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ z ≫ pullback.fst Y.π g = sp ι ≫ P.val
  fixed : Y.act (primeId v) P = P
  chart : Disk.Chart (pullback.snd Y.π g) (z (closedPoint ℤ_[p])) J
  origin : chart.pointEquiv ℤ_[p] (CenteredPoint.ofSection ℤ_[p] section_eq rfl) = 0

namespace SplitChart
variable {Y P ι v J} (C : Y.SplitChart P ι v J)

abbrev y := C.z (closedPoint ℤ_[p])
abbrev π := pullback.snd Y.π C.g
abbrev lift := Y.baseEnd C.g (primeId v)
abbrev prime : Y.returnSubmonoid P := ⟨primeId v,C.fixed⟩

lemma red : Reduces C.π C.lift (p : ℤ_[p]) p := by
  have hc : Nat.card (ResidueField ℤ_[p]) = norm v ^ 1 := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv,Nat.card_zmod,C.norm_eq,pow_one]
  simpa only [pow_one,C.norm_eq] using baseEnd_reduces_of_closedPoint Y v C.g C.center
    PadicInt.maximalIdeal_eq_span_p hc (one_dvd 1)

lemma section_fixed (a : Y.returnSubmonoid P) : C.z ≫ Y.baseEnd C.g a.val = C.z := by
  apply section_fixed_of_act (j := 𝟙 (pullback Y.π C.g)) (e := ι) _ _ _
    (show Y.act a.val P = P from a.property)
  · rw [Category.id_comp,C.section_eq]
  · rw [Category.id_comp,C.generic_eq]
  · rw [Category.comp_id,Category.id_comp]

lemma closed_fixed (a : Y.returnSubmonoid P) : Y.baseEnd C.g a.val C.y = C.y :=
  fixed_reduction (C.section_fixed a) rfl

/-- Pullbacks of the parameters by actual return operators. -/
def series (a : Y.returnSubmonoid P) (i : J) : MvPowerSeries J ℤ_[p] :=
  C.chart.coordEnd (Y.baseEnd_snd C.g a.val) (C.closed_fixed a) (MvPowerSeries.X i)

lemma constant (a : Y.returnSubmonoid P) (i : J) : MvPowerSeries.constantCoeff (C.series a i) = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  exact C.chart.coordEnd_constantCoeff_X C.section_eq rfl C.origin (Y.baseEnd_snd _ _)
    (C.closed_fixed a) (C.section_fixed a) i

lemma reduction (i : J) : (C.series C.prime i).map PadicInt.toZMod = MvPowerSeries.X i ^ p := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have h := C.chart.coordEnd_reduces C.red (C.closed_fixed C.prime) (MvPowerSeries.X i)
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp h
  have he := congrArg (MvPowerSeries.map PadicInt.toZMod) hq
  rw [map_sub,map_pow,MvPowerSeries.map_X,map_mul,MvPowerSeries.map_C,map_natCast,
    ZMod.natCast_self,map_zero,zero_mul] at he
  exact sub_eq_zero.mp he

lemma series_mul (a b : Y.returnSubmonoid P) (i : J) :
    C.series (a*b) i = (C.series b i).subst (C.series a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  let r (a : Y.returnSubmonoid P) := C.chart.coordEnd (Y.baseEnd_snd _ a.val) (C.closed_fixed a)
  have he : r (a*b) = (r a).comp (r b) := by
    unfold r
    rw [← C.chart.coordEnd_comp]
    simp only [Submonoid.coe_mul,Y.baseEnd_mul]
  change r (a*b) _ = _
  rw [he,AlgHom.comp_apply]
  exact C.chart.coordEnd_eq_subst (Y.baseEnd_snd _ _) (C.closed_fixed a) (C.constant a) _

lemma commute (a b : Y.returnSubmonoid P) (i : J) :
    (C.series a i).subst (C.series b) = (C.series b i).subst (C.series a) := by
  rw [← C.series_mul,← C.series_mul,mul_comm]

variable [DecidableEq J]

/-- The diagonal entries describe the full return monoid in one frame. -/
structure Diagonal (C : Y.SplitChart P ι v J) where
  value : Y.returnSubmonoid P → J → ℤ_[p]
  jac : ∀ a, jacobian (C.series a) = Matrix.diagonal (value a)
  unit : J → ℤ_[p]
  isUnit : ∀ i, IsUnit (unit i)
  slope : ∀ i, value C.prime i = (p : ℤ_[p]) * unit i

lemma Diagonal.isLift (B : C.Diagonal) : IsLift B.unit (C.series C.prime) := by
  refine ⟨B.isUnit,C.constant _,C.reduction,?_⟩
  rw [B.jac,funext B.slope]

#print axioms red
#print axioms section_fixed
#print axioms series_mul
#print axioms Diagonal.isLift
end SplitChart
end TorsionFields.Geometry.Model
