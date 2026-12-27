import Research.Geometry.OpenDiskPoint
import Research.Geometry.OpenDisk
import Research.Geometry.OpenDiskPeriod
import Research.Geometry.TangentDiskLimit

/-! A pointed ordinary chart on a model not assumed proper. The Cartesian
square allows two successive changes of base, first to `ℤp`, then to `W(k)`. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReturnComparison Disk OpenDisk Rigidity.Chart MvPowerSeries
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (Y : Model K) (v : Place K)
  (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] (J : Type) [Fintype J]

/-- The iterate at `v` on the formal chart is the untwisted power of the
semilinear ordinary lift. No other ideal is required to return to the section. -/
structure OpenChart where
  X : Scheme.{0}
  π : X ⟶ Spec (.of O)
  q : X ⟶ Y.X
  j : 𝓞 K →+* O
  inj : Function.Injective j
  center : sp j (closedPoint O) = ⟨v.asIdeal,inferInstance⟩
  pb : IsPullback q π Y.π (sp j)
  [loc : AlgebraicGeometry.IsLocallyNoetherian X]
  [separated : IsSeparated π]
  [flat : Flat q]
  z : Spec (.of O) ⟶ X
  section_eq : z ≫ π = 𝟙 _
  chart : Disk.Chart π (z (closedPoint O)) J
  origin : chart.pointEquiv O (CenteredPoint.ofSection O section_eq rfl) = 0
  u : Id K → (X ⟶ X)
  uq : ∀ a, u a ≫ q = q ≫ Y.ψ a
  uπ : ∀ a, u a ≫ π = π
  D : OpenDisk p O J
  fixed : z ≫ u (primeId v ^ D.a) = z
  power : (chart.coordEnd (uπ _) (fixed_reduction fixed rfl)).toRingHom = D.f

attribute [instance] OpenChart.loc OpenChart.separated OpenChart.flat

namespace OpenChart
variable {Y v p O J} (C : Y.OpenChart v p O J)

abbrev y := C.z (closedPoint O)
abbrev root := C.z ≫ C.q
abbrev step := primeId v ^ C.D.a

lemma root_over : C.root ≫ Y.π = sp C.j := by
  rw [root,Category.assoc,C.pb.w,← Category.assoc,C.section_eq,Category.id_comp]

lemma u_one : C.u 1 = 𝟙 _ := by
  apply C.pb.hom_ext <;> simp only [C.uq,C.uπ,Y.one,Category.comp_id,Category.id_comp]

lemma u_mul (a b : Id K) : C.u (a*b) = C.u a ≫ C.u b := by
  apply C.pb.hom_ext
  · rw [C.uq,Y.mul,Category.assoc,C.uq,← Category.assoc (C.u a),C.uq,Category.assoc]
  · rw [C.uπ,Category.assoc,C.uπ,C.uπ]

def returning : Submonoid (Id K) where
  carrier := {a | C.z ≫ C.u a = C.z}
  one_mem' := by change C.z ≫ C.u 1 = C.z; rw [C.u_one,Category.comp_id]
  mul_mem' {a b} ha hb := by
    change C.z ≫ C.u a = C.z at ha
    change C.z ≫ C.u (a*b) = C.z
    rw [C.u_mul,← Category.assoc,ha]
    exact hb

lemma mem_returning (a : Id K) : a ∈ C.returning ↔ C.z ≫ C.u a = C.z := Iff.rfl

lemma mem_returning_iff (a : Id K) : a ∈ C.returning ↔ C.root ≫ Y.ψ a = C.root := by
  rw [mem_returning,root,Category.assoc,← C.uq,← Category.assoc]
  exact ⟨fun h => by rw [h],fun h => C.pb.hom_ext h (by rw [Category.assoc,C.uπ])⟩

abbrev prime : C.returning := ⟨C.step,C.fixed⟩

lemma closed_fixed (a : C.returning) : C.u a.val C.y = C.y :=
  fixed_reduction ((C.mem_returning _).mp a.property) rfl

/-- Pullback of functions. The order agrees with composition because `ψ`
is indexed by the multiplicative monoid of ideals. -/
def endo : C.returning →* (R O J →ₐ[O] R O J) where
  toFun a := C.chart.coordEnd (C.uπ _) (C.closed_fixed a)
  map_one' := by
    apply AlgHom.ext
    intro t
    rw [Chart.coordEnd_apply]
    simp only [OneMemClass.coe_one,C.u_one,loop_id,Disk.map_id,RingHom.id_apply,
      RingEquiv.apply_symm_apply]
    rfl
  map_mul' a b := by
    change _ = (C.chart.coordEnd (C.uπ _) (C.closed_fixed a)).comp
      (C.chart.coordEnd (C.uπ _) (C.closed_fixed b))
    rw [← C.chart.coordEnd_comp]
    simp only [Submonoid.coe_mul,C.u_mul]

lemma endo_step : (C.endo C.prime).toRingHom = C.D.f := C.power

lemma commute (a : C.returning) : Commute (C.endo a).toRingHom C.D.f := by
  rw [← C.endo_step]
  exact congrArg AlgHom.toRingHom (show C.endo a * C.endo C.prime = C.endo C.prime * C.endo a
    by rw [← map_mul,← map_mul,mul_comm])

abbrev series (a : C.returning) (i : J) := C.endo a (MvPowerSeries.X i)

lemma constant (a : C.returning) (i : J) : constantCoeff (C.series a i) = 0 :=
  C.chart.coordEnd_constantCoeff_X C.section_eq rfl C.origin (C.uπ _) (C.closed_fixed a)
    ((C.mem_returning _).mp a.property) i

lemma subst_eq (a : C.returning) (t : R O J) : C.endo a t = t.subst (C.series a) :=
  C.chart.coordEnd_eq_subst (C.uπ _) (C.closed_fixed a) (C.constant a) t

variable [DecidableEq J]

/-- The derivative of the return action. -/
def linear : C.returning →* Matrix J J O where
  toFun a := jacobian (C.series a)
  map_one' := by
    change jacobian (C.series 1) = _
    have he : C.series 1 = MvPowerSeries.X := by funext i; rw [series,map_one]; rfl
    rw [he,jacobian_X]
  map_mul' a b := by
    have he : C.series (a*b) = fun i => (C.series a i).subst (C.series b) := by
      funext i
      rw [series,mul_comm,map_mul,← C.subst_eq]
      rfl
    rw [he,jacobian_subst (C.constant a) (C.constant b)]

#print axioms endo
#print axioms commute
#print axioms linear
end OpenChart
end TorsionFields.Geometry.Model
