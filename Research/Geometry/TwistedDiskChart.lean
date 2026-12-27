import Research.Geometry.DiskChartPoint

/-! Pullback in a formal chart by an endomorphism that may also move the
coefficient ring. On a section equivariant for the same coefficient action,
the constant coefficient records that action exactly. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {O : Type} [CommRing O] {S : Scheme.{0}} {π : S ⟶ Spec (.of O)}
  {y : S} {φ : S ⟶ S} {σ : O ≃+* O} {z : Spec (.of O) ⟶ S}

lemma loop_stalkBase_twisted (ho : φ ≫ π = π ≫ sp σ.toRingHom) (hy : φ y = y) (a : O) :
    loop φ y hy (stalkBase π y a) = stalkBase π y (σ a) := by
  suffices (loop φ y hy).comp (stalkBase π y) = (stalkBase π y).comp σ.toRingHom from
    RingHom.congr_fun this a
  apply sp_inj
  rw [sp_comp, sp_comp, sp_stalkBase, ← Category.assoc, loop_fromSpecStalk,
    Category.assoc, ho, Category.assoc]

lemma sectionEval_twisted [IsLocalRing O] (hzy : z (closedPoint O) = y)
    (hfix : z ≫ φ = sp σ.toRingHom ≫ z) (hy : φ y = y) :
    (sectionEval z y hzy).comp (loop φ y hy) = σ.toRingHom.comp (sectionEval z y hzy) := by
  apply sp_inj
  rw [← cancel_mono (S.fromSpecStalk y), sp_comp, Category.assoc, loop_fromSpecStalk,
    ← Category.assoc, sp_sectionEval, hfix, sp_comp, Category.assoc, sp_sectionEval]

lemma pow_fixed (φ : S ⟶ S) (hy : φ y = y) (n : ℕ) :
    (show S ⟶ S from End.of φ ^ n) y = y := by
  induction n with
  | zero => rw [pow_zero, End.one_def]; rfl
  | succ n ih => rw [pow_succ', End.mul_def, Scheme.Hom.comp_apply, ih, hy]

namespace Chart
variable {J : Type*} (C : Chart π y J)
local notation "A" => (S.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

/-- The pullback need only be a ring homomorphism, not an `O`-algebra map. -/
def twistedEnd (φ : S ⟶ S) (hy : φ y = y) : MvPowerSeries J O →+* MvPowerSeries J O :=
  C.ringEquiv.toRingHom.comp ((map (loop φ y hy)).comp C.ringEquiv.symm.toRingHom)

lemma twistedEnd_apply (φ : S ⟶ S) (hy : φ y = y) (t : MvPowerSeries J O) :
    C.twistedEnd φ hy t = C.ringEquiv (map (loop φ y hy) (C.ringEquiv.symm t)) := rfl

/-- On every actual germ this is the pullback on the uncompleted stalk. -/
lemma twistedEnd_germ (φ : S ⟶ S) (hy : φ y = y) (r : A) :
    C.twistedEnd φ hy (C.ringEquiv (j r)) = C.ringEquiv (j (loop φ y hy r)) := by
  rw [twistedEnd_apply, RingEquiv.symm_apply_apply, map_algebraMap]

lemma twistedEnd_scalar (ho : φ ≫ π = π ≫ sp σ.toRingHom) (hy : φ y = y) (r : O) :
    C.twistedEnd φ hy (MvPowerSeries.C r) = MvPowerSeries.C (σ r) := by
  rw [← C.apply_base r, twistedEnd_germ, loop_stalkBase_twisted ho hy, apply_base]

lemma twistedEnd_comp (φ ψ : S ⟶ S) (hy : φ y = y) (hy' : ψ y = y) :
    C.twistedEnd (φ ≫ ψ) (by rw [Scheme.Hom.comp_apply, hy, hy']) =
      (C.twistedEnd φ hy).comp (C.twistedEnd ψ hy') := by
  apply RingHom.ext
  intro t
  simp only [RingHom.comp_apply, twistedEnd_apply, loop_comp φ ψ y hy hy', map_comp,
    RingEquiv.symm_apply_apply]

lemma twistedEnd_pow (φ : S ⟶ S) (hy : φ y = y) (n : ℕ) :
    C.twistedEnd φ hy ^ n = C.twistedEnd (End.of φ ^ n) (pow_fixed φ hy n) := by
  induction n with
  | zero =>
    have he (u : S ⟶ S) (hu : u y = y) (hid : loop u y hu = RingHom.id _) :
        C.twistedEnd u hu = 1 := by
      apply RingHom.ext
      intro t
      simp only [twistedEnd_apply, hid, map_id, RingHom.id_apply, RingEquiv.apply_symm_apply,
        RingHom.one_def]
    exact (pow_zero _).trans (he (𝟙 S) rfl (loop_id y)).symm
  | succ n ih =>
    rw [pow_succ, RingHom.mul_def, ih]
    exact (C.twistedEnd_comp (End.of φ ^ n) φ (pow_fixed φ hy n) hy).symm.trans
      (by congr 1; exact (pow_succ' (End.of φ) n).symm)

/-- Once an iterate is over the base, its action is exactly the ordinary
chart action, not merely equal to it on the associated graded. -/
theorem twistedEnd_pow_coordEnd (φ : S ⟶ S) (hy : φ y = y) {a : ℕ} {g : S ⟶ S}
    (he : (show S ⟶ S from End.of φ ^ a) = g) (ho : g ≫ π = π) (hg : g y = y) :
    C.twistedEnd φ hy ^ a = (C.coordEnd ho hg).toRingHom := by
  subst g
  exact C.twistedEnd_pow φ hy a

variable [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsNoetherianRing (S.presheaf.stalk y)]

private lemma completedEval_twisted (hz : z ≫ π = 𝟙 _) (hzy : z (closedPoint O) = y)
    (hfix : z ≫ φ = sp σ.toRingHom ≫ z) (hy : φ y = y) (x : Â) :
    (CenteredPoint.ofSection O hz hzy).completedEval (map (loop φ y hy) x) =
      σ ((CenteredPoint.ofSection O hz hzy).completedEval x) := by
  let P := CenteredPoint.ofSection O hz hzy
  have := IsLocalHom.of_surjective σ.symm.toRingHom σ.symm.surjective
  let E := σ.symm.toRingHom.comp (P.completedEval.comp (map (loop φ y hy)))
  have he : E.comp j = sectionEval z y hzy := by
    apply RingHom.ext
    intro r
    have hr : sectionEval z y hzy (loop φ y hy r) = σ (sectionEval z y hzy r) :=
      RingHom.congr_fun (sectionEval_twisted hzy hfix hy) r
    change σ.symm (P.completedEval (map (loop φ y hy) (j r))) = _
    rw [map_algebraMap, CenteredPoint.completedEval_ofSection, Algebra.algebraMap_self,
      RingHom.id_apply, hr, RingEquiv.symm_apply_apply]
  have hP : P.completedEval = E := by
    apply P.completedEval_eq
    rw [he, sp_sectionEval]
    change z = sp (algebraMap O O) ≫ z
    rw [Algebra.algebraMap_self, show sp (RingHom.id O) = 𝟙 _ from Spec.map_id _,
      Category.id_comp]
  exact σ.symm_apply_eq.mp (RingHom.congr_fun hP.symm x)

/-- Vanishing of the coordinates on the chosen section controls the constant
coefficient of every series, also for a nontrivial coefficient automorphism. -/
theorem twistedEnd_center [Finite J] (hz : z ≫ π = 𝟙 _) (hzy : z (closedPoint O) = y)
    (hzero : C.pointEquiv O (CenteredPoint.ofSection O hz hzy) = 0)
    (hfix : z ≫ φ = sp σ.toRingHom ≫ z) (hy : φ y = y) (t : MvPowerSeries J O) :
    MvPowerSeries.constantCoeff (C.twistedEnd φ hy t) = σ (MvPowerSeries.constantCoeff t) := by
  have hc (s : MvPowerSeries J O) : MvPowerSeries.constantCoeff s =
      (CenteredPoint.ofSection O hz hzy).completedEval (C.ringEquiv.symm s) := by
    rw [← evalSeries_pointEquiv, hzero, evalSeries_zero]
    rfl
  rw [hc, hc, twistedEnd_apply, RingEquiv.symm_apply_apply]
  exact completedEval_twisted hz hzy hfix hy _

end Chart
#print axioms Chart.twistedEnd_germ
#print axioms Chart.twistedEnd_scalar
#print axioms Chart.twistedEnd_pow_coordEnd
#print axioms Chart.twistedEnd_center
end TorsionFields.Geometry.Disk
