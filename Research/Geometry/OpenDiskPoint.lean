import Research.Geometry.OpenDisk
import Research.Geometry.TwistedDiskChart

/-! Points of a scheme obtained from primes of a formal chart. Agreement of
endomorphisms on the resulting field-valued point detects their action on all
series modulo the prime: compare the germs first, then use Krull intersection. -/
noncomputable section
namespace TorsionFields.Geometry.Disk.Chart
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison OpenDisk

variable {O J : Type} [CommRing O] {X : Scheme.{0}} {π : X ⟶ Spec (.of O)} {y : X}
  (C : Chart π y J) {g h : X ⟶ X} {z : Spec (.of O) ⟶ X}
local notation "A" => (X.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

/-- The canonical point of the scheme over the power series ring of the chart. -/
def formalPoint : Spec (.of (R O J)) ⟶ X :=
  sp (C.ringEquiv.toRingHom.comp j) ≫ X.fromSpecStalk y

@[reassoc] theorem formalPoint_over : C.formalPoint ≫ π = sp (algebraMap O (R O J)) := by
  rw [formalPoint, Category.assoc, ← sp_stalkBase, ← sp_comp]
  exact congrArg sp (RingHom.ext fun a => C.apply_base a)

/-- Chart equivariance, including maps which act on the coefficients. -/
theorem formalPoint_comp_twisted (g : X ⟶ X) (hgy : g y = y) :
    C.formalPoint ≫ g = sp (C.twistedEnd g hgy) ≫ C.formalPoint := by
  let t := C.ringEquiv.toRingHom.comp j
  have ht : (C.twistedEnd g hgy).comp t = t.comp (loop g y hgy) :=
    RingHom.ext (C.twistedEnd_germ g hgy)
  change (sp t ≫ _) ≫ _ = _ ≫ sp t ≫ _
  rw [Category.assoc, ← loop_fromSpecStalk g y hgy, ← Category.assoc,
    ← sp_comp, ← Category.assoc, ← sp_comp, ht]

theorem formalPoint_comp (hg : g ≫ π = π) (hgy : g y = y) :
    C.formalPoint ≫ g = sp (C.coordEnd hg hgy).toRingHom ≫ C.formalPoint :=
  C.formalPoint_comp_twisted g hgy

variable [IsNoetherianRing (X.presheaf.stalk y)]

theorem formalPoint_closedPoint [IsLocalRing O] : C.formalPoint (closedPoint (R O J)) = y := by
  have := IsLocalHom.of_surjective C.ringEquiv.toRingHom C.ringEquiv.surjective
  change X.fromSpecStalk y (PrimeSpectrum.comap (C.ringEquiv.toRingHom.comp j) _) = y
  rw [comap_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- A chart centred at a section recovers it by setting the variables to zero. -/
theorem constantCoeff_formalPoint [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Finite J]
    (hz : z ≫ π = 𝟙 _) (hzy : z (closedPoint O) = y)
    (h0 : C.pointEquiv O (CenteredPoint.ofSection O hz hzy) = 0) :
    sp MvPowerSeries.constantCoeff ≫ C.formalPoint = z := by
  have he : MvPowerSeries.constantCoeff.comp (C.ringEquiv.toRingHom.comp j) = sectionEval z y hzy := by
    apply RingHom.ext
    intro a
    have ha := C.evalSeries_pointEquiv (CenteredPoint.ofSection O hz hzy) (C.ringEquiv (j a))
    rw [h0, evalSeries_zero, RingEquiv.symm_apply_apply, CenteredPoint.completedEval_ofSection] at ha
    exact ha
  rw [formalPoint, ← Category.assoc, ← sp_comp, he, sp_sectionEval]

variable {F : Type} [CommRing F]

/-- Local maps that agree modulo an ideal on the stalk agree there on the
whole completion. The test map `e` itself need not be local or continuous. -/
private lemma completion_ext_ker (e : Â →+* F) (u v : Â →+* Â) [IsLocalHom u] [IsLocalHom v]
    (he : (e.comp u).comp j = (e.comp v).comp j) : e.comp u = e.comp v := by
  have := isNoetherianRing_adicCompletion (maximalIdeal A)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.sub_mem_ker_iff,
    ← Ideal.Quotient.eq, IsHausdorff.eq_iff_smodEq (I := maximalIdeal Â)]
  intro n
  obtain ⟨a, ha⟩ := exists_approx n x
  have hb (w : Â →+* Â) [IsLocalHom w] : w x - w (j a) ∈ maximalIdeal Â ^ n := by
    have hm := Ideal.mem_map_of_mem w ha
    rw [map_sub, Ideal.map_pow] at hm
    exact Ideal.pow_right_mono (map_maximalIdeal_le w) n hm
  have hc : u (j a) - v (j a) ∈ RingHom.ker e :=
    (RingHom.sub_mem_ker_iff e).mpr (RingHom.congr_fun he a)
  have hd := Ideal.mem_map_of_mem (Ideal.Quotient.mk (RingHom.ker e))
    ((maximalIdeal Â ^ n).sub_mem (hb u) (hb v))
  rw [sub_sub_sub_comm, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hc, sub_zero, map_sub] at hd
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    Ideal.Quotient.algebraMap_eq]
  exact hd

/-- Equality after a general evaluation is equivalent to equality on formal
functions modulo the kernel, even for endomorphisms not over the base. -/
theorem formalPoint_twisted_eq_iff (e : R O J →+* F) (hgy : g y = y) (hhy : h y = y) :
    sp e ≫ C.formalPoint ≫ g = sp e ≫ C.formalPoint ≫ h ↔
      ∀ u, C.twistedEnd g hgy u - C.twistedEnd h hhy u ∈ RingHom.ker e := by
  let E := e.comp C.ringEquiv.toRingHom
  have he (f : X ⟶ X) (hf : f y = y) :
      sp ((E.comp (map (loop f y hf))).comp j) ≫ X.fromSpecStalk y = sp e ≫ C.formalPoint ≫ f := by
    have hm : (map (loop f y hf)).comp j = (j).comp (loop f y hf) :=
      RingHom.ext (map_algebraMap _)
    rw [RingHom.comp_assoc, hm]
    simp only [formalPoint, E, sp_comp, Category.assoc, loop_fromSpecStalk]
  constructor
  · intro H u
    have hh : E.comp (map (loop g y hgy)) = E.comp (map (loop h y hhy)) := by
      apply completion_ext_ker
      apply sp_inj
      rw [← cancel_mono (X.fromSpecStalk y), he, he, H]
    exact (RingHom.sub_mem_ker_iff e).mpr (RingHom.congr_fun hh (C.ringEquiv.symm u))
  · intro H
    have hh : e.comp (C.twistedEnd g hgy) = e.comp (C.twistedEnd h hhy) :=
      RingHom.ext fun u => (RingHom.sub_mem_ker_iff e).mp (H u)
    rw [C.formalPoint_comp_twisted g hgy, C.formalPoint_comp_twisted h hhy,
      ← Category.assoc, ← sp_comp, hh, sp_comp, Category.assoc]

theorem formalPoint_eq_iff (e : R O J →+* F) (hg : g ≫ π = π) (hgy : g y = y)
    (hh : h ≫ π = π) (hhy : h y = y) :
    sp e ≫ C.formalPoint ≫ g = sp e ≫ C.formalPoint ≫ h ↔
      ∀ u, C.coordEnd hg hgy u - C.coordEnd hh hhy u ∈ RingHom.ker e :=
  C.formalPoint_twisted_eq_iff e hgy hhy

theorem formalPoint_fixed_iff (e : R O J →+* F) (hg : g ≫ π = π) (hgy : g y = y) :
    sp e ≫ C.formalPoint ≫ g = sp e ≫ C.formalPoint ↔
      ∀ u, C.coordEnd hg hgy u - u ∈ RingHom.ker e := by
  have H := C.formalPoint_twisted_eq_iff e hgy (h := 𝟙 X) rfl
  have hid : C.twistedEnd (𝟙 X) rfl = RingHom.id _ := (C.twistedEnd_pow g hgy 0).symm
  rw [Category.comp_id, hid] at H
  exact H

variable (t : PrimeSpectrum (R O J))
local notation "ε" => algebraMap (R O J) t.asIdeal.ResidueField

theorem formalPoint_prime_eq_iff (hg : g ≫ π = π) (hgy : g y = y)
    (hh : h ≫ π = π) (hhy : h y = y) :
    sp ε ≫ C.formalPoint ≫ g = sp ε ≫ C.formalPoint ≫ h ↔
      ∀ u, C.coordEnd hg hgy u - C.coordEnd hh hhy u ∈ t.asIdeal := by
  rw [C.formalPoint_eq_iff ε hg hgy hh hhy, Ideal.ker_algebraMap_residueField]

theorem formalPoint_prime_fixed_iff (hg : g ≫ π = π) (hgy : g y = y) :
    sp ε ≫ C.formalPoint ≫ g = sp ε ≫ C.formalPoint ↔
      ∀ u, C.coordEnd hg hgy u - u ∈ t.asIdeal := by
  rw [C.formalPoint_fixed_iff ε hg hgy, Ideal.ker_algebraMap_residueField]

#print axioms formalPoint_over
#print axioms formalPoint_closedPoint
#print axioms constantCoeff_formalPoint
#print axioms formalPoint_comp_twisted
#print axioms formalPoint_comp
#print axioms formalPoint_twisted_eq_iff
#print axioms formalPoint_eq_iff
#print axioms formalPoint_fixed_iff
#print axioms formalPoint_prime_eq_iff
#print axioms formalPoint_prime_fixed_iff
end TorsionFields.Geometry.Disk.Chart
