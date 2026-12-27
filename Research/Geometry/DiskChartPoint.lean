import Research.Geometry.DiskEvaluation
import Research.Geometry.EndReduction
import Research.Geometry.InverseEvaluation
import Research.Geometry.SmoothParametersDimension

/-! Scheme points of a completed residue disk and the action of pointed endomorphisms. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
  {X : Scheme.{0}} {π : X ⟶ Spec (.of O)} {y : X} {u : X ⟶ X}
  {z : Spec (.of O) ⟶ X} {ι : Type*}

/-- Actual points over the base whose closed point is `y`. -/
abbrev CenteredPoint (π : X ⟶ Spec (.of O)) (y : X) (R : Type) [CommRing R]
    [IsLocalRing R] [Algebra O R] :=
  {P : Spec (.of R) ⟶ X // P ≫ π = sp (algebraMap O R) ∧ P (closedPoint R) = y}

/-- A chart uses the coefficient action induced by the structure morphism. -/
abbrev Chart (π : X ⟶ Spec (.of O)) (y : X) (ι : Type*) :=
  letI := (stalkBase π y).toAlgebra
  AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y) ≃ₐ[O]
    MvPowerSeries ι O

variable [IsLocalRing R] [Algebra O R] [IsLocalRing S] [Algebra O S]

namespace CenteredPoint
variable (P : CenteredPoint π y R)

def baseChange (g : R →ₐ[O] S) [IsLocalHom g] : CenteredPoint π y S := by
  have : IsLocalHom g.toRingHom := ⟨fun a => isUnit_of_map_unit g a⟩
  refine ⟨sp g.toRingHom ≫ P.val, ?_, ?_⟩
  · rw [Category.assoc, P.property.1, ← sp_comp]
    exact congrArg sp g.comp_algebraMap
  · change P.val (PrimeSpectrum.comap g.toRingHom (closedPoint S)) = y
    rw [comap_closedPoint, P.property.2]

def postcomp (hu : u ≫ π = π) (hy : u y = y) : CenteredPoint π y R :=
  ⟨P.val ≫ u, by rw [Category.assoc, hu, P.property.1], (congrArg u P.property.2).trans hy⟩

/-- The extension of a section to the value ring. -/
def ofSection (R : Type) [CommRing R] [IsLocalRing R] [Algebra O R] [IsLocalRing O]
    [IsLocalHom (algebraMap O R)] (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) :
    CenteredPoint π y R :=
  ⟨sp (algebraMap O R) ≫ z, by rw [Category.assoc, hz, Category.comp_id], by
    change z (PrimeSpectrum.comap (algebraMap O R) (closedPoint R)) = y
    rw [comap_closedPoint, hy]⟩

local notation "A" => (X.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

variable [IsAdicComplete (maximalIdeal R) R]

/-- Extension of the map on germs to the completed local ring. -/
def completedEval : Â →+* R :=
  (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm.toRingEquiv.toRingHom.comp
    (map (sectionEval P.val y P.property.2))

@[simp] theorem completedEval_algebraMap (a : A) :
    P.completedEval (j a) = sectionEval P.val y P.property.2 a := by
  rw [completedEval, RingHom.comp_apply, map_algebraMap]
  exact (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm_apply_apply _

theorem sp_completedEval : sp (P.completedEval.comp j) ≫ X.fromSpecStalk y = P.val := by
  rw [show P.completedEval.comp j = sectionEval P.val y P.property.2 from
    RingHom.ext P.completedEval_algebraMap, sp_sectionEval]

theorem completedEval_base (a : O) :
    P.completedEval (j (stalkBase π y a)) = algebraMap O R a := by
  suffices (P.completedEval.comp j).comp (stalkBase π y) = algebraMap O R from
    RingHom.congr_fun this a
  apply sp_inj
  rw [sp_comp, sp_stalkBase, ← Category.assoc, sp_completedEval, P.property.1]

theorem completedEval_ofSection [IsLocalRing O] [IsLocalHom (algebraMap O R)]
    (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) (a : A) :
    (ofSection R hz hy).completedEval (j a) = algebraMap O R (sectionEval z y hy a) := by
  suffices (ofSection R hz hy).completedEval.comp j =
      (algebraMap O R).comp (sectionEval z y hy) from RingHom.congr_fun this a
  apply sp_inj
  rw [← cancel_mono (X.fromSpecStalk y), sp_completedEval, sp_comp, Category.assoc, sp_sectionEval]
  rfl

variable [IsNoetherianRing (X.presheaf.stalk y)]

instance : IsLocalHom P.completedEval := by
  apply ((local_hom_TFAE _).out 1 3).mpr
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map,
    show P.completedEval.comp j = sectionEval P.val y P.property.2 from
      RingHom.ext P.completedEval_algebraMap]
  exact map_maximalIdeal_le _

/-- A local map out of the completion is determined by the actual scheme point. -/
theorem completedEval_eq (g : Â →+* R) [IsLocalHom g]
    (hg : sp (g.comp j) ≫ X.fromSpecStalk y = P.val) : P.completedEval = g := by
  have he : P.completedEval.comp j = g.comp j := by
    apply sp_inj
    rw [← cancel_mono (X.fromSpecStalk y), sp_completedEval, hg]
  apply RingHom.ext
  intro x
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)]
  intro n
  obtain ⟨a, ha⟩ := exists_approx n x
  have h (f : Â →+* R) [IsLocalHom f] : f x - f (j a) ∈ maximalIdeal R ^ n := by
    have hm := Ideal.mem_map_of_mem f ha
    rw [map_sub, Ideal.map_pow] at hm
    exact Ideal.pow_right_mono (map_maximalIdeal_le f) n hm
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    Ideal.Quotient.eq.mpr (h P.completedEval), Ideal.Quotient.eq.mpr (h g),
    show P.completedEval (j a) = g (j a) from RingHom.congr_fun he a]

theorem completedEval_baseChange [IsAdicComplete (maximalIdeal S) S]
    (g : R →ₐ[O] S) [IsLocalHom g] :
    (P.baseChange g).completedEval = g.toRingHom.comp P.completedEval := by
  have : IsLocalHom g.toRingHom := ⟨fun a => isUnit_of_map_unit g a⟩
  apply completedEval_eq
  rw [RingHom.comp_assoc, sp_comp, Category.assoc, sp_completedEval]
  rfl

theorem completedEval_postcomp (hu : u ≫ π = π) (hy : u y = y) :
    (P.postcomp hu hy).completedEval = P.completedEval.comp (map (loop u y hy)) := by
  apply completedEval_eq
  rw [RingHom.comp_assoc, show (map (loop u y hy)).comp j = (j).comp (loop u y hy) from
    RingHom.ext (map_algebraMap _), ← RingHom.comp_assoc, sp_comp, Category.assoc,
    loop_fromSpecStalk, ← Category.assoc, sp_completedEval]
  rfl

end CenteredPoint

namespace Chart
variable (φ : Chart π y ι)
local notation "A" => (X.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

/-- The underlying ring equivalence, without needing a separate stalk algebra instance. -/
abbrev ringEquiv : Â ≃+* MvPowerSeries ι O := by
  let := (stalkBase π y).toAlgebra
  exact φ.toRingEquiv

@[simp] theorem apply_base (a : O) : φ.ringEquiv (j (stalkBase π y a)) = MvPowerSeries.C a := by
  let := (stalkBase π y).toAlgebra
  exact φ.commutes a

/-- The pullback on series in this chart, for any endomorphism fixing the closed point.
It need not fix a lift of that point. -/
def coordEnd (hu : u ≫ π = π) (hy : u y = y) : MvPowerSeries ι O →ₐ[O] MvPowerSeries ι O :=
  ⟨φ.ringEquiv.toRingHom.comp ((map (loop u y hy)).comp φ.ringEquiv.symm.toRingHom), by
    intro a
    change φ.ringEquiv (map (loop u y hy) (φ.ringEquiv.symm (MvPowerSeries.C a))) =
      MvPowerSeries.C a
    rw [← φ.apply_base a, RingEquiv.symm_apply_apply, map_algebraMap, loop_stalkBase hu]⟩

theorem coordEnd_apply (hu : u ≫ π = π) (hy : u y = y) (p : MvPowerSeries ι O) :
    φ.coordEnd hu hy p = φ.ringEquiv (map (loop u y hy) (φ.ringEquiv.symm p)) := rfl

theorem coordEnd_comp {v : X ⟶ X} (hu : u ≫ π = π) (hyu : u y = y)
    (hv : v ≫ π = π) (hyv : v y = y) :
    φ.coordEnd (u := u ≫ v) (by rw [Category.assoc, hv, hu])
      (by rw [Scheme.Hom.comp_apply, hyu, hyv]) =
      (φ.coordEnd hu hyu).comp (φ.coordEnd hv hyv) := by
  apply AlgHom.ext
  intro p
  simp only [AlgHom.comp_apply, coordEnd_apply, loop_comp u v y hyu hyv, map_comp,
    RingHom.comp_apply, RingEquiv.symm_apply_apply]

omit [IsLocalRing R] in
private theorem local_comp (f : MvPowerSeries ι O →ₐ[O] R) [IsLocalHom f] :
    IsLocalHom (f.toRingHom.comp φ.ringEquiv.toRingHom) :=
  ⟨fun a h => isUnit_of_map_unit φ.ringEquiv a (isUnit_of_map_unit f _ h)⟩

variable [IsNoetherianRing (X.presheaf.stalk y)]

instance coordEnd_isLocalHom (hu : u ≫ π = π) (hy : u y = y) :
    IsLocalHom (φ.coordEnd hu hy) :=
  ⟨fun p h => isUnit_of_map_unit φ.ringEquiv.symm p
    (isUnit_of_map_unit (map (loop u y hy)) _ (isUnit_of_map_unit φ.ringEquiv _ h))⟩

/-- In the chart, the reduction congruence holds for every formal function. -/
theorem coordEnd_reduces {a : O} {q : ℕ} (h : Reduces π u a q) (hy : u y = y)
    (p : MvPowerSeries ι O) :
    φ.coordEnd h.over hy p - p ^ q ∈ Ideal.span {MvPowerSeries.C a} := by
  have hd := map_dvd φ.ringEquiv
    (Ideal.mem_span_singleton.mp (map_frobenius (h.loop_congr hy) (φ.ringEquiv.symm p)))
  rw [apply_base, map_sub, map_pow, RingEquiv.apply_symm_apply] at hd
  exact Ideal.mem_span_singleton.mpr hd

private def ofSeries (f : {f : MvPowerSeries ι O →ₐ[O] R // IsLocalHom f}) :
    CenteredPoint π y R := by
  let g := f.val.toRingHom.comp φ.ringEquiv.toRingHom
  have := f.property
  have : IsLocalHom g := φ.local_comp f.val
  refine ⟨sp (g.comp j) ≫ X.fromSpecStalk y, ?_, ?_⟩
  · rw [Category.assoc, ← sp_stalkBase, ← sp_comp]
    apply congrArg sp
    apply RingHom.ext
    intro a
    change f.val (φ.ringEquiv (j (stalkBase π y a))) = _
    rw [apply_base]
    exact f.val.commutes a
  · change X.fromSpecStalk y (PrimeSpectrum.comap (g.comp j) (closedPoint R)) = y
    rw [comap_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint

variable [IsAdicComplete (maximalIdeal R) R]

private def toSeries (P : CenteredPoint π y R) :
    {f : MvPowerSeries ι O →ₐ[O] R // IsLocalHom f} := by
  refine ⟨⟨P.completedEval.comp φ.ringEquiv.symm.toRingHom, ?_⟩, ?_⟩
  · intro a
    change P.completedEval (φ.ringEquiv.symm (MvPowerSeries.C a)) = _
    rw [← φ.apply_base, RingEquiv.symm_apply_apply, P.completedEval_base]
  · exact ⟨fun p h => isUnit_of_map_unit φ.ringEquiv.symm p
      (isUnit_of_map_unit P.completedEval _ h)⟩

private def seriesEquiv : CenteredPoint π y R ≃
    {f : MvPowerSeries ι O →ₐ[O] R // IsLocalHom f} where
  toFun := φ.toSeries
  invFun := φ.ofSeries
  left_inv P := by
    have he : (φ.toSeries P).val.toRingHom.comp φ.ringEquiv.toRingHom = P.completedEval := by
      apply RingHom.ext
      intro a
      exact congrArg P.completedEval (φ.ringEquiv.symm_apply_apply a)
    apply Subtype.ext
    change sp (((φ.toSeries P).val.toRingHom.comp φ.ringEquiv.toRingHom).comp j) ≫
      X.fromSpecStalk y = P.val
    rw [he, P.sp_completedEval]
  right_inv f := by
    have := f.property
    have := φ.local_comp f.val
    have he := (φ.ofSeries f).completedEval_eq
      (f.val.toRingHom.comp φ.ringEquiv.toRingHom) rfl
    apply Subtype.ext
    apply AlgHom.ext
    intro p
    change (φ.ofSeries f).completedEval (φ.ringEquiv.symm p) = f.val p
    rw [he]
    exact congrArg f.val (φ.ringEquiv.apply_symm_apply p)

section Points
variable [Finite ι] [Nontrivial O] [IsLocalHom (algebraMap O R)]

/-- Coordinates of all scheme points over `O` reducing to `y`. -/
def pointEquiv (R : Type) [CommRing R] [IsLocalRing R] [Algebra O R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap O R)] :
    CenteredPoint π y R ≃ (ι → maximalIdeal R) :=
  φ.seriesEquiv.trans (localSeriesEquiv ι O R)

theorem pointEquiv_apply (P : CenteredPoint π y R) (i : ι) :
    (φ.pointEquiv R P i).val = P.completedEval (φ.ringEquiv.symm (MvPowerSeries.X i)) := rfl

theorem pointEquiv_symm_val (t : ι → maximalIdeal R) :
    ((φ.pointEquiv R).symm t).val =
      sp (((evalSeries t).toRingHom.comp φ.ringEquiv.toRingHom).comp j) ≫
        X.fromSpecStalk y := rfl

/-- The value of every formal function is the evaluation of its series. -/
theorem evalSeries_pointEquiv (P : CenteredPoint π y R) (p : MvPowerSeries ι O) :
    evalSeries (φ.pointEquiv R P) p = P.completedEval (φ.ringEquiv.symm p) :=
  AlgHom.congr_fun (evalSeries_unique _ (φ.toSeries P).val (fun _ => rfl)).symm p

theorem pointEquiv_baseChange [IsAdicComplete (maximalIdeal S) S]
    [IsLocalHom (algebraMap O S)] (P : CenteredPoint π y R) (g : R →ₐ[O] S) [IsLocalHom g] :
    φ.pointEquiv S (P.baseChange g) = mapDiskPoint g (φ.pointEquiv R P) := by
  funext i
  apply Subtype.ext
  rw [pointEquiv_apply, CenteredPoint.completedEval_baseChange]
  rfl

theorem pointEquiv_aut (P : CenteredPoint π y R) (σ : R ≃ₐ[O] R) :
    φ.pointEquiv R (P.baseChange σ.toAlgHom) = mapDiskPoint σ (φ.pointEquiv R P) :=
  φ.pointEquiv_baseChange P σ.toAlgHom

/-- The coordinate action is evaluation of the conjugated completed loop map.
This formula does not require the constant coefficients to vanish. -/
theorem pointEquiv_postcomp (P : CenteredPoint π y R) (hu : u ≫ π = π) (hy : u y = y) (i : ι) :
    (φ.pointEquiv R (P.postcomp hu hy) i).val =
      evalSeries (φ.pointEquiv R P) (φ.coordEnd hu hy (MvPowerSeries.X i)) := by
  rw [pointEquiv_apply, CenteredPoint.completedEval_postcomp, evalSeries_pointEquiv,
    coordEnd_apply, RingEquiv.symm_apply_apply]
  rfl

theorem pointEquiv_symm_baseChange [IsAdicComplete (maximalIdeal S) S]
    [IsLocalHom (algebraMap O S)] (t : ι → maximalIdeal R) (g : R →ₐ[O] S) [IsLocalHom g] :
    ((φ.pointEquiv S).symm (mapDiskPoint g t)).val =
      sp g.toRingHom ≫ ((φ.pointEquiv R).symm t).val := by
  suffices (φ.pointEquiv S).symm (mapDiskPoint g t) =
      ((φ.pointEquiv R).symm t).baseChange g from congrArg Subtype.val this
  rw [Equiv.symm_apply_eq, pointEquiv_baseChange, Equiv.apply_symm_apply]

/-- A scheme-theoretic preimage condition is exactly the system of series equations. -/
theorem pointEquiv_symm_postcomp_iff (hu : u ≫ π = π) (hy : u y = y)
    (t s : ι → maximalIdeal R) :
    ((φ.pointEquiv R).symm t).val ≫ u = ((φ.pointEquiv R).symm s).val ↔
      ∀ i, evalSeries t (φ.coordEnd hu hy (MvPowerSeries.X i)) = (s i).val := by
  change (((φ.pointEquiv R).symm t).postcomp hu hy).val = _ ↔ _
  rw [Subtype.val_inj, Equiv.eq_symm_apply, funext_iff]
  exact forall_congr' fun i => by
    rw [Subtype.ext_iff, pointEquiv_postcomp, Equiv.apply_symm_apply]

end Points

variable [Finite ι] [IsLocalRing O]

/-- If the parameters are the generators of the section ideal, the section and
every base extension of it have coordinates zero. -/
theorem pointEquiv_section (R : Type) [CommRing R] [IsLocalRing R] [Algebra O R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap O R)]
    (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) {x : ι → A}
    (hker : RingHom.ker (sectionEval z y hy) = Ideal.span (Set.range x))
    (hx : ∀ i, φ.ringEquiv (j (x i)) = MvPowerSeries.X i) :
    φ.pointEquiv R (CenteredPoint.ofSection R hz hy) = 0 := by
  funext i
  have hi : x i ∈ RingHom.ker (sectionEval z y hy) := by
    rw [hker]
    exact Ideal.subset_span (Set.mem_range_self i)
  apply Subtype.ext
  rw [pointEquiv_apply, ← hx i, RingEquiv.symm_apply_apply, CenteredPoint.completedEval_ofSection,
    RingHom.mem_ker.mp hi, map_zero]
  rfl

variable [IsAdicComplete (maximalIdeal O) O]

/-- Fixing the whole section, not just its reduction, kills the constant terms. -/
theorem coordEnd_constantCoeff_X (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y)
    (hzero : φ.pointEquiv O (CenteredPoint.ofSection O hz hy) = 0)
    (hu : u ≫ π = π) (hyu : u y = y) (hfix : z ≫ u = z) (i : ι) :
    MvPowerSeries.constantCoeff (φ.coordEnd hu hyu (MvPowerSeries.X i)) = 0 := by
  have he : (CenteredPoint.ofSection O hz hy).postcomp hu hyu =
      CenteredPoint.ofSection O hz hy := by
    apply Subtype.ext
    change (sp (algebraMap O O) ≫ z) ≫ u = sp (algebraMap O O) ≫ z
    rw [Category.assoc, hfix]
  have hi := φ.pointEquiv_postcomp (CenteredPoint.ofSection O hz hy) hu hyu i
  rw [he, hzero, evalSeries_zero] at hi
  exact hi.symm

theorem coordEnd_eq_subst [IsNoetherianRing O] (hu : u ≫ π = π) (hy : u y = y)
    (h : ∀ i, MvPowerSeries.constantCoeff (φ.coordEnd hu hy (MvPowerSeries.X i)) = 0)
    (p : MvPowerSeries ι O) :
    φ.coordEnd hu hy p =
      MvPowerSeries.subst (fun i => φ.coordEnd hu hy (MvPowerSeries.X i)) p := by
  have := series_isAdicComplete (ι := ι) (O := O)
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero h
  have he : φ.coordEnd hu hy = MvPowerSeries.substAlgHom hs :=
    localSeries_ext fun i => (MvPowerSeries.substAlgHom_X hs i).symm
  exact (AlgHom.congr_fun he p).trans (MvPowerSeries.substAlgHom_apply hs p)

end Chart

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
local notation "A" => (X.presheaf.stalk y)
local notation "Â" => AdicCompletion (maximalIdeal A) A

/-- A smooth section gives a chart to which `Chart.pointEquiv_section` applies. -/
theorem exists_smoothAt_chart [LocallyOfFiniteType π] (hz : z ≫ π = 𝟙 _)
    (hy : z (closedPoint O) = y) (hs : (π.stalkMap y).hom.FormallySmooth) :
    letI := (stalkBase π y).toAlgebra
    ∃ (x : Fin (Module.finrank A Ω[A⁄O]) → A)
      (φ : Chart π y (Fin (Module.finrank A Ω[A⁄O]))),
      RingHom.ker (sectionEval z y hy) = Ideal.span (Set.range x) ∧
      ∀ i, φ.ringEquiv (algebraMap A Â (x i)) = MvPowerSeries.X i := by
  let := (stalkBase π y).toAlgebra
  obtain ⟨hf, hs'⟩ := stalkBase_essFiniteType_formallySmooth hs
  have : Algebra.EssFiniteType O A := hf
  have : Algebra.FormallySmooth O A := hs'
  let e : A →ₐ[O] O := ⟨sectionEval z y hy, sectionEval_stalkBase hz hy⟩
  exact exists_smooth_completion_parameters e

theorem exists_chart_of_smoothOfRelativeDimension (n : ℕ) [SmoothOfRelativeDimension n π]
    (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) :
    ∃ (x : Fin n → A) (φ : Chart π y (Fin n)),
      RingHom.ker (sectionEval z y hy) = Ideal.span (Set.range x) ∧
      ∀ i, φ.ringEquiv (algebraMap A Â (x i)) = MvPowerSeries.X i := by
  have := SmoothOfRelativeDimension.smooth n π
  have hs : y ∈ π.smoothLocus := by rw [π.smoothLocus_eq_top]; exact Set.mem_univ _
  have hb : π y = closedPoint O := by
    rw [← hy]
    exact congrArg (fun f : Spec (.of O) ⟶ Spec (.of O) => f (closedPoint O)) hz
  rw [← finrank_stalk_of_smoothOfRelativeDimension n hb]
  exact exists_smoothAt_chart hz hy hs

#print axioms Chart.pointEquiv
#print axioms Chart.evalSeries_pointEquiv
#print axioms Chart.pointEquiv_baseChange
#print axioms Chart.pointEquiv_aut
#print axioms Chart.pointEquiv_postcomp
#print axioms Chart.pointEquiv_symm_baseChange
#print axioms Chart.pointEquiv_symm_postcomp_iff
#print axioms Chart.pointEquiv_section
#print axioms Chart.coordEnd_comp
#print axioms Chart.coordEnd_reduces
#print axioms Chart.coordEnd_constantCoeff_X
#print axioms Chart.coordEnd_eq_subst
#print axioms exists_smoothAt_chart
#print axioms exists_chart_of_smoothOfRelativeDimension
end TorsionFields.Geometry.Disk
