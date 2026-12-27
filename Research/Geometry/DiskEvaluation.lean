import Research.Geometry.SmoothCompletionLift
import Research.Geometry.SmoothCompletionSeries
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Integral points of a formal disk, by the universal property of adic completion. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing MvPowerSeries

variable {ι O R : Type*} [CommRing O] [CommRing R] [Algebra O R] [IsLocalRing R]

private theorem map_span_X_le (f : MvPowerSeries ι O →ₐ[O] R)
    (hf : ∀ i, f (X i) ∈ maximalIdeal R) :
    (Ideal.span (Set.range X)).map f ≤ maximalIdeal R := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hf i

theorem localSeries_X_mem [Nontrivial O] (f : MvPowerSeries ι O →ₐ[O] R) [IsLocalHom f]
    (i : ι) : f (X i) ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, isUnit_iff_constantCoeff,
    constantCoeff_X]
  exact not_isUnit_zero

section Series
variable [Finite ι]

/-- At precision `n`, every map taking the variables into the maximal ideal is
polynomial evaluation on the terms of total degree strictly less than `n`. -/
theorem seriesHom_mk (f : MvPowerSeries ι O →ₐ[O] R)
    (hf : ∀ i, f (X i) ∈ maximalIdeal R) (p : MvPowerSeries ι O) (n : ℕ) :
    Ideal.Quotient.mk (maximalIdeal R ^ n) (f p) =
      MvPolynomial.aeval (fun i => Ideal.Quotient.mk (maximalIdeal R ^ n) (f (X i)))
        (truncTotal n p) := by
  let j := IsScalarTower.toAlgHom O (MvPolynomial ι O) (MvPowerSeries ι O)
  let q := Ideal.Quotient.mkₐ O (maximalIdeal R ^ n)
  have he : (q.comp f).comp j = MvPolynomial.aeval (fun i => q (f (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact congrArg (fun x => q (f x)) (MvPolynomial.coe_X i)
  have h : p - ↑(truncTotal n p) ∈ (Ideal.span (Set.range X)) ^ n := by
    rw [mem_span_X_pow_iff, map_sub, sub_eq_zero, truncTotalAlgHom_apply]
    exact ((truncTotalAlgHom ι O n).commutes (truncTotal n p)).symm
  have hm := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow, map_sub] at hm
  exact (Ideal.Quotient.eq.mpr (Ideal.pow_right_mono (map_span_X_le f hf) n hm)).trans
    (DFunLike.congr_fun he (truncTotal n p))

/-- Separatedness suffices for uniqueness; continuity is automatic. -/
theorem seriesHom_ext [IsHausdorff (maximalIdeal R) R] {f g : MvPowerSeries ι O →ₐ[O] R}
    (hf : ∀ i, f (X i) ∈ maximalIdeal R) (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply AlgHom.ext
  intro p
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    seriesHom_mk f hf, seriesHom_mk g (fun i => h i ▸ hf i)]
  simp only [h]

theorem localSeries_ext [Nontrivial O] [IsHausdorff (maximalIdeal R) R]
    {f g : MvPowerSeries ι O →ₐ[O] R} [IsLocalHom f]
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  seriesHom_ext (localSeries_X_mem f) h

variable [IsAdicComplete (maximalIdeal R) R]

private theorem exists_evalSeries (t : ι → maximalIdeal R) :
    ∃ f : MvPowerSeries ι O →ₐ[O] R, ∀ p : MvPolynomial ι O,
      f p = MvPolynomial.aeval (fun i => (t i).val) p := by
  let e : MvPolynomial ι O →ₐ[O] R := MvPolynomial.aeval (fun i => (t i).val)
  have he : (MvPolynomial.idealOfVars ι O).map e ≤ maximalIdeal R := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ maximalIdeal R
    rw [show e (MvPolynomial.X i) = (t i).val from MvPolynomial.aeval_X _ _]
    exact (t i).property
  obtain ⟨g, hg⟩ := exists_completionLift _ _ e he
  refine ⟨g.comp ((toAdicCompletionAlgEquiv ι O).toAlgHom.restrictScalars O), fun p => ?_⟩
  change g (toAdicCompletion ι O p) = _
  rw [toAdicCompletion_coe]
  exact hg p

/-- Evaluate a formal series at an integral point of the open disk. Only the
value ring must be complete; the coefficient ring need not even be local. -/
noncomputable def evalSeries (t : ι → maximalIdeal R) : MvPowerSeries ι O →ₐ[O] R :=
  (exists_evalSeries (O := O) t).choose

@[simp] theorem evalSeries_coe (t : ι → maximalIdeal R) (p : MvPolynomial ι O) :
    evalSeries t (p : MvPowerSeries ι O) = MvPolynomial.aeval (fun i => (t i).val) p :=
  (exists_evalSeries (O := O) t).choose_spec p

@[simp] theorem evalSeries_X (t : ι → maximalIdeal R) (i : ι) :
    evalSeries (O := O) t (X i) = (t i).val := by
  rw [← MvPolynomial.coe_X, evalSeries_coe, MvPolynomial.aeval_X]

@[simp] theorem evalSeries_C (t : ι → maximalIdeal R) (a : O) :
    evalSeries t (C a) = algebraMap O R a :=
  (evalSeries t).commutes a

theorem evalSeries_unique (t : ι → maximalIdeal R) (f : MvPowerSeries ι O →ₐ[O] R)
    (h : ∀ i, f (X i) = (t i).val) : f = evalSeries t :=
  seriesHom_ext (fun i => by rw [h]; exact (t i).property) fun i => by rw [h, evalSeries_X]

@[simp] theorem evalSeries_zero (p : MvPowerSeries ι O) :
    evalSeries (0 : ι → maximalIdeal R) p = algebraMap O R (constantCoeff p) := by
  let f : MvPowerSeries ι O →ₐ[O] R := ⟨(algebraMap O R).comp constantCoeff, fun a =>
    congrArg (algebraMap O R) (constantCoeff_C a)⟩
  have h : f = evalSeries (0 : ι → maximalIdeal R) := by
    apply evalSeries_unique
    intro i
    change algebraMap O R (constantCoeff (X i : MvPowerSeries ι O)) = 0
    rw [constantCoeff_X, map_zero]
  exact DFunLike.congr_fun h.symm p

theorem mk_evalSeries (t : ι → maximalIdeal R) (p : MvPowerSeries ι O) (n : ℕ) :
    Ideal.Quotient.mk (maximalIdeal R ^ n) (evalSeries t p) =
      MvPolynomial.aeval (fun i => Ideal.Quotient.mk (maximalIdeal R ^ n) (t i).val)
        (truncTotal n p) := by
  rw [seriesHom_mk (evalSeries t) (fun i => by rw [evalSeries_X]; exact (t i).property)]
  simp only [evalSeries_X]

/-- Congruent points give congruent values at the same precision. -/
theorem evalSeries_congr {t u : ι → maximalIdeal R} {n : ℕ}
    (h : ∀ i, (t i).val - (u i).val ∈ maximalIdeal R ^ n) (p : MvPowerSeries ι O) :
    evalSeries t p - evalSeries u p ∈ maximalIdeal R ^ n := by
  rw [← Ideal.Quotient.eq, mk_evalSeries, mk_evalSeries,
    funext (fun i => Ideal.Quotient.eq.mpr (h i))]

@[simp] theorem residue_evalSeries (t : ι → maximalIdeal R) (p : MvPowerSeries ι O) :
    residue R (evalSeries t p) = residue R (algebraMap O R (constantCoeff p)) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← evalSeries_C t, ← map_sub]
  apply Ideal.map_le_iff_le_comap.mp (map_span_X_le (evalSeries t) (fun i => by
    rw [evalSeries_X]; exact (t i).property))
  exact mem_span_X_of_constantCoeff_zero (by rw [map_sub, constantCoeff_C, sub_self])

theorem evalSeries_mem (t : ι → maximalIdeal R) {p : MvPowerSeries ι O}
    (hp : constantCoeff p = 0) : evalSeries t p ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, residue_evalSeries, hp, map_zero, map_zero]

instance evalSeries_isLocalHom [IsLocalHom (algebraMap O R)] (t : ι → maximalIdeal R) :
    IsLocalHom (evalSeries (O := O) t) where
  map_nonunit p hp := by
    by_contra hn
    apply (hp.map (residue R)).ne_zero
    rwa [residue_evalSeries, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_map_iff, ← isUnit_iff_constantCoeff]

instance evalSeries_toRingHom_isLocalHom [IsLocalHom (algebraMap O R)] (t : ι → maximalIdeal R) :
    IsLocalHom (evalSeries (O := O) t).toRingHom where
  map_nonunit p := IsLocalHom.map_nonunit (f := evalSeries (O := O) t) p

/-- Substitution by any origin-preserving vector, including a change of dimension. -/
theorem evalSeries_subst {κ : Type*} [Finite κ] (t : ι → maximalIdeal R)
    (a : κ → MvPowerSeries ι O) (ha : ∀ i, constantCoeff (a i) = 0) (p : MvPowerSeries κ O) :
    evalSeries t (subst a p) =
      evalSeries (fun i => ⟨evalSeries t (a i), evalSeries_mem t (ha i)⟩) p := by
  let f : MvPowerSeries κ O →ₐ[O] R :=
    (evalSeries t).comp (substAlgHom (hasSubst_of_constantCoeff_zero ha))
  have h : f = evalSeries (fun i => ⟨evalSeries t (a i), evalSeries_mem t (ha i)⟩) := by
    apply evalSeries_unique
    intro i
    simp only [f, AlgHom.comp_apply, substAlgHom_X]
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero ha)]
  exact DFunLike.congr_fun h p
end Series

section Points
variable (ι O R) [Finite ι] [Nontrivial O] [IsLocalHom (algebraMap O R)]
  [IsAdicComplete (maximalIdeal R) R]

/-- Local algebra maps out of the disk are represented by their coordinates. -/
noncomputable def localSeriesEquiv :
    {f : MvPowerSeries ι O →ₐ[O] R // IsLocalHom f} ≃ (ι → maximalIdeal R) where
  toFun f i := ⟨f.val (X i), by let _ := f.property; exact localSeries_X_mem f.val i⟩
  invFun t := ⟨evalSeries t, inferInstance⟩
  left_inv f := Subtype.ext (evalSeries_unique _ f.val (fun _ => rfl)).symm
  right_inv t := funext fun i => Subtype.ext (evalSeries_X (O := O) t i)

@[simp] theorem localSeriesEquiv_apply (f : {f : MvPowerSeries ι O →ₐ[O] R // IsLocalHom f})
    (i : ι) : (localSeriesEquiv ι O R f i).val = f.val (X i) := rfl

@[simp] theorem localSeriesEquiv_symm_apply (t : ι → maximalIdeal R) :
    ((localSeriesEquiv ι O R).symm t).val = evalSeries t := rfl
end Points

section Functoriality
variable {S : Type*} [CommRing S] [IsLocalRing S]

/-- Transport the coordinates of a disk point along a local map. -/
def mapDiskPoint {F : Type*} [FunLike F R S] [MonoidHomClass F R S] (g : F) [IsLocalHom g]
    (t : ι → maximalIdeal R) (i : ι) : maximalIdeal S :=
  ⟨g (t i).val, by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (t i).property⟩

variable [Finite ι] [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal S) S]

theorem comp_evalSeries [Algebra O S] (g : R →ₐ[O] S) [IsLocalHom g] (t : ι → maximalIdeal R) :
    g.comp (evalSeries t) = evalSeries (mapDiskPoint g t) := by
  apply evalSeries_unique
  intro i
  rw [AlgHom.comp_apply, evalSeries_X]
  rfl

/-- Naturality also holds when the coefficient ring changes, e.g. upon reduction. -/
theorem map_evalSeries {P : Type*} [CommRing P] [Algebra P S]
    (f : O →+* P) (g : R →+* S) [IsLocalHom g]
    (h : ∀ a, g (algebraMap O R a) = algebraMap P S (f a))
    (t : ι → maximalIdeal R) (p : MvPowerSeries ι O) :
    g (evalSeries t p) = evalSeries (mapDiskPoint g t) (MvPowerSeries.map f p) := by
  let _ : Algebra O S := (g.comp (algebraMap O R)).toAlgebra
  let G : R →ₐ[O] S := ⟨g, fun _ => rfl⟩
  let _ : IsLocalHom G := ⟨fun x => IsLocalHom.map_nonunit (f := g) x⟩
  let u : MvPowerSeries ι O →ₐ[O] S :=
    ⟨(evalSeries (O := P) (mapDiskPoint g t)).toRingHom.comp (MvPowerSeries.map f), fun a => by
      change evalSeries (mapDiskPoint g t) (MvPowerSeries.map f (C a : MvPowerSeries ι O)) =
        g (algebraMap O R a)
      rw [map_C, evalSeries_C, h]⟩
  have hu : u = evalSeries (mapDiskPoint g t) := by
    apply evalSeries_unique
    intro i
    change evalSeries (mapDiskPoint g t) (MvPowerSeries.map f (X i : MvPowerSeries ι O)) = _
    rw [map_X, evalSeries_X]
  exact DFunLike.congr_fun ((comp_evalSeries G t).trans hu.symm) p
end Functoriality

#print axioms evalSeries
#print axioms evalSeries_X
#print axioms localSeries_ext
#print axioms evalSeries_unique
#print axioms mk_evalSeries
#print axioms evalSeries_congr
#print axioms residue_evalSeries
#print axioms evalSeries_isLocalHom
#print axioms evalSeries_subst
#print axioms localSeriesEquiv
#print axioms comp_evalSeries
#print axioms map_evalSeries
end TorsionFields.Geometry.Disk
