import Research.Geometry.LubinCoordinatesCentralizer
import Research.Geometry.DiskEvaluation

/-! Simultaneous integral Lubin coordinates on points of a formal disk. -/
noncomputable section
namespace TorsionFields.Geometry
open IsLocalRing MvPowerSeries

namespace Disk
variable {ι κ μ O R S : Type*} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R]
  [IsAdicComplete (maximalIdeal R) R] [Finite ι]

/-- Evaluate a pointed tuple of series at a point of the open disk. -/
def evalMap (F : κ → MvPowerSeries ι O) (hF : ∀ i, constantCoeff (F i) = 0)
    (t : ι → maximalIdeal R) (i : κ) : maximalIdeal R :=
  ⟨evalSeries t (F i), evalSeries_mem t (hF i)⟩

@[simp] theorem evalMap_val (F : κ → MvPowerSeries ι O) (hF : ∀ i, constantCoeff (F i) = 0)
    (t : ι → maximalIdeal R) (i : κ) : (evalMap F hF t i).val = evalSeries t (F i) := rfl

@[simp] theorem evalMap_zero (F : κ → MvPowerSeries ι O) (hF : ∀ i, constantCoeff (F i) = 0) :
    evalMap F hF (0 : ι → maximalIdeal R) = 0 := by
  funext i
  apply Subtype.ext
  rw [evalMap_val, evalSeries_zero, hF, map_zero]
  rfl

@[simp] theorem evalMap_X (t : ι → maximalIdeal R) :
    evalMap (X (R := O)) constantCoeff_X t = t :=
  funext fun i => Subtype.ext (evalSeries_X (O := O) t i)

/-- Base change along a local algebra map; in particular this applies to automorphisms. -/
theorem mapDiskPoint_evalMap [CommRing S] [IsLocalRing S] [Algebra O S]
    [IsAdicComplete (maximalIdeal S) S] (f : R →ₐ[O] S) [IsLocalHom f]
    (F : κ → MvPowerSeries ι O) (hF : ∀ i, constantCoeff (F i) = 0)
    (t : ι → maximalIdeal R) :
    mapDiskPoint f (evalMap F hF t) = evalMap F hF (mapDiskPoint f t) :=
  funext fun i => Subtype.ext (DFunLike.congr_fun (comp_evalSeries f t) (F i))

variable [Finite κ] {F : κ → MvPowerSeries ι O} {G : μ → MvPowerSeries κ O}
  (hF : ∀ i, constantCoeff (F i) = 0) (hG : ∀ i, constantCoeff (G i) = 0)

theorem evalMap_comp (t : ι → maximalIdeal R) :
    evalMap G hG (evalMap F hF t) = evalMap (fun i => (G i).subst F)
      (fun i => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hF) hF (hG i)) t :=
  funext fun i => Subtype.ext (evalSeries_subst t F hF (G i)).symm

variable {V : ι → MvPowerSeries κ O} (hV : ∀ i, constantCoeff (V i) = 0)

theorem evalMap_leftInverse (h : ∀ i, (V i).subst F = X i) :
    Function.LeftInverse (evalMap (R := R) V hV) (evalMap F hF) := by
  intro t
  rw [evalMap_comp]
  funext i
  apply Subtype.ext
  rw [evalMap_val, h, evalSeries_X]

/-- An integral formal inverse gives an inverse on points, in both directions. -/
def evalEquiv (hFV : ∀ i, (F i).subst V = X i) (hVF : ∀ i, (V i).subst F = X i) :
    (ι → maximalIdeal R) ≃ (κ → maximalIdeal R) where
  toFun := evalMap F hF
  invFun := evalMap V hV
  left_inv := evalMap_leftInverse hF hV hVF
  right_inv := evalMap_leftInverse hV hF hFV
end Disk

namespace LubinCoordinates
open Disk Rigidity.Chart
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [IsLocalRing R]
  [Algebra ℤ_[p] R]

/-- The polynomial defining one factor of the normal form on integral points. -/
def evalAct (a : ℤ_[p]) (x : maximalIdeal R) : maximalIdeal R :=
  ⟨x.val ^ p + algebraMap ℤ_[p] R ((p : ℤ_[p]) * a) * x.val,
    Ideal.add_mem _ (Ideal.pow_mem_of_mem _ x.property p hp.out.pos)
      (Ideal.mul_mem_left _ _ x.property)⟩

@[simp] theorem evalAct_val (a : ℤ_[p]) (x : maximalIdeal R) :
    (evalAct a x).val = x.val ^ p + algebraMap ℤ_[p] R ((p : ℤ_[p]) * a) * x.val := rfl

@[simp] theorem evalAct_zero (a : ℤ_[p]) : evalAct a (0 : maximalIdeal R) = 0 := by
  apply Subtype.ext
  simp [zero_pow hp.out.ne_zero]

variable [IsAdicComplete (maximalIdeal R) R]

theorem evalSeries_act {ι : Type*} [Finite ι] (a : ℤ_[p]) (t : ι → maximalIdeal R)
    (u : MvPowerSeries ι ℤ_[p]) :
    evalSeries t (act a u) = (evalSeries t u) ^ p +
      algebraMap ℤ_[p] R ((p : ℤ_[p]) * a) * evalSeries t u := by
  rw [act, map_add, map_pow, map_smul, Algebra.smul_def]

theorem g_constant {ι : Type*} (a : ι → ℤ_[p]) (i : ι) : constantCoeff (g a i) = 0 :=
  act_constant _ (constantCoeff_X i)

theorem evalMap_g {ι : Type*} [Finite ι] (a : ι → ℤ_[p]) (t : ι → maximalIdeal R) (i : ι) :
    evalMap (g a) (g_constant a) t i = evalAct (a i) (t i) := by
  apply Subtype.ext
  rw [evalMap_val, g, evalSeries_act, evalSeries_X, evalAct_val]

section Scalar
variable {a : ℤ_[p]} (ha : IsUnit a)

/-- Evaluate the integral series `[c]` on the one-dimensional disk. -/
def evalScalar (c : ℤ_[p]) (x : maximalIdeal R) : maximalIdeal R :=
  ⟨evalSeries (fun _ : Unit => x) (scalar ha c),
    evalSeries_mem (fun _ : Unit => x) (scalar_spec ha c).1⟩

@[simp] theorem evalScalar_val (c : ℤ_[p]) (x : maximalIdeal R) :
    (evalScalar ha c x).val = evalSeries (fun _ : Unit => x) (scalar ha c) := rfl

@[simp] theorem evalScalar_zero_point (c : ℤ_[p]) : evalScalar ha c (0 : maximalIdeal R) = 0 := by
  apply Subtype.ext
  change evalSeries (0 : Unit → maximalIdeal R) (scalar ha c) = 0
  have h : constantCoeff (scalar ha c) = 0 := (scalar_spec ha c).1
  rw [evalSeries_zero, h, map_zero]

@[simp] theorem evalScalar_zero (x : maximalIdeal R) : evalScalar ha 0 x = 0 := by
  apply Subtype.ext
  rw [evalScalar_val, scalar_zero, map_zero]
  rfl

@[simp] theorem evalScalar_one (x : maximalIdeal R) : evalScalar ha 1 x = x := by
  apply Subtype.ext
  rw [evalScalar_val, scalar_one]
  exact evalSeries_X (O := ℤ_[p]) (fun _ : Unit => x) ()

theorem evalScalar_mul (c d : ℤ_[p]) (x : maximalIdeal R) :
    evalScalar ha (c * d) x = evalScalar ha c (evalScalar ha d x) := by
  apply Subtype.ext
  rw [evalScalar_val, scalar_mul, PowerSeries.subst_def]
  exact evalSeries_subst _ _ (fun _ => (scalar_spec ha d).1) _

theorem evalScalar_uniformizer (x : maximalIdeal R) :
    evalScalar ha ((p : ℤ_[p]) * a) x = evalAct a x := by
  apply Subtype.ext
  have h : evalSeries (O := ℤ_[p]) (fun _ : Unit => x) PowerSeries.X = x.val :=
    evalSeries_X (O := ℤ_[p]) (fun _ : Unit => x) ()
  rw [evalScalar_val, scalar_uniformizer, evalSeries_act, h, evalAct_val]

theorem evalScalar_commute (c : ℤ_[p]) :
    Function.Commute (evalScalar (R := R) ha c) (evalAct a) := by
  intro x
  rw [← evalScalar_uniformizer ha, ← evalScalar_uniformizer ha, ← evalScalar_mul,
    ← evalScalar_mul, mul_comm c]

theorem evalScalar_injective {c : ℤ_[p]} (hc : IsUnit c) :
    Function.Injective (evalScalar (R := R) ha c) := by
  obtain ⟨d, hd⟩ := hc.exists_left_inv
  have h : Function.LeftInverse (evalScalar (R := R) ha d) (evalScalar ha c) := by
    intro x
    rw [← evalScalar_mul, hd, evalScalar_one]
  exact h.injective

theorem evalScalar_pow (k : ℕ) (x : maximalIdeal R) :
    evalScalar ha (((p : ℤ_[p]) * a) ^ k) x = (evalAct a)^[k] x := by
  induction k with
  | zero => rw [pow_zero, evalScalar_one, Function.iterate_zero_apply]
  | succ k ih => rw [pow_succ', evalScalar_mul, ih, evalScalar_uniformizer,
      Function.iterate_succ_apply']

/-- The unit multiplying `p` does not affect the divisibility test at any level. -/
theorem evalScalar_eq_zero_of_pow_dvd {c : ℤ_[p]} {x : maximalIdeal R} {k : ℕ}
    (hx : (evalAct a)^[k] x = 0) (hc : (p : ℤ_[p]) ^ k ∣ c) : evalScalar ha c x = 0 := by
  have hd : ((p : ℤ_[p]) * a) ^ k ∣ c := by
    rw [mul_pow, ← (associated_mul_unit_right _ _ (ha.pow k)).dvd_iff_dvd_left]
    exact hc
  obtain ⟨d, rfl⟩ := hd
  rw [mul_comm _ d, evalScalar_mul, evalScalar_pow, hx, evalScalar_zero_point]

/-- On the first grid the only non-units are the scalars killing the entire grid. -/
theorem evalScalar_first_eq_zero_iff {x : maximalIdeal R} (hx : evalAct a x = 0) (c : ℤ_[p]) :
    evalScalar ha c x = 0 ↔ x = 0 ∨ (p : ℤ_[p]) ∣ c := by
  constructor
  · intro h
    refine or_iff_not_imp_right.mpr fun hc => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      notMem_maximalIdeal] at hc
    exact evalScalar_injective ha hc (h.trans (evalScalar_zero_point ha c).symm)
  · rintro (rfl | hc)
    · exact evalScalar_zero_point ha c
    · exact evalScalar_eq_zero_of_pow_dvd ha (k := 1) hx (by rwa [pow_one])

theorem evalScalar_second_eq_zero {x : maximalIdeal R} {c : ℤ_[p]}
    (hx : evalAct a (evalAct a x) = 0) (hc : (p : ℤ_[p]) ^ 2 ∣ c) : evalScalar ha c x = 0 :=
  evalScalar_eq_zero_of_pow_dvd ha (k := 2) hx hc
end Scalar

section Conjugacy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a c : ι → ℤ_[p]}
  {F H : ι → MvPowerSeries ι ℤ_[p]}

/-- The same integral pair of mutually inverse series is used over every value ring. -/
def IsLift.diskEquiv (hF : IsLift a F) (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra ℤ_[p] R] [IsAdicComplete (maximalIdeal R) R] : Equiv.Perm (ι → maximalIdeal R) :=
  let h := hF.exists_conjugacy.choose_spec.choose_spec
  evalEquiv h.1 h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

variable (hF : IsLift a F)

@[simp] theorem IsLift.diskEquiv_zero : hF.diskEquiv R 0 = 0 :=
  evalMap_zero _ hF.exists_conjugacy.choose_spec.choose_spec.1

@[simp] theorem IsLift.diskEquiv_symm_zero : (hF.diskEquiv R).symm 0 = 0 :=
  (hF.diskEquiv R).symm_apply_eq.mpr hF.diskEquiv_zero.symm

section Naturality
variable [CommRing S] [IsLocalRing S] [Algebra ℤ_[p] S] [IsAdicComplete (maximalIdeal S) S]

theorem IsLift.mapDiskPoint_diskEquiv (f : R →ₐ[ℤ_[p]] S) [IsLocalHom f]
    (t : ι → maximalIdeal R) :
    mapDiskPoint f (hF.diskEquiv R t) = hF.diskEquiv S (mapDiskPoint f t) :=
  mapDiskPoint_evalMap f _ hF.exists_conjugacy.choose_spec.choose_spec.1 t

theorem IsLift.mapDiskPoint_diskEquiv_symm (f : R →ₐ[ℤ_[p]] S) [IsLocalHom f]
    (t : ι → maximalIdeal R) :
    mapDiskPoint f ((hF.diskEquiv R).symm t) = (hF.diskEquiv S).symm (mapDiskPoint f t) :=
  mapDiskPoint_evalMap f _ hF.exists_conjugacy.choose_spec.choose_spec.2.2.2.1 t
end Naturality

/-- One chart diagonalizes the whole pointed centralizer with diagonal differential. -/
theorem IsLift.diskEquiv_commuting (hz : ∀ i, constantCoeff (H i) = 0)
    (hj : jacobian H = Matrix.diagonal c) (he : ∀ i, (F i).subst H = (H i).subst F)
    (t : ι → maximalIdeal R) (i : ι) :
    hF.diskEquiv R (evalMap H hz t) i = evalScalar (hF.unit i) (c i) (hF.diskEquiv R t i) := by
  obtain ⟨hu, ju, eu, -⟩ := hF.exists_conjugacy.choose_spec.choose_spec
  apply Subtype.ext
  refine (evalSeries_subst t H hz (hF.exists_conjugacy.choose i)).symm.trans ?_
  rw [hF.equivariant hu ju eu hz hj he i, PowerSeries.subst_def]
  exact evalSeries_subst t _ (fun _ => hu i) _

theorem IsLift.diskEquiv_lift (t : ι → maximalIdeal R) (i : ι) :
    hF.diskEquiv R (evalMap F hF.constant t) i = evalAct (a i) (hF.diskEquiv R t i) := by
  rw [hF.diskEquiv_commuting hF.constant hF.linear (fun _ => rfl), evalScalar_uniformizer]

theorem IsLift.diskEquiv_semiconj :
    Function.Semiconj (hF.diskEquiv R) (evalMap F hF.constant)
      (evalMap (g a) (isLift_g hF.unit).constant) := by
  intro t
  funext i
  exact (hF.diskEquiv_lift t i).trans (evalMap_g a _ i).symm

theorem IsLift.diskEquiv_iterate (k : ℕ) (t : ι → maximalIdeal R) (i : ι) :
    hF.diskEquiv R ((evalMap F hF.constant)^[k] t) i =
      (evalAct (a i))^[k] (hF.diskEquiv R t i) :=
  Function.Semiconj.iterate_right (f := fun u => hF.diskEquiv R u i)
    (fun u => hF.diskEquiv_lift u i) k t

/-- The original first preimage of zero is cut out in the new coordinates by
ordinary polynomial equations in `R`. -/
theorem IsLift.evalMap_eq_zero_iff (t : ι → maximalIdeal R) :
    evalMap F hF.constant t = 0 ↔ ∀ i, (hF.diskEquiv R t i).val ^ p +
      algebraMap ℤ_[p] R ((p : ℤ_[p]) * a i) * (hF.diskEquiv R t i).val = 0 := by
  rw [← (hF.diskEquiv R).injective.eq_iff, hF.diskEquiv_zero, funext_iff]
  exact forall_congr' fun i => by rw [hF.diskEquiv_lift, Subtype.ext_iff]; rfl

variable (hz : ∀ i, constantCoeff (H i) = 0) (hj : jacobian H = Matrix.diagonal c)
  (he : ∀ i, (F i).subst H = (H i).subst F)
include hj he

theorem IsLift.commuting_first_eq_zero_iff {t : ι → maximalIdeal R}
    (ht : evalMap F hF.constant t = 0) (i : ι) :
    hF.diskEquiv R (evalMap H hz t) i = 0 ↔ hF.diskEquiv R t i = 0 ∨ (p : ℤ_[p]) ∣ c i := by
  rw [hF.diskEquiv_commuting hz hj he]
  apply evalScalar_first_eq_zero_iff
  rw [← hF.diskEquiv_lift, ht, hF.diskEquiv_zero, Pi.zero_apply]

theorem IsLift.commuting_second_eq_zero {t : ι → maximalIdeal R}
    (ht : (evalMap F hF.constant)^[2] t = 0) (i : ι) (hc : (p : ℤ_[p]) ^ 2 ∣ c i) :
    hF.diskEquiv R (evalMap H hz t) i = 0 := by
  rw [hF.diskEquiv_commuting hz hj he]
  apply evalScalar_eq_zero_of_pow_dvd _ _ hc
  rw [← hF.diskEquiv_iterate, ht, hF.diskEquiv_zero, Pi.zero_apply]
end Conjugacy
end LubinCoordinates

#print axioms Disk.evalMap_comp
#print axioms Disk.evalEquiv
#print axioms Disk.mapDiskPoint_evalMap
#print axioms LubinCoordinates.evalScalar_first_eq_zero_iff
#print axioms LubinCoordinates.evalScalar_second_eq_zero
#print axioms LubinCoordinates.IsLift.diskEquiv
#print axioms LubinCoordinates.IsLift.mapDiskPoint_diskEquiv
#print axioms LubinCoordinates.IsLift.diskEquiv_commuting
#print axioms LubinCoordinates.IsLift.diskEquiv_iterate
#print axioms LubinCoordinates.IsLift.evalMap_eq_zero_iff
#print axioms LubinCoordinates.IsLift.commuting_first_eq_zero_iff
#print axioms LubinCoordinates.IsLift.commuting_second_eq_zero
end TorsionFields.Geometry
