import Research.Geometry.LubinCoordinates
import Research.CentralizerJet
import Mathlib.RingTheory.PowerSeries.Substitution

/-! The diagonal centralizer in integral Lubin coordinates. The one-variable
series are canonical, and composition corresponds to multiplication in `ℤ_[p]`. -/
noncomputable section
namespace TorsionFields.Geometry.LubinCoordinates
open MvPowerSeries Rigidity.Chart

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*}

private lemma linear_subst {u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u = 0)
    {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) (i : ι) :
    coeff (Finsupp.single i 1) (PowerSeries.subst x u) =
      PowerSeries.coeff 1 u * coeff (Finsupp.single i 1) x := by
  have h := Rigidity.Centralizer.linear_subst (a := fun _ : Unit => x) (f := u)
    (fun _ => hx) hu i
  rw [Fintype.sum_unique] at h
  exact h

/-- A formal unit for composition, with both inverse identities over the base ring. -/
def IsCompositionUnit (u : PowerSeries ℤ_[p]) : Prop :=
  PowerSeries.constantCoeff u = 0 ∧ ∃ v : PowerSeries ℤ_[p], PowerSeries.constantCoeff v = 0 ∧
    PowerSeries.subst v u = PowerSeries.X ∧ PowerSeries.subst u v = PowerSeries.X

lemma IsCompositionUnit.linear {u : PowerSeries ℤ_[p]} (hu : IsCompositionUnit u) :
    IsUnit (PowerSeries.coeff 1 u) := by
  obtain ⟨hz, v, hv, he, -⟩ := hu
  have h := linear_subst hz (x := v) hv ()
  rw [he] at h
  exact IsUnit.of_mul_eq_one (PowerSeries.coeff 1 v) (h.symm.trans PowerSeries.coeff_one_X)

section Scalar
variable {a : ℤ_[p]} (ha : IsUnit a)

/-- One variable, with the linear coefficient as the only parameter. -/
theorem existsUnique_scalar (ha : IsUnit a) (c : ℤ_[p]) :
    ∃! u : PowerSeries ℤ_[p], PowerSeries.constantCoeff u = 0 ∧ PowerSeries.coeff 1 u = c ∧
      act a u = PowerSeries.subst (act a PowerSeries.X) u := by
  apply (existsUnique_congr _).mpr
    ((isLift_g (a := fun _ : Unit => a) (fun _ => ha)).existsUnique_coordinate () c)
  intro u
  constructor
  · rintro ⟨hz, hl, he⟩
    refine ⟨hz, fun j => ?_, he⟩
    cases j
    exact hl
  · rintro ⟨hz, hl, he⟩
    exact ⟨hz, hl (), he⟩

/-- The integral endomorphism `[c]` of the one-dimensional factor with parameter `p a`. -/
def scalar (ha : IsUnit a) (c : ℤ_[p]) : PowerSeries ℤ_[p] :=
  (existsUnique_scalar ha c).exists.choose

theorem scalar_spec (c : ℤ_[p]) :
    PowerSeries.constantCoeff (scalar ha c) = 0 ∧ PowerSeries.coeff 1 (scalar ha c) = c ∧
      act a (scalar ha c) = PowerSeries.subst (act a PowerSeries.X) (scalar ha c) :=
  (existsUnique_scalar ha c).exists.choose_spec

private lemma subst_act_X {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) (b : ℤ_[p]) :
    PowerSeries.subst x (act b PowerSeries.X) = act b x := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hx
  rw [PowerSeries.subst_def, act_subst _ _ hs.const]
  exact congrArg (act b) (PowerSeries.subst_X hs)

/-- Commutation after arbitrary pointed substitution, not just at the variable. -/
lemma scalar_act (c : ℤ_[p]) {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) :
    PowerSeries.subst (act a x) (scalar ha c) = act a (PowerSeries.subst x (scalar ha c)) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hx
  have hφ : PowerSeries.HasSubst (act a PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (act_constant _ PowerSeries.constantCoeff_X)
  rw [← subst_act_X hx a, ← PowerSeries.subst_comp_subst_apply hφ hs, ← (scalar_spec ha c).2.2]
  exact act_subst a _ hs.const

theorem scalar_mul (c d : ℤ_[p]) :
    scalar ha (c * d) = PowerSeries.subst (scalar ha d) (scalar ha c) := by
  obtain ⟨hc, lc, -⟩ := scalar_spec ha c
  obtain ⟨hd, ld, ed⟩ := scalar_spec ha d
  apply (existsUnique_scalar ha (c * d)).unique (scalar_spec ha _) _
  refine ⟨PowerSeries.constantCoeff_subst_eq_zero hd _ hc, ?_, ?_⟩
  · exact (linear_subst hc hd ()).trans (congrArg₂ (· * ·) lc ld)
  · have hs : PowerSeries.HasSubst (act a PowerSeries.X) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (act_constant _ PowerSeries.constantCoeff_X)
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hd) hs,
      ← ed, scalar_act ha c hd]

theorem scalar_one : scalar ha 1 = PowerSeries.X := by
  apply (existsUnique_scalar ha 1).unique (scalar_spec ha _) _
  exact ⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X,
    (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (act_constant a PowerSeries.constantCoeff_X))).symm⟩

theorem scalar_zero : scalar ha 0 = 0 := by
  apply (existsUnique_scalar ha 0).unique (scalar_spec ha _) _
  refine ⟨map_zero _, map_zero _, ?_⟩
  have hs : PowerSeries.HasSubst (act a PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (act_constant _ PowerSeries.constantCoeff_X)
  rw [← PowerSeries.coe_substAlgHom hs, map_zero, act, zero_pow hp.out.ne_zero, smul_zero, zero_add]

theorem scalar_uniformizer : scalar ha ((p : ℤ_[p]) * a) = act a PowerSeries.X := by
  apply (existsUnique_scalar ha _).unique (scalar_spec ha _) _
  have hz : constantCoeff (act a PowerSeries.X) = 0 := act_constant _ PowerSeries.constantCoeff_X
  refine ⟨hz, ?_, (subst_act_X hz a).symm⟩
  have h := (isLift_g (a := fun _ : Unit => a) (fun _ => ha)).linear
  exact congrFun (congrFun h ()) ()

/-- Composition units are exactly the endomorphisms with unit derivative. -/
theorem scalar_isCompositionUnit_iff (c : ℤ_[p]) : IsCompositionUnit (scalar ha c) ↔ IsUnit c := by
  constructor
  · intro h
    simpa only [(scalar_spec ha c).2.1] using h.linear
  · intro hc
    refine ⟨(scalar_spec ha c).1, scalar ha hc.unit⁻¹.val, (scalar_spec ha _).1, ?_, ?_⟩
    · rw [← scalar_mul, show c * hc.unit⁻¹.val = 1 from hc.unit.mul_inv, scalar_one]
    · rw [← scalar_mul, show hc.unit⁻¹.val * c = 1 from hc.unit.inv_mul, scalar_one]

lemma act_iterate_constant (a : ℤ_[p]) (k : ℕ) {x : MvPowerSeries ι ℤ_[p]}
    (hx : constantCoeff x = 0) : constantCoeff ((act a)^[k] x) = 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact act_constant _ ih

/-- A power of the chosen uniformizer acts by the corresponding iterate. -/
theorem scalar_pow_apply (k : ℕ) {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) :
    PowerSeries.subst x (scalar ha (((p : ℤ_[p]) * a) ^ k)) = (act a)^[k] x := by
  induction k with
  | zero => rw [pow_zero, scalar_one, PowerSeries.subst_X
      (PowerSeries.HasSubst.of_constantCoeff_zero hx), Function.iterate_zero_apply]
  | succ k ih =>
    rw [pow_succ', scalar_mul, scalar_uniformizer,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero
        (scalar_spec ha _).1) (PowerSeries.HasSubst.of_constantCoeff_zero hx),
      ih, subst_act_X (act_iterate_constant a k hx), Function.iterate_succ_apply']

/-- The two orders of the factorization agree as integral formal series. -/
theorem scalar_factor (k : ℕ) (d : ℤ_[p]) {x : MvPowerSeries ι ℤ_[p]} (hx : constantCoeff x = 0) :
    PowerSeries.subst x (scalar ha (((p : ℤ_[p]) * a) ^ k * d)) =
      PowerSeries.subst ((act a)^[k] x) (scalar ha d) ∧
    PowerSeries.subst x (scalar ha (((p : ℤ_[p]) * a) ^ k * d)) =
      (act a)^[k] (PowerSeries.subst x (scalar ha d)) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hx
  constructor
  · rw [mul_comm _ d, scalar_mul, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (scalar_spec ha _).1) hs, scalar_pow_apply ha k hx]
  · rw [scalar_mul, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (scalar_spec ha _).1) hs,
      scalar_pow_apply ha k (PowerSeries.constantCoeff_subst_eq_zero hx _ (scalar_spec ha d).1)]

private lemma exact_dvd_iff (ha : IsUnit a) (k : ℕ) (d : ℤ_[p]) :
    (¬ ((p : ℤ_[p]) * a) ^ (k + 1) ∣ ((p : ℤ_[p]) * a) ^ k * d) ↔ IsUnit d := by
  have h := associated_mul_unit_right (p : ℤ_[p]) a ha
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (mul_ne_zero PadicInt.prime_p.ne_zero
    ha.ne_zero)), ← h.dvd_iff_dvd_left, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal]

end Scalar

variable [Fintype ι] [DecidableEq ι] {a c : ι → ℤ_[p]} {F U H : ι → MvPowerSeries ι ℤ_[p]}

/-- A single strict chart simultaneously separates every commuting endomorphism
whose differential is diagonal, without passing to logarithms or inverting `p`. -/
theorem IsLift.equivariant (hF : IsLift a F) (hu : ∀ i, constantCoeff (U i) = 0)
    (ju : jacobian U = 1) (eu : ∀ i, (g a i).subst U = (U i).subst F)
    (hz : ∀ i, constantCoeff (H i) = 0) (hj : jacobian H = Matrix.diagonal c)
    (he : ∀ i, (F i).subst H = (H i).subst F) (i : ι) :
    (U i).subst H = PowerSeries.subst (U i) (scalar (hF.unit i) (c i)) := by
  have us := hasSubst_of_constantCoeff_zero hu
  have hs := hasSubst_of_constantCoeff_zero hz
  have fs := hasSubst_of_constantCoeff_zero hF.constant
  have e : act (a i) (U i) = (U i).subst F := (g_subst a us i).symm.trans (eu i)
  apply (hF.existsUnique_coordinate i (c i)).unique
  · refine ⟨constantCoeff_subst_eq_zero hs hz (hu i), fun j => ?_, ?_⟩
    · change jacobian (fun l => (U l).subst H) i j = _
      rw [jacobian_subst hu hz, ju, hj, one_mul, Matrix.diagonal_apply]
    · rw [← act_subst _ _ hs, e, subst_comp_subst_apply fs hs, funext he,
        subst_comp_subst_apply hs fs]
  · obtain ⟨hc, lc, -⟩ := scalar_spec (hF.unit i) (c i)
    refine ⟨PowerSeries.constantCoeff_subst_eq_zero (hu i) _ hc, fun j => ?_, ?_⟩
    · rw [linear_subst hc (hu i), lc, ← jacobian_apply, ju, Matrix.one_apply]
      split <;> simp
    · rw [← scalar_act _ _ (hu i), e, PowerSeries.subst_def, PowerSeries.subst_def,
        subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero (hu i)).const fs]

variable (ha : ∀ i, IsUnit (a i)) (hz : ∀ i, constantCoeff (H i) = 0)
  (hj : jacobian H = Matrix.diagonal c) (he : ∀ i, (g a i).subst H = (H i).subst (g a))
include ha hz hj he

/-- There are no mixed terms in the diagonal centralizer, even for repeated parameters. -/
theorem centralizer_coordinate (i : ι) :
    H i = PowerSeries.subst (X i) (scalar (ha i) (c i)) := by
  have h := (isLift_g ha).equivariant (U := X) constantCoeff_X jacobian_X (by
    intro j; rw [subst_self, id_eq, subst_X (hasSubst_of_constantCoeff_zero (isLift_g ha).constant)])
    hz hj he i
  rwa [subst_X (hasSubst_of_constantCoeff_zero hz)] at h

theorem centralizer_zero (i : ι) (hc : c i = 0) : H i = 0 := by
  rw [centralizer_coordinate ha hz hj he i, hc, scalar_zero,
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X i), map_zero]

/-- Each divisible derivative gives both factorizations. The remaining factor is
invertible for composition precisely when the next power does not divide. -/
theorem centralizer_factor (i : ι) (k : ℕ) (hk : ((p : ℤ_[p]) * a i) ^ k ∣ c i) :
    ∃ d : ℤ_[p], c i = ((p : ℤ_[p]) * a i) ^ k * d ∧
      H i = PowerSeries.subst ((act (a i))^[k] (X i)) (scalar (ha i) d) ∧
      H i = (act (a i))^[k] (PowerSeries.subst (X i) (scalar (ha i) d)) ∧
      (IsCompositionUnit (scalar (ha i) d) ↔ ¬ ((p : ℤ_[p]) * a i) ^ (k + 1) ∣ c i) := by
  obtain ⟨d, hd⟩ := hk
  refine ⟨d, hd, ?_⟩
  rw [centralizer_coordinate ha hz hj he i, hd, scalar_isCompositionUnit_iff,
    exact_dvd_iff (ha i)]
  obtain ⟨hl, hr⟩ := scalar_factor (ha i) k d (constantCoeff_X i)
  exact ⟨hl, hr, Iff.rfl⟩

omit hz he [Fintype ι] in
/-- Conversely even a factorization by an arbitrary pointed one-variable series forces
this divisibility. A composition unit forces exact divisibility. -/
theorem centralizer_factor_converse (i : ι) (k : ℕ) {u : PowerSeries ℤ_[p]}
    (hu : PowerSeries.constantCoeff u = 0)
    (hf : H i = PowerSeries.subst ((act (a i))^[k] (X i)) u) :
    c i = ((p : ℤ_[p]) * a i) ^ k * PowerSeries.coeff 1 u ∧
      (IsCompositionUnit u → ¬ ((p : ℤ_[p]) * a i) ^ (k + 1) ∣ c i) := by
  have h : c i = ((p : ℤ_[p]) * a i) ^ k * PowerSeries.coeff 1 u := by
    rw [← Matrix.diagonal_apply_eq c i, ← hj, jacobian_apply, hf,
      linear_subst hu (act_iterate_constant _ _ (constantCoeff_X i)),
      ← scalar_pow_apply (ha i) k (constantCoeff_X i),
      linear_subst (scalar_spec (ha i) _).1 (constantCoeff_X i), (scalar_spec (ha i) _).2.1,
      coeff_index_single_X, ite_eq_left rfl, mul_one, mul_comm]
  refine ⟨h, fun hunit => ?_⟩
  rw [h, exact_dvd_iff (ha i)]
  exact hunit.linear

/-- Every nonzero diagonal entry gives an iterate followed by a two-sided integral
composition unit. The zero entry is treated separately by `centralizer_zero`. -/
theorem centralizer_nonzero (i : ι) (hc : c i ≠ 0) :
    ∃ (k : ℕ) (u : PowerSeries ℤ_[p]), IsCompositionUnit u ∧
      H i = PowerSeries.subst ((act (a i))^[k] (X i)) u ∧
      H i = (act (a i))^[k] (PowerSeries.subst (X i) u) := by
  have hirr := (associated_mul_unit_right (p : ℤ_[p]) (a i) (ha i)).irreducible
    PadicInt.irreducible_p
  obtain ⟨k, d, hd⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hirr
  refine ⟨k, scalar (ha i) d.val, (scalar_isCompositionUnit_iff _ _).mpr d.isUnit, ?_⟩
  rw [centralizer_coordinate ha hz hj he i, hd, mul_comm d.val]
  exact scalar_factor (ha i) k d.val (constantCoeff_X i)

#print axioms existsUnique_scalar
#print axioms scalar_mul
#print axioms scalar_zero
#print axioms scalar_uniformizer
#print axioms scalar_isCompositionUnit_iff
#print axioms scalar_factor
#print axioms IsLift.equivariant
#print axioms centralizer_coordinate
#print axioms centralizer_zero
#print axioms centralizer_factor
#print axioms centralizer_factor_converse
#print axioms centralizer_nonzero
end TorsionFields.Geometry.LubinCoordinates
