import Research.Geometry.SmoothCompletion
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! Taylor jets of a pointed formally étale chart over a field. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing MvPowerSeries

noncomputable section

variable {ι k : Type*} [Field k]

/-- Coefficient extraction on the polynomial jet algebra of order `< n`. -/
def polynomialJetCoeff {n : ℕ} (d : ι →₀ ℕ) (hd : d.degree < n) :
    (MvPolynomial ι k ⧸ MvPolynomial.idealOfVars ι k ^ n) →ₗ[k] k :=
  ((MvPolynomial.idealOfVars ι k ^ n).restrictScalars k).liftQ (MvPolynomial.lcoeff k d)
    (fun p hp => (MvPolynomial.mem_pow_idealOfVars_iff' n p).mp hp d hd)

@[simp] theorem polynomialJetCoeff_mk {n : ℕ} (d : ι →₀ ℕ) (hd : d.degree < n)
    (p : MvPolynomial ι k) :
    polynomialJetCoeff d hd (Ideal.Quotient.mk _ p) = p.coeff d := rfl

variable [Finite ι] {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [Algebra k A] [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
  [Algebra.FormallyEtale (MvPolynomial ι k) A]
  (hr : Function.Surjective (algebraMap k (ResidueField A)))
  (hx : ∀ i, algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) ∈ maximalIdeal A)

local notation "Â" => AdicCompletion (maximalIdeal A) A
local notation "j" => algebraMap A Â

private def jetTaylor (n : ℕ) : A →ₐ[k] MvPolynomial ι k ⧸ MvPolynomial.idealOfVars ι k ^ n :=
  ((truncTotalAlgHom ι k n).restrictScalars k).comp
    ((smoothCompletionEquiv hr hx).toAlgHom.comp (IsScalarTower.toAlgHom k A Â))

private theorem jetTaylor_polynomial (n : ℕ) (p : MvPolynomial ι k) :
    jetTaylor hr hx n (algebraMap (MvPolynomial ι k) A p) = Ideal.Quotient.mk _ p := by
  change truncTotalAlgHom ι k n (smoothCompletionEquiv hr hx (j (algebraMap _ A p))) = _
  rw [smoothCompletionEquiv, AlgEquiv.restrictScalars_apply,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, AlgHom.commutes]
  rfl

private theorem jetTaylor_surjective (n : ℕ) : Function.Surjective (jetTaylor hr hx n) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, jetTaylor_polynomial hr hx n p⟩

private theorem jetTaylor_ker (n : ℕ) :
    maximalIdeal A ^ n = RingHom.ker (jetTaylor hr hx n) := by
  let e := smoothCompletionEquiv hr hx
  have hm : maximalIdeal (MvPowerSeries ι k) = Ideal.span (Set.range X) := by
    rw [series_maximalIdeal_eq, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq]
  ext a
  rw [RingHom.mem_ker]
  change _ ↔ truncTotalAlgHom ι k n (e (j a)) = 0
  rw [← mem_span_X_pow_iff, ← hm, ← map_maximalIdeal_of_surjective e.toAlgHom.toRingHom
    e.surjective, ← Ideal.map_pow]
  change _ ↔ e.toAlgHom.toRingHom (j a) ∈ _
  rw [← Ideal.mem_comap, Ideal.comap_map_of_bijective e.toAlgHom.toRingHom e.bijective,
    AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
    ← Submodule.restrictScalars_mem A _ (j a), ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    LinearMap.mem_ker, AdicCompletion.eval_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.of_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mul_top, Algebra.algebraMap_self, RingHom.id_apply]

/-- The order `< n` jet algebra is the polynomial algebra cut off at total degree `n`. -/
def smoothJetEquiv (n : ℕ) : (A ⧸ maximalIdeal A ^ n) ≃ₐ[k]
    MvPolynomial ι k ⧸ MvPolynomial.idealOfVars ι k ^ n :=
  (Ideal.quotientEquivAlgOfEq k (jetTaylor_ker hr hx n)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (jetTaylor_surjective hr hx n))

theorem smoothJetEquiv_mk (n : ℕ) (a : A) :
    smoothJetEquiv hr hx n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (truncTotal n (smoothCompletionEquiv hr hx (j a))) := by
  rw [smoothJetEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  rfl

@[simp] theorem smoothJetEquiv_polynomial (n : ℕ) (p : MvPolynomial ι k) :
    smoothJetEquiv hr hx n (Ideal.Quotient.mk _ (algebraMap (MvPolynomial ι k) A p)) =
      Ideal.Quotient.mk _ p := by
  rw [smoothJetEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact jetTaylor_polynomial hr hx n p

/-- The `i`th partial derivative at the origin, defined directly on the first jet. -/
def smoothJetPartial (i : ι) : (A ⧸ maximalIdeal A ^ 2) →ₗ[k] k :=
  (polynomialJetCoeff (Finsupp.single i 1) (n := 2) (by simp)).comp
    (smoothJetEquiv hr hx 2).toLinearMap

theorem smoothJetPartial_mk (i : ι) (a : A) :
    smoothJetPartial hr hx i (Ideal.Quotient.mk _ a) =
      constantCoeff (pderiv i (smoothCompletionEquiv hr hx (j a))) := by
  rw [smoothJetPartial, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    smoothJetEquiv_mk, polynomialJetCoeff_mk, coeff_truncTotal _ (by simp),
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp

@[simp] theorem smoothJetPartial_X [DecidableEq ι] (i t : ι) :
    smoothJetPartial hr hx i (Ideal.Quotient.mk _ (algebraMap (MvPolynomial ι k) A
      (MvPolynomial.X t))) = if i = t then 1 else 0 := by
  rw [smoothJetPartial_mk, smoothCompletionEquiv_X, ← coeff_zero_eq_constantCoeff_apply,
    coeff_pderiv]
  simp only [zero_add, coeff_index_single_X, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
    mul_one]

#print axioms smoothJetEquiv
#print axioms smoothJetEquiv_polynomial
#print axioms smoothJetPartial_mk
#print axioms smoothJetPartial_X
end
end TorsionFields.Geometry.Disk
