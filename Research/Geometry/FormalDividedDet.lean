import Research.Geometry.DividedDetCoordinates
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.NumberTheory.Padics.RingHoms

/-! The full Jacobian of a formal Frobenius lift has determinant of exact
`p`-content `p ^ d`. The special fibre argument groups *all* terms of each
power series by the residue class of its exponent vector. -/
noncomputable section
namespace TorsionFields.Geometry.FormalDividedDet
open MvPowerSeries DividedDet

variable {ι : Type*} {p : ℕ} [hp : Fact p.Prime]

private lemma coeff_euler {R : Type*} [CommRing R] (i : ι) (m : ι →₀ ℕ)
    (f : MvPowerSeries ι R) : coeff m (X i * pderiv i f) = m i * coeff m f := by
  by_cases h : m i = 0
  · rw [h, Nat.cast_zero, zero_mul]
    exact X_dvd_iff.mp (dvd_mul_right _ _) m h
  obtain ⟨n, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ m by simpa [Nat.one_le_iff_ne_zero] using h)
  rw [mul_comm (X i), X_def, coeff_add_mul_monomial, mul_one, coeff_pderiv, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, mul_comm]

/-- The simultaneous Euler weights of a formal series are finite in characteristic `p`.
The weight pieces need not be polynomials. -/
private lemma weightSum [Fintype ι] {L : Type*} [Field L] [Algebra (ZMod p) L]
    [Algebra (MvPowerSeries ι (ZMod p)) L] [IsScalarTower (ZMod p) (MvPowerSeries ι (ZMod p)) L]
    (d : ι → Derivation (ZMod p) L L)
    (hd : ∀ j f, d j (algebraMap (MvPowerSeries ι (ZMod p)) L f) =
      algebraMap (MvPowerSeries ι (ZMod p)) L (pderiv j f)) (f : MvPowerSeries ι (ZMod p)) :
    WeightSum (fun j => algebraMap (MvPowerSeries ι (ZMod p)) L (X j) • d j)
      (algebraMap (MvPowerSeries ι (ZMod p)) L f) := by
  classical
  let q := algebraMap (MvPowerSeries ι (ZMod p)) L
  let w (m : ι →₀ ℕ) (j : ι) := (m j : ZMod p)
  let u (a : ι → ZMod p) : MvPowerSeries ι (ZMod p) :=
    fun m => if a = w m then coeff m f else 0
  have hu (a : ι → ZMod p) (m : ι →₀ ℕ) : coeff m (u a) = if a = w m then coeff m f else 0 := rfl
  have he (a : ι → ZMod p) (j : ι) : X j * pderiv j (u a) = C (a j) * u a := by
    ext m
    rw [coeff_euler, coeff_C_mul, hu]
    split
    · subst a; rfl
    · rw [mul_zero, mul_zero]
  have hs : ∑ a, u a = f := by
    ext m
    simp only [map_sum, hu, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let e := (Fintype.equivFin (ι → ZMod p)).symm
  refine ⟨Fin (Fintype.card (ι → ZMod p)), inferInstance, fun k => q (u (e k)), e, ?_, ?_⟩
  · intro k j
    dsimp only [q]
    rw [Derivation.smul_apply, smul_eq_mul, hd, ← map_mul, he, map_mul,
      IsScalarTower.algebraMap_apply (ZMod p) (MvPowerSeries ι (ZMod p)) L]
    rfl
  · rw [← map_sum, e.sum_comp u, hs]

variable [Fintype ι] [DecidableEq ι]

/-- No slope or separability hypothesis: the correction series are arbitrary. -/
theorem det_ne_zero (g : ι → MvPowerSeries ι (ZMod p)) :
    (Matrix.diagonal (fun i => (X i : MvPowerSeries ι (ZMod p)) ^ (p - 1)) +
      Matrix.of fun i j => pderiv j (g i)).det ≠ 0 := by
  let A := MvPowerSeries ι (ZMod p)
  let L := FractionRing A
  let q := algebraMap A L
  have : CharP L p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap (ZMod p) L),
      ZMod.natCast_self, map_zero]
  choose d hd using fun j : ι => exists_derivation_of_formallyEtale L (pderiv (R := ZMod p) j)
  have hx (i : ι) : q (X i) ≠ 0 :=
    (map_ne_zero_iff q (IsFractionRing.injective A L)).mpr
      (nonZeroDivisors.ne_zero X_mem_nonzeroDivisors)
  have hn := det_ne_zero_of_weightSum (fun j => q (X j) • d j) (fun i => q (X i) ^ p)
    (fun i => q (g i)) (fun i => pow_ne_zero p (hx i))
    (fun i j => derivation_pow_char p _ (q (X i))) (fun i => weightSum d hd (g i))
  rw [← prod_mul_divided_det p (fun i => q (X i))] at hn
  apply (map_ne_zero_iff q (IsFractionRing.injective A L)).mp
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply ne_of_eq_of_ne _ (right_ne_zero_of_mul hn)
  congr 1
  ext i j
  dsimp only [q]
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply,
    map_add, hd]
  by_cases h : i = j <;> simp [h, A]

omit [Fintype ι] [DecidableEq ι] in
/-- Reduction commutes with the formal partial derivatives, coefficient by coefficient. -/
lemma map_pderiv {R S : Type*} [CommRing R] [CommRing S] (r : R →+* S)
    (j : ι) (f : MvPowerSeries ι R) : (pderiv j f).map r = pderiv j (f.map r) := by
  ext m
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

variable {F : ι → MvPowerSeries ι ℤ_[p]}

omit [Fintype ι] [DecidableEq ι] in
lemma exists_correction (hF : ∀ i, (F i).map PadicInt.toZMod = X i ^ p) :
    ∃ g : ι → MvPowerSeries ι ℤ_[p], ∀ i, F i = X i ^ p + (p : MvPowerSeries ι ℤ_[p]) * g i := by
  have h (i : ι) (m : ι →₀ ℕ) : (p : ℤ_[p]) ∣ coeff m (F i - X i ^ p) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, map_sub, hF, map_pow, map_X, sub_self, map_zero]
  choose g hg using h
  let u : ι → MvPowerSeries ι ℤ_[p] := g
  refine ⟨u, fun i => ?_⟩
  rw [← sub_eq_iff_eq_add', ← map_natCast (C (σ := ι) (R := ℤ_[p]))]
  ext m
  rw [coeff_C_mul]
  exact hg i m

/-- A full matrix quotient, whose determinant remains nonzero after reduction.
This concerns formal derivatives as series, not just their values at the origin. -/
theorem exists_divided_jacobian (hF : ∀ i, (F i).map PadicInt.toZMod = X i ^ p) :
    ∃ J : Matrix ι ι (MvPowerSeries ι ℤ_[p]),
      (Matrix.of fun i j => pderiv j (F i)) = (p : MvPowerSeries ι ℤ_[p]) • J ∧
      J.det.map PadicInt.toZMod ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_correction hF
  refine ⟨Matrix.diagonal (fun i => X i ^ (p - 1)) + Matrix.of fun i j => pderiv j (g i), ?_, ?_⟩
  · ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply,
      hg, map_add, pderiv_pow, Derivation.leibniz, Derivation.map_natCast, smul_zero,
      add_zero, smul_eq_mul, mul_add]
    by_cases h : i = j
    · subst j; rw [Matrix.diagonal_apply_eq, pderiv_X_self, mul_one]
    · rw [Matrix.diagonal_apply_ne _ h, pderiv_X_of_ne h, mul_zero, mul_zero]
  · rw [RingHom.map_det, RingHom.mapMatrix_apply]
    apply ne_of_eq_of_ne _ (det_ne_zero (fun i => (g i).map PadicInt.toZMod))
    congr 1
    ext i j
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply,
      map_add, map_pderiv]
    by_cases h : i = j <;> simp [h]

/-- Exact `p`-content of the full determinant of every formal lift of Frobenius. -/
theorem exists_divided_det (hF : ∀ i, (F i).map PadicInt.toZMod = X i ^ p) :
    ∃ f : MvPowerSeries ι ℤ_[p], (Matrix.of fun i j => pderiv j (F i)).det =
      (p : MvPowerSeries ι ℤ_[p]) ^ Fintype.card ι * f ∧ f.map PadicInt.toZMod ≠ 0 := by
  obtain ⟨J, he, hn⟩ := exists_divided_jacobian hF
  exact ⟨J.det, by rw [he, Matrix.det_smul], hn⟩

#print axioms det_ne_zero
#print axioms map_pderiv
#print axioms exists_correction
#print axioms exists_divided_jacobian
#print axioms exists_divided_det
end TorsionFields.Geometry.FormalDividedDet
