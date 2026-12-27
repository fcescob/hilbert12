import Research.Geometry.OpenDisk
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing

/-! The semilinear Frobenius has an invertible divided differential at the origin.
After a full period the horizontal section is an étale point of the return map. -/
namespace TorsionFields.Geometry.OpenDisk

open IsLocalRing MvPowerSeries Rigidity.Chart Rigidity.InverseSpectrum PrimeSpectrum
open scoped Classical

variable {O : Type} [CommRing O] [IsDomain O] {J : Type} [Fintype J]

lemma origin_eq_span : (origin O J).asIdeal = Ideal.span (Set.range X) := by
  refine le_antisymm (fun _ hx => Disk.mem_span_X_of_constantCoeff_zero hx) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact constantCoeff_X i

lemma mem_origin_pow_iff (t : R O J) (n : ℕ) :
    t ∈ (origin O J).asIdeal ^ n ↔ ∀ d : J →₀ ℕ, d.degree < n → coeff d t = 0 := by
  rw [origin_eq_span, Disk.mem_span_X_pow_iff, truncTotalAlgHom_apply,
    Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall_congr' fun d => forall_congr' fun hd => by rw [coeff_truncTotal _ hd]

lemma sub_linear_mem_sq {G : J → R O J} (hG : ∀ i, constantCoeff (G i) = 0) (i : J) :
    G i - linearSubst (jacobian G) i ∈ (origin O J).asIdeal ^ 2 := by
  apply (mem_origin_pow_iff _ _).mpr
  intro d hd
  rw [map_sub, sub_eq_zero]
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with hz | ho
  · rw [(Finsupp.degree_eq_zero_iff d).mp hz, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hG, constantCoeff_linearSubst]
  · rw [← homogeneousComponent_one, coeff_homogeneousComponent, ite_eq_left ho]

/-- The coefficient twist acts on the left matrix in a composition. -/
lemma jacobian_semilinear (φ : R O J →+* R O J) (σ : O →+* O)
    (hs : ∀ r, φ (C r) = C (σ r)) (hc : ∀ t, constantCoeff (φ t) = σ (constantCoeff t))
    {G : J → R O J} (hG : ∀ i, constantCoeff (G i) = 0) :
    jacobian (fun i => φ (G i)) = (jacobian G).map σ * jacobian (fun i => φ (X i)) := by
  have hφ : (origin O J).asIdeal.map φ ≤ (origin O J).asIdeal := by
    refine Ideal.map_le_iff_le_comap.mpr fun t ht => ?_
    change constantCoeff (φ t) = 0
    rw [hc, show constantCoeff t = 0 from ht, map_zero]
  ext i j
  have h := Ideal.mem_map_of_mem φ (sub_linear_mem_sq hG i)
  rw [Ideal.map_pow, map_sub] at h
  have h' := (mem_origin_pow_iff _ _).mp (Ideal.pow_right_mono hφ 2 h)
    (Finsupp.single j 1) (by simp)
  rw [map_sub, sub_eq_zero] at h'
  simpa only [linearSubst, smul_eq_C_mul, map_sum, map_mul, hs, coeff_C_mul,
    jacobian_apply, Matrix.mul_apply, Matrix.map_apply] using h'

variable {p : ℕ} [Fact p.Prime] [IsDiscreteValuationRing O] [CharZero O] (D : OpenDisk p O J)

lemma jacobian_pow (n : ℕ) : ∃ B : Matrix J J O, IsUnit B ∧
    jacobian (fun i => (D.φ ^ n) (X i)) = (p : O) ^ n • B := by
  induction n with
  | zero =>
    refine ⟨1, isUnit_one, ?_⟩
    rw [pow_zero, pow_zero, one_smul]
    exact jacobian_X
  | succ n ih =>
    obtain ⟨B, hB, he⟩ := ih
    refine ⟨B.map D.σ.toRingHom * D.A,
      (hB.map D.σ.toRingHom.mapMatrix).mul D.ordinary, ?_⟩
    have hz (i : J) : constantCoeff ((D.φ ^ n) (X i)) = 0 := by
      rw [D.center_pow, constantCoeff_X, map_zero]
    rw [pow_succ', RingHom.mul_def]
    change jacobian (fun i => D.φ ((D.φ ^ n) (X i))) = _
    rw [jacobian_semilinear D.φ D.σ.toRingHom D.scalar D.center hz, he, D.linear,
      Matrix.map_smul _ _ (by intro a; simp [smul_eq_mul]), ← Nat.cast_smul_eq_nsmul O,
      Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, pow_succ]

lemma f_jacobian : ∃ B : Matrix J J O, IsUnit B ∧
    jacobian (fun i => D.f (X i)) = (p : O) ^ D.a • B := D.jacobian_pow D.a

/-- A linear combination of the pulled-back coordinates is a scalar times any
prescribed parameter, up to terms of order two. -/
lemma f_linear_lift (i : J) : ∃ t ∈ (origin O J).asIdeal,
    D.f t - C ((p : O) ^ D.a) * X i ∈ (origin O J).asIdeal ^ 2 := by
  obtain ⟨B, ⟨U, rfl⟩, hB⟩ := D.f_jacobian
  let G := linearSubst (↑U⁻¹ : Matrix J J O)
  have he : jacobian (fun j => D.f (G j)) = (p : O) ^ D.a • (1 : Matrix J J O) := by
    rw [jacobian_semilinear D.f (RingHom.id O) D.f_scalar D.f_center
      (constantCoeff_linearSubst _), jacobian_linearSubst, hB]
    change (↑U⁻¹ : Matrix J J O) * _ = _
    rw [Matrix.mul_smul, Units.inv_mul]
  have hz (j : J) : constantCoeff (D.f (G j)) = 0 := by
    rw [D.f_center, constantCoeff_linearSubst]
  refine ⟨G i, constantCoeff_linearSubst _ _, ?_⟩
  have h := sub_linear_mem_sq hz i
  rw [he] at h
  simpa [linearSubst, Matrix.one_apply, smul_eq_C_mul] using h

private theorem etale_of_map_eq {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    (f : A →+* B) (hf : f.Finite) (hflat : f.Flat) (q : PrimeSpectrum B)
    (hc : CharZero (q.asIdeal.comap f).ResidueField)
    (he : (q.asIdeal.comap f).map ((algebraMap B (Localization.AtPrime q.asIdeal)).comp f) =
      maximalIdeal _) : EtaleAt f q := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have : Module.Flat A B := hflat
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let P := q.asIdeal.comap f
  have : q.asIdeal.LiesOver P := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver P q.asIdeal
  have : Algebra.IsUnramifiedAt A q.asIdeal :=
    (Algebra.isUnramifiedAt_iff_map_eq A P q.asIdeal).mpr ⟨inferInstance, he⟩
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q.asIdeal

/-- The horizontal section lies in the étale locus. The factor `p ^ a` becomes
a unit at its generic point, so Nakayama gives the maximal-ideal criterion. -/
theorem f_etaleAt (hf : D.f.Finite) (hflat : D.f.Flat) : EtaleAt D.f (origin O J) := by
  let P := (origin O J).asIdeal
  let L := Localization.AtPrime P
  let j := algebraMap (R O J) L
  have hP : P.comap D.f = P := congrArg PrimeSpectrum.asIdeal D.f_origin
  apply etale_of_map_eq D.f hf hflat
  · change CharZero (P.comap D.f).ResidueField
    constructor
    intro m n hmn
    have h : (m : R O J) - n ∈ P.comap D.f := by
      rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_natCast, map_natCast, hmn, sub_self]
    rw [hP] at h
    change constantCoeff ((m : R O J) - (n : R O J)) = 0 at h
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at h
    exact Nat.cast_injective (R := O) h
  · change (P.comap D.f).map (j.comp D.f) = maximalIdeal L
    rw [← Ideal.map_map]
    have hj : P.map j = maximalIdeal L := Localization.AtPrime.map_eq_maximalIdeal
    refine le_antisymm ((Ideal.map_mono Ideal.map_comap_le).trans hj.le) ?_
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥)
    rw [Ideal.smul_eq_mul, ← pow_two, ← hj, ← Ideal.map_pow, ← Ideal.map_sup,
      Ideal.map_le_iff_le_comap]
    have hu : IsUnit (j (C ((p : O) ^ D.a))) := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff L P _).mpr
      rw [Ideal.mem_primeCompl_iff]
      change constantCoeff (C ((p : O) ^ D.a) : R O J) ≠ 0
      rw [constantCoeff_C]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    apply le_trans (show P ≤ Ideal.span (Set.range X) from origin_eq_span.le)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
    apply Ideal.mem_map_of_mem
    obtain ⟨t, ht, he⟩ := D.f_linear_lift i
    rw [hP]
    exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem D.f ht))).mp
      (Ideal.mem_sup_right he)

#print axioms jacobian_semilinear
#print axioms f_jacobian
#print axioms f_linear_lift
#print axioms f_etaleAt

end TorsionFields.Geometry.OpenDisk
