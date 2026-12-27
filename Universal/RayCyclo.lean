import Universal.Artin
import Universal.Joint
import Universal.GroundExtension
import DivisionPoints.RayGroup.Density
import DivisionFrobenius.Effective.Generators

/-! Cyclotomic coordinates of signed ray classes at arbitrary nonzero levels. -/
noncomputable section
namespace TorsionFields.Ground
open Hilbert12 NumberField DivisionPoints.RayGroup
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {m : Modulus K}

private lemma norm_cast_eq_of_sub_mem {x y : 𝓞 K} (h : x - y ∈ Ideal.span {(n : 𝓞 K)}) :
    (Algebra.norm ℤ x : ZMod n) = Algebra.norm ℤ y := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h
  have hx : x = y + z * n := by rw [hz]; ring
  let b := RingOfIntegers.basis K
  let φ := (Int.castRingHom (ZMod n)).mapMatrix (m := Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  have hn : φ (Algebra.leftMulMatrix b (n : 𝓞 K)) = 0 := by
    rw [map_natCast, map_natCast]
    ext i j
    rw [Matrix.natCast_apply]
    simp
  have hmat : φ (Algebra.leftMulMatrix b x) = φ (Algebra.leftMulMatrix b y) := by
    rw [hx, map_add, map_mul, map_add, map_mul, hn, mul_zero, add_zero]
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b,
    ← eq_intCast (Int.castRingHom (ZMod n)), ← eq_intCast (Int.castRingHom (ZMod n)),
    RingHom.map_det, RingHom.map_det]
  exact congrArg Matrix.det hmat

/-- The sign conditions give a positive norm, and an inverse for the denominator
modulo the finite part gives an inverse for its norm even at composite levels. -/
private lemma norm_eq_one_of_idealClass_eq_one (hreal : m.realPlaces = Finset.univ)
    (hfinite : m.finite ≤ Ideal.span {(n : 𝓞 K)}) (a : PrimeTo m) (ha : idealClass m a = 1) :
    (a.val.absNorm : ZMod n) = 1 := by
  rw [← map_one (idealClass m), idealClass_eq_iff] at ha
  obtain ⟨α, ⟨⟨x, y, hx, hy, he, hu, hm⟩, hs⟩, hI⟩ := ha
  rw [coe_one_primeTo, mul_one] at hI
  have hx' := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hy' := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have hα : α ≠ 0 := by rw [he]; exact div_ne_zero hx' hy'
  have hn := norm_pos_of_pos_at_real_embeddings hα
    (fun v => hs v (by rw [hreal]; exact Finset.mem_univ _))
  have hN := congrArg FractionalIdeal.absNorm hI
  rw [FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton,
    abs_of_pos hn] at hN
  have hint : (a.val.absNorm : ℤ) * Algebra.norm ℤ y = Algebra.norm ℤ x := by
    have e : (a.val.absNorm : ℚ) * (Algebra.norm ℤ y : ℚ) = (Algebra.norm ℤ x : ℚ) := by
      rw [hN, Algebra.coe_norm_int, Algebra.coe_norm_int, ← map_mul]
      congr 1
      rw [he]
      exact div_mul_cancel₀ _ hy'
    exact_mod_cast e
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hw
  have hny : IsUnit (Algebra.norm ℤ y : ZMod n) := by
    have h := norm_cast_eq_of_sub_mem (hfinite hw)
    rw [map_mul, map_one, Int.cast_mul, Int.cast_one] at h
    exact IsUnit.of_mul_eq_one _ h
  apply hny.mul_right_cancel
  rw [one_mul, ← Int.cast_natCast (R := ZMod n), ← Int.cast_mul, hint]
  exact norm_cast_eq_of_sub_mem (hfinite hm)

variable [Algebra K ℂ] [NeZero n]

private lemma artin_fixes_root (hreal : m.realPlaces = Finset.univ)
    (hfinite : m.finite ≤ Ideal.span {(n : 𝓞 K)}) {r : Modulus K} (hd : m.Divides r)
    (a : PrimeTo r) (ha : rayClassMap hd (idealClass r a) = 1)
    (z : ray r) (hz : z ^ n = 1) : (cft K).artin r a z = z := by
  rw [rayClassMap_idealClass] at ha
  have hn : (a.val.absNorm : ZMod n) = 1 :=
    norm_eq_one_of_idealClass_eq_one hreal hfinite (primeToMap hd a) ha
  have hc : a.val.absNorm.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime, hn]
    exact isUnit_one
  have hm : a.val.absNorm ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, hn]
  rw [RationalProofParts.artin_pow_on_root_of_coprime_norm (cft K) r a n z hz hc,
    pow_eq_pow_of_modEq hm hz, pow_one]

/-- A signed ray field with finite part divisible by `(n)` contains the
principal `n`th root of unity. -/
theorem principal_mem_ray (hreal : m.realPlaces = Finset.univ)
    (hfinite : m.finite ≤ Ideal.span {(n : 𝓞 K)}) : principal n ∈ ray m := by
  let E := IntermediateField.adjoin K ({principal n} : Set ℂ)
  have hz := principal_primitive n
  have hi : IsIntegral K (principal n) := (hz.isIntegral (NeZero.pos n)).tower_top
  let : IsCyclotomicExtension {n} K E := by
    change IsCyclotomicExtension {n} K E.toSubalgebra
    rw [show E = IntermediateField.adjoin K ({principal n} : Set ℂ) from rfl,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension K
  let : FiniteDimensional K E := IsCyclotomicExtension.finiteDimensional {n} K E
  let : IsAbelianGalois K E := IsCyclotomicExtension.isAbelianGalois {n} K E
  obtain ⟨s, hs⟩ := Ray.cofinal E
  let r := s.lcm m
  have hd : m.Divides r := Modulus.divides_lcm_right _ _
  have hzr : principal n ∈ ray r :=
    (cft K).rayField_mono_verified (Modulus.divides_lcm_left _ _) (hs
      (IntermediateField.mem_adjoin_simple_self K (principal n)))
  change principal n ∈ (cft K).rayField m
  rw [← (cft K).subgroupField_rayClassMap_ker hd]
  refine ⟨⟨principal n, hzr⟩, (IntermediateField.mem_fixedField_iff _ _).mpr ?_, rfl⟩
  intro σ hσ
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hσ
  obtain ⟨a, rfl⟩ := idealClass_surjective_exact r g
  exact artin_fixes_root hreal hfinite hd a hg _ (Subtype.ext hz.pow_eq_one)

/-- The cyclotomic character modulo `n` is trivial on the signed ray kernel. -/
theorem cyc_eq_one_of_classOf_eq_one (hreal : m.realPlaces = Finset.univ)
    (hfinite : m.finite ≤ Ideal.span {(n : 𝓞 K)}) {σ : Gal(ℂ/K)}
    (hσ : Ray.classOf m σ = 1) : cyc n σ.toRingEquiv = 1 := by
  have hres := Ray.artin_classOf m σ
  rw [hσ, map_one] at hres
  exact cyc_eq_one_of_fixed σ.toRingEquiv
    ((AlgEquiv.restrictNormal_eq_one_iff (ray m) σ).mp hres.symm _
      (principal_mem_ray hreal hfinite))

end TorsionFields.Ground
