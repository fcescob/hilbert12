import Universal.ThreeRay
import Universal.CubicFrobenius

/-! Read the cubic Artin quotient in the two coordinates of the ray group. -/
noncomputable section
namespace TorsionFields.Five
open Hilbert12 NumberField
open scoped TorsionFields.Ray

theorem card_rayClass : Nat.card (RayClass conductor) = (p - 1) * 3 := by
  rw [Nat.card_congr rayEquiv.toEquiv, Nat.card_prod, omega3_primitive.card_rootsOfUnity,
    Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]

private def primeElement (t : Zsqrtd 3) (h : (coord t).1 ≠ 0 ∧ (coord t).2 ≠ 0) :
    PrimeElements := ⟨realize t, by
  change IsUnit (crt _)
  rw [crt_realize, Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact h⟩

def elm13 : PrimeElements := primeElement ⟨4, 1⟩ (by decide)
def elm107 : PrimeElements := primeElement ⟨1, -6⟩ (by decide)

lemma principalIdeal_13 : (principalIdeal elm13).val = above11 ⟨4, 1⟩ := rfl
lemma principalIdeal_107 : (principalIdeal elm107).val = above11 ⟨1, -6⟩ := rfl

private lemma prime_norm (t : Zsqrtd 3) {n : ℕ} (ht : t.norm.natAbs = n) (hn : n.Prime) :
    (above11 t).IsPrime ∧ (above11 t).absNorm = n := by
  have he : (above11 t).absNorm = n := by
    rw [above11, Ideal.absNorm_span_singleton, norm_realize, ht]
  exact ⟨Ideal.isPrime_of_irreducible_absNorm (he.symm ▸ (Nat.prime_iff.mp hn).irreducible), he⟩

lemma prime_13 : (principalIdeal elm13).val.IsPrime ∧ (principalIdeal elm13).val.absNorm = 13 :=
  prime_norm ⟨4, 1⟩ (by decide) (by decide)

lemma prime_107 : (principalIdeal elm107).val.IsPrime ∧ (principalIdeal elm107).val.absNorm = 107 :=
  prime_norm ⟨1, -6⟩ (by decide) (by decide)

variable (hle : L ≤ ray conductor)

private lemma rayLabel_of_frobenius (v : PrimeTo conductor) {n : ℕ} {j : ZMod 3}
    (hv : v.val.IsPrime ∧ v.val.absNorm = n)
    (read : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.val →
      ∀ g : Gal(L/K), (∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ n ∈ Q) →
        (label finrank_L g).toAdd = j) :
    (label finrank_L (Ray.label hle (idealClass conductor v))).toAdd = j := by
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨w, hw⟩ := Ground.above L ⟨v.val, hv.1, v.2.1⟩
  have he : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = v.val := (w.asIdeal.over_def _).symm
  have hf := (Ray.frobenius hle v hv.1 w.asIdeal inferInstance he).2
  rw [hv.2] at hf
  exact read w.asIdeal he _ hf

theorem rayLabel_plus11 : (label finrank_L (Ray.label hle (residueClass elmPlus))).toAdd = 2 :=
  rayLabel_of_frobenius hle _ prime_plus frobenius_plus11

theorem rayLabel_minus11 : (label finrank_L (Ray.label hle (residueClass elmMinus))).toAdd = 1 :=
  rayLabel_of_frobenius hle _ prime_minus frobenius_minus11

theorem rayLabel_13 : (label finrank_L (Ray.label hle (residueClass elm13))).toAdd = 1 :=
  rayLabel_of_frobenius hle _ prime_13 frobenius_13

theorem rayLabel_107 : (label finrank_L (Ray.label hle (residueClass elm107))).toAdd = 0 :=
  rayLabel_of_frobenius hle _ prime_107 frobenius_107

/-- The second CRT coordinate is the cubic Artin character, with the orientation
fixed by arithmetic Frobenius at the two primes above eleven. -/
theorem rayEquiv_char (g : RayClass conductor) :
    (rayEquiv g).2.val.val = omega3 ^ (label finrank_L (Ray.label hle g)).toAdd.val := by
  obtain ⟨a, b, rfl⟩ := ray_generators g
  have hc : (rayEquiv (residueClass elmPlus ^ a * residueClass elmMinus ^ b)).2.val.val =
      omega3 ^ (2 * a + b) := by
    rw [← map_pow, ← map_pow, ← map_mul, rayEquiv_class, code_char]
    change residueChar (crt (realize plus11 ^ a * realize minus11 ^ b)) = _
    rw [map_mul, map_pow, map_pow, crt_realize, crt_realize, residueChar_mul, residueChar_pow,
      residueChar_pow, residueChar_coord_plus11, residueChar_coord_minus11, pow_add, pow_mul]
  rw [hc]
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, rayLabel_plus11 hle, rayLabel_minus11 hle]
  have he : a • (2 : ZMod 3) + b • (1 : ZMod 3) = ((2 * a + b : ℕ) : ZMod 3) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  rw [he, ZMod.val_natCast]
  exact pow_eq_pow_mod _ omega3_cube

end TorsionFields.Five
